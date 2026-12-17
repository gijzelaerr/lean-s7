import LeanS7.Partner
import LeanS7.Logo

/-!
# The server's jobs

python-snap7's `snap7.server.Server` answers S7 jobs from memory areas registered with
`register_area`. This module models `Server._process_request` and one turn of `_handle_client`
(`serve`) for one client: setup communication, read var and write var (one item or several),
USER_DATA, PLC control, upload and download, with the state as the CPU state, a list of
registered areas and the client's upload and download.

* `parseRequest` is `_parse_request`: the 10-byte header with protocol ID 0x32, the parameter and
  data sections exactly filling the PDU; anything else gets no reply (`Outcome.silent`).
* `handle` is the dispatch of `_process_request`: setup communication answers with a PDU length
  of at most 480; read var and write var are `_handle_read_area` and `_handle_write_area` with
  their multi-item variants, check for check (an address specification with an unknown area
  code is dropped from a multi-item read, and written to DB 0 at offset 0 by a multi-item
  write, as python-snap7 does); download block and download ended jobs from the client are
  refused with 0x8104, other unknown functions with 0x8001.
* `readArea`, `writeItem` and `writeBit` are `_read_from_memory_area`,
  `_write_item_to_memory_area` and `_write_bit_to_memory_area`: item return codes 0x0A for an
  unregistered area, 0x03 for a read-only one, 0x05 for a range outside it, 0xFF on success,
  and nothing written unless the whole item fits.

Proved: a read after a successful write of the same range returns what was written
(`readArea_writeItem`), a write leaves every other area as it was (`writeItem_other`), a
refused write changes nothing (`writeItem_refused`), an accepted job is exactly its header, parameters and data (`parseRequest_exact`), a bit write changes only that bit of that
byte (`writeBit_keeps`), and the reply to a one-item byte read of a registered range is the
ACK_DATA the client's decoder expects, carrying exactly the stored bytes (`handle_read`).

USER_DATA jobs (`handleUserData`, `_handle_userdata`) answer block lists and block info for the
registered DBs, the SZL lists python-snap7 fixes (0x0000, 0x0011, 0x001C, 0x0131, 0x0232 and
0x0424 with the CPU state), the clock (`now`, the reading `datetime.now()` would give) and
password requests. Proved: every USER_DATA job is answered with a well-framed USER_DATA reply
(`handleUserData_reply`) and changes no state (`handle_userData_state`); the SZL record lists
are as long as their headers say (`szlData_records`); block info is 78 bytes
(`blockInfo_length`); a DB list has four bytes for each registered DB (`listOfType_db`); and
setting the clock accepts the century 0x20 the server reads it with wherever it accepts 0x19
(`clockValid_century`). An error reply names the job's group, subfunction and sequence and
carries the error code in the parameter error field (gijzelaerr/python-snap7#1049).

PLC control sets the CPU to RUN for every job but compress, copy RAM to ROM and delete block
(`controlStarts_delete`); PLC stop sets STOP. Block numbers and download sizes are ASCII digits
only (`asciiInt`). Upload sends the DB behind a 36-byte
compact header in fragments of at most 462 bytes, never past the block (`upload_offset`).
Download is driven by the server: it asks for each fragment with a job of its own and checks
the client's ACK_DATA. Proved: while a download runs every other job is refused and changes
nothing (`handle_download_busy`); the received bytes only grow, never past the declared size
(`downloadResponse_bound`); and the DB changes only when the download ends, to exactly the
received bytes (`downloadResponse_store`).
-/

namespace LeanS7.Server

open LeanS7.Partner (be16 val16)

/-- A registered area: the wire area code and DB number (the index for other areas), its
bytes, and whether client writes are refused. -/
structure Area where
  code : UInt8
  index : Nat
  data : List UInt8
  readOnly : Bool
  deriving DecidableEq, Repr

abbrev Memory := List Area

def lookup (m : Memory) (code : UInt8) (index : Nat) : Option Area :=
  m.find? fun a => a.code = code ∧ a.index = index

def update (m : Memory) (code : UInt8) (index : Nat) (f : List UInt8 → List UInt8) : Memory :=
  m.map fun a => if a.code = code ∧ a.index = index then { a with data := f a.data } else a

/-- `_read_from_memory_area`. -/
def readArea (m : Memory) (code : UInt8) (index start count : Nat) : UInt8 × List UInt8 :=
  match lookup m code index with
  | none => (0x0A, [])
  | some a => if start + count > a.data.length then (0x05, []) else (0xFF, (a.data.drop start).take count)

def replaceAt (data : List UInt8) (start : Nat) (w : List UInt8) : List UInt8 :=
  data.take start ++ w ++ data.drop (start + w.length)

/-- `_write_item_to_memory_area`. -/
def writeItem (m : Memory) (code : UInt8) (index start : Nat) (w : List UInt8) : UInt8 × Memory :=
  match lookup m code index with
  | none => (0x0A, m)
  | some a =>
    if a.readOnly then (0x03, m)
    else if start + w.length > a.data.length then (0x05, m)
    else (0xFF, update m code index fun d => replaceAt d start w)

/-- `area_data[start] |= 1 << bit` or `&= ~(1 << bit) & 0xFF`. -/
def setBit (b : UInt8) (bit : Nat) (on : Bool) : UInt8 := UInt8.ofNat (Logo.setBit b.toNat bit on)

/-- `(read_data[0] >> bit) & 0x01`. -/
def bitOf (b : UInt8) (bit : Nat) : UInt8 := UInt8.ofNat (b.toNat / 2 ^ bit % 2)

/-- `_write_bit_to_memory_area`. -/
def writeBit (m : Memory) (code : UInt8) (index start bit : Nat) (w : List UInt8) : UInt8 × Memory :=
  match lookup m code index with
  | none => (0x0A, m)
  | some a =>
    if a.readOnly then (0x03, m)
    else match w with
      | [] => (0x07, m)
      | v :: _ =>
        if start ≥ a.data.length then (0x05, m)
        else (0xFF, update m code index fun d => d.modify start fun b => setBit b bit (v &&& 1 = 1))

/-! ## Requests -/

def validArea (code : UInt8) : Bool := [0x81, 0x82, 0x83, 0x84, 0x1C, 0x1D].contains code

/-- A parsed address specification (`_parse_address_specification`). -/
structure Spec where
  wordLen : UInt8
  count : Nat
  db : Nat
  area : UInt8
  start : Nat
  bit : Nat
  deriving DecidableEq, Repr

def parseSpec : List UInt8 → Option Spec
  | [_, _, _, wl, c1, c2, d1, d2, area, a1, a2, a3] =>
    if !validArea area then none else
    let address := a1.toNat * 65536 + a2.toNat * 256 + a3.toNat
    some ⟨wl, val16 c1 c2, val16 d1 d2, area,
      if wl = 0x1C ∨ wl = 0x1D then address * 2 else address / 8, if wl = 0x01 then address % 8 else 0⟩
  | _ => none

/-- What the multi-item write uses for a specification it could not parse. -/
def defaultSpec : Spec := ⟨0, 0, 0, 0x84, 0, 0⟩

/-- The bytes an item of `count` elements of `wordLen` covers on the server. -/
def byteCount (wordLen : UInt8) (count : Nat) : Nat :=
  if wordLen = 0x1D ∨ wordLen = 0x1C ∨ wordLen = 0x04 ∨ wordLen = 0x05 then count * 2
  else if wordLen = 0x06 ∨ wordLen = 0x08 ∨ wordLen = 0x07 then count * 4
  else if wordLen = 0x01 then 1
  else count

/-- `count` 12-byte specifications from `bytes`, as many as there are. -/
def specChunks : Nat → List UInt8 → List (List UInt8)
  | 0, _ => []
  | n + 1, bytes => if bytes.length < 12 then [] else bytes.take 12 :: specChunks n (bytes.drop 12)

/-- A request as `_parse_request` sees it. -/
structure Request where
  pduType : UInt8
  sequence : Nat
  parameters : List UInt8
  data : List UInt8

def parseRequest : List UInt8 → Option Request
  | p0 :: t :: _ :: _ :: s1 :: s2 :: pl1 :: pl2 :: dl1 :: dl2 :: rest =>
    if p0 ≠ 0x32 then none else
    let pl := val16 pl1 pl2
    let dl := val16 dl1 dl2
    if rest.length ≠ pl + dl then none
    else some ⟨t, val16 s1 s2, rest.take pl, rest.drop pl⟩
  | _ => none

/-- The data bytes `_parse_data_section` finds in a write's data section. -/
def sectionData : List UInt8 → List UInt8
  | _ :: ts :: l1 :: l2 :: rest =>
    let n := val16 l1 l2
    rest.take (if [0x00, 0x03, 0x06, 0x07, 0x09].contains ts then n else n / 8)
  | _ => []

/-- `_build_error_response`. -/
def errorReply (sequence : Nat) (code : Nat) : List UInt8 :=
  [0x32, 0x02, 0x00, 0x00] ++ be16 sequence ++ [0, 0, 0, 0, UInt8.ofNat (code / 256), UInt8.ofNat code]

def ackData (sequence : Nat) (parameters data : List UInt8) : List UInt8 :=
  [0x32, 0x03, 0x00, 0x00] ++ be16 sequence ++ be16 parameters.length ++ be16 data.length ++ [0, 0] ++
    parameters ++ data

/-- The outcome of one PDU. -/
inductive Outcome where
  | reply (bytes : List UInt8)
  | silent
  deriving DecidableEq, Repr

/-- One item of a multi-item read reply. -/
def readItemBytes (m : Memory) (spec : Spec) (last : Bool) : Option (List UInt8) :=
  let (rc, data) := readArea m spec.area spec.db spec.start (byteCount spec.wordLen spec.count)
  if rc = 0xFF then
    if spec.wordLen = 0x01 then
      let v := match data with | b :: _ => bitOf b spec.bit | [] => 0
      some ([0xFF, 0x03, 0x00, 0x01, v] ++ (if !last then [0] else []))
    else if data.length * 8 > 65535 then none
    else some ([0xFF, 0x04] ++ be16 (data.length * 8) ++ data ++ (if !last && data.length % 2 = 1 then [0] else []))
  else some [rc, 0, 0, 0]

def readItems (m : Memory) : List Spec → Option (List UInt8)
  | [] => some []
  | s :: rest => do
    let item ← readItemBytes m s rest.isEmpty
    let more ← readItems m rest
    pure (item ++ more)

def handleRead (m : Memory) (r : Request) : List UInt8 :=
  let p := r.parameters
  if p.length ≥ 14 ∧ (p.getD 1 0).toNat > 1 then
    let specs := (specChunks (p.getD 1 0).toNat (p.drop 2)).filterMap parseSpec
    match readItems m specs with
    | none => errorReply r.sequence 0x8000
    | some data =>
      if data.length > 65535 then errorReply r.sequence 0x8000
      else ackData r.sequence [0x04, UInt8.ofNat specs.length] data
  else
    match (if p.length ≥ 14 then parseSpec ((p.drop 2).take 12) else none) with
    | none => errorReply r.sequence 0x8001
    | some spec =>
      let (rc, data) := readArea m spec.area spec.db spec.start (byteCount spec.wordLen spec.count)
      let isBit := spec.wordLen = 0x01
      let data := if isBit ∧ rc = 0xFF then
        (match data with | b :: _ => [bitOf b spec.bit] | [] => []) else data
      let ts : UInt8 := if rc ≠ 0xFF then 0x00 else if isBit then 0x03 else 0x04
      let len := if isBit then data.length else data.length * 8
      if len > 65535 then errorReply r.sequence 0x8000
      else ackData r.sequence [0x04, 0x01] ([rc, ts] ++ be16 len ++ data)

/-- One item of a multi-item write: its return code, the memory after it and the next offset. -/
def writeItemAt (m : Memory) (spec : Spec) (dataSec : List UInt8) (offset : Nat) (last : Bool) :
    UInt8 × Memory × Nat :=
  if offset + 4 > dataSec.length then (0x07, m, offset) else
  let ts := dataSec.getD (offset + 1) 0
  let len := val16 (dataSec.getD (offset + 2) 0) (dataSec.getD (offset + 3) 0)
  let n := if [0x03, 0x07, 0x09].contains ts then len else len / 8
  let w := (dataSec.drop (offset + 4)).take n
  let next := offset + 4 + n + (if !last && n % 2 = 1 then 1 else 0)
  if w.length ≠ n then (0x07, m, next) else
  let (rc, m') := if spec.wordLen = 0x01 then writeBit m spec.area spec.db spec.start spec.bit w
    else writeItem m spec.area spec.db spec.start w
  (rc, m', next)

def writeItems (dataSec : List UInt8) : Memory → Nat → List Spec → List UInt8 × Memory
  | m, _, [] => ([], m)
  | m, offset, s :: rest =>
    let (rc, m', next) := writeItemAt m s dataSec offset rest.isEmpty
    let (rcs, m'') := writeItems dataSec m' next rest
    (rc :: rcs, m'')

def handleWrite (m : Memory) (r : Request) : List UInt8 × Memory :=
  let p := r.parameters
  if p.length ≥ 14 ∧ (p.getD 1 0).toNat > 1 then
    let specs := (specChunks (p.getD 1 0).toNat (p.drop 2)).map fun c => (parseSpec c).getD defaultSpec
    let (rcs, m') := writeItems r.data m 0 specs
    (ackData r.sequence [0x05, UInt8.ofNat specs.length] rcs, m')
  else
    match (if p.length ≥ 14 then parseSpec ((p.drop 2).take 12) else none) with
    | none => (errorReply r.sequence 0x8001, m)
    | some spec =>
      let w := sectionData r.data
      if w = [] then (errorReply r.sequence 0x8001, m) else
      let (rc, m') := if spec.wordLen = 0x01 then writeBit m spec.area spec.db spec.start spec.bit w
        else writeItem m spec.area spec.db spec.start w
      (ackData r.sequence [0x05, 0x01] [rc], m')

def handleSetup (r : Request) : List UInt8 :=
  let pdu := match r.parameters with
    | _ :: _ :: _ :: _ :: _ :: _ :: h :: l :: _ => val16 h l
    | _ => 480
  ackData r.sequence ([0xF0, 0x00, 0x00, 0x01, 0x00, 0x01] ++ be16 (min pdu 480)) []

/-! ## USER_DATA jobs -/

/-- The server's clock reading (`datetime.now()`): the environment, not server state. -/
structure Clock where
  year : Nat
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Nat
  millisecond : Nat
  weekday : Nat
  deriving DecidableEq, Repr

/-- `to_bcd`. -/
def toBcd (n : Nat) : UInt8 := UInt8.ofNat (n / 10 * 16 + n % 10)

/-- `from_bcd`: `none` for a nibble above 9. -/
def fromBcd (b : UInt8) : Option Nat :=
  if b.toNat / 16 > 9 ∨ b.toNat % 16 > 9 then none else some (b.toNat / 16 * 10 + b.toNat % 16)

/-- The ten bytes `_handle_get_clock` answers with. -/
def clockBytes (now : Clock) : List UInt8 :=
  [0x00, if now.year < 2000 then 0x19 else 0x20, toBcd (now.year % 100), toBcd now.month, toBcd now.day,
    toBcd now.hour, toBcd now.minute, toBcd now.second, toBcd (now.millisecond / 10),
    UInt8.ofNat (now.millisecond % 10 * 16 + now.weekday)]

def leapYear (y : Nat) : Bool := y % 4 = 0 ∧ (y % 100 ≠ 0 ∨ y % 400 = 0)

def daysInMonth (y m : Nat) : Nat :=
  if m = 2 then (if leapYear y then 29 else 28)
  else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31

/-- Whether `_handle_set_clock` accepts these ten bytes: 0x00 and the century 0x19 or 0x20, BCD
digits, a weekday 1 to 7 and a date and time `datetime` accepts (years 90 to 99 are 1990 to 1999;
the century byte does not change the year). -/
def clockValid : List UInt8 → Bool
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] =>
    decide (b0 = 0 ∧ (b1 = 0x19 ∨ b1 = 0x20) ∧ b9.toNat / 16 ≤ 9 ∧ 1 ≤ b9.toNat % 16 ∧ b9.toNat % 16 ≤ 7) &&
    match fromBcd b8, fromBcd b2, fromBcd b3, fromBcd b4, fromBcd b5, fromBcd b6, fromBcd b7 with
    | some _, some y, some mo, some d, some h, some mi, some s =>
      let year := if y < 90 then 2000 + y else 1900 + y
      decide (1 ≤ mo ∧ mo ≤ 12 ∧ 1 ≤ d ∧ d ≤ daysInMonth year mo ∧ h ≤ 23 ∧ mi ≤ 59 ∧ s ≤ 59)
    | _, _, _, _, _, _, _ => false
  | _ => false

/-- Python's `str.isspace` on an ASCII character. -/
def pySpace (b : UInt8) : Bool := (0x09 ≤ b ∧ b ≤ 0x0D) ∨ (0x1C ≤ b ∧ b ≤ 0x20)

def isDigit (b : UInt8) : Bool := 0x30 ≤ b ∧ b ≤ 0x39

/-- Digits with single underscores between them, as `int()` reads them. -/
def pyDigits : List UInt8 → Option Nat
  | [] => none
  | bs =>
    let rec go : List UInt8 → Nat → Bool → Option Nat
      | [], acc, afterDigit => if afterDigit then some acc else none
      | b :: rest, acc, afterDigit =>
        if isDigit b then go rest (acc * 10 + (b.toNat - 0x30)) true
        else if b = 0x5F ∧ afterDigit then go rest acc false
        else none
    go bs 0 false

/-- `_ascii_decimal`: a block number or size of ASCII digits only, `none` otherwise. -/
def asciiInt (raw : List UInt8) : Option Int :=
  if raw ≠ [] ∧ raw.all isDigit then
    some (raw.foldl (fun acc b => acc * 10 + (b.toNat - 0x30)) 0 : Nat)
  else none

/-- `int(raw.decode("ascii"))`: `none` where Python raises. -/
def pyInt (raw : List UInt8) : Option Int :=
  if raw.any (· ≥ 0x80) then none else
  let s := (raw.dropWhile pySpace).reverse.dropWhile pySpace |>.reverse
  match s with
  | 0x2D :: rest => (pyDigits rest).map fun n => -(n : Int)
  | 0x2B :: rest => (pyDigits rest).map fun n => (n : Int)
  | _ => (pyDigits s).map fun n => (n : Int)

/-- `bytes.ljust`-style placement of `w` at `offset` in `data`. -/
def place (data : List UInt8) (offset : Nat) (w : List UInt8) : List UInt8 := replaceAt data offset w

def ascii (s : String) : List UInt8 := s.toList.map fun c => UInt8.ofNat c.toNat

def padTo (n : Nat) (pad : UInt8) (w : List UInt8) : List UInt8 := (w ++ List.replicate n pad).take n

theorem padTo_length (n : Nat) (pad : UInt8) (w : List UInt8) : (padTo n pad w).length = n := by
  simp [padTo]

/-- `_get_szl_data`. -/
def szlData (cpu : UInt8) (id : Nat) : Option (List UInt8) :=
  if id = 0x001C then
    let d := List.replicate 210 0
    let d := place d 6 (padTo 24 0 (ascii "SNAP7-SERVER"))
    let d := place d 40 (padTo 24 0 (ascii "CPU 315-2 PN/DP"))
    let d := place d 108 (padTo 26 0 (ascii "Original Siemens Equipment"))
    let d := place d 142 (padTo 24 0 (ascii "S C-C2UR28922012"))
    some (place d 176 (padTo 32 0 (ascii "CPU 315-2 PN/DP")))
  else if id = 0x0011 then
    let mlfb := padTo 20 0x20 (ascii "6ES7 315-2EH14-0AB0")
    some (be16 28 ++ be16 3 ++ be16 1 ++ mlfb ++ [0, 0, 0, 1, 0, 0] ++ be16 6 ++ mlfb ++ [0, 0, 0, 1, 0, 0] ++
      be16 7 ++ List.replicate 20 0x20 ++ [0, 0, 0x56, 3, 3, 0])
  else if id = 0x0131 then
    let record := padTo 40 0 (be16 1 ++ be16 480 ++ be16 32 ++ Partner.be32 12 ++ Partner.be32 12)
    some (be16 40 ++ be16 1 ++ record)
  else if id = 0x0232 then
    some (be16 12 ++ be16 1 ++ be16 4 ++ be16 1 ++ List.replicate 8 0)
  else if id = 0x0424 then
    let event := if cpu = 8 then 0x4302 else if cpu = 4 then 0x4304 else 0
    some (be16 20 ++ be16 1 ++ be16 event ++ [0xFF, cpu] ++ List.replicate 16 0)
  else if id = 0x0000 then
    some [0x00, 0x00, 0x00, 0x11, 0x00, 0x1C, 0x01, 0x31, 0x02, 0x32, 0x04, 0x24]
  else none

/-- `_build_userdata_error_response`: the request's group, subfunction and sequence (0 where its
parameters cannot be read), the error code in the parameter error field and return code 0x0A
with no data. -/
def userDataError (sequence : Nat) (group sub seq : UInt8) (code : Nat) : List UInt8 :=
  [0x32, 0x07, 0x00, 0x00] ++ be16 sequence ++ be16 12 ++ be16 4 ++
    [0x00, 0x01, 0x12, 0x08, 0x12, 0x80 ||| group, sub, seq, 0x00, 0x00] ++ be16 code ++
    [0x0A, 0x00, 0x00, 0x00]

/-- `_build_userdata_success_response`; a data section longer than 65535 bytes makes `struct.pack`
raise, which `_handle_userdata` answers with error 0x8000. -/
def userDataReply (sequence : Nat) (group sub seq : UInt8) (data : Option (List UInt8)) : List UInt8 :=
  let part := match data with
    | none => some [0x0A, 0x00, 0x00, 0x00]
    | some d => if d.length + 4 > 65535 then none else some ([0xFF, 0x09] ++ be16 d.length ++ d)
  match part with
  | none => userDataError sequence group sub seq 0x8000
  | some s =>
    [0x32, 0x07, 0x00, 0x00] ++ be16 sequence ++ be16 12 ++ be16 s.length ++
      [0x00, 0x01, 0x12, 0x08, 0x12, 0x80 ||| group, sub, seq, 0x00, 0x00, 0x00, 0x00] ++ s

/-- The data `request.get("data", {}).get("data", b"")` gives: `none` when there is no data
section, where Python's `None.get` raises. -/
def userDataBytes (d : List UInt8) : Option (List UInt8) := if d = [] then none else some (sectionData d)

def insertSorted (n : Nat) : List Nat → List Nat
  | [] => [n]
  | x :: xs => if n ≤ x then n :: x :: xs else x :: insertSorted n xs

def sortNats (l : List Nat) : List Nat := l.foldr insertSorted []

/-- The DB numbers registered. -/
def dbNumbers (m : Memory) : List Nat := (m.filter (·.code = 0x84)).map (·.index)

/-- `_handle_list_all_blocks`. -/
def listAll (m : Memory) : Option (List UInt8) :=
  let n := (dbNumbers m).length
  if n > 65535 then none else
  some ([(0x38 : UInt8), 0x45, 0x43, 0x41, 0x42, 0x44, 0x46].flatMap fun t =>
    [0x30, t] ++ be16 (if t = 0x41 then n else 0))

/-- The block type `_handle_list_blocks_of_type` reads: `0x30 TYPE` or `TYPE`, DB if empty. -/
def listTarget : List UInt8 → UInt8
  | 0x30 :: t :: _ => t
  | t :: _ => t
  | [] => 0x41

/-- `_handle_list_blocks_of_type`; `none` where `struct.pack` raises. -/
def listOfType (m : Memory) (raw : List UInt8) : Option (List UInt8) :=
  if listTarget raw ≠ 0x41 then some [] else
  let dbs := sortNats (dbNumbers m)
  if dbs.any (· > 65535) then none else some (dbs.flatMap fun n => be16 n ++ [0, 0])

/-- The block type and number `_handle_get_block_info` reads from its request data: the
`0x30 TYPE NNNNN A` form, with ASCII digits for the number (1 otherwise), or `TYPE NUMBER16`. -/
def blockInfoTarget (raw : List UInt8) : UInt8 × Int :=
  match raw with
    | 0x30 :: t :: rest =>
      if raw.length ≥ 8 then (t, (asciiInt (rest.take 5)).getD 1)
      else match raw with
        | t :: h :: l :: _ => (t, val16 h l)
        | _ => (0x41, 1)
    | t :: h :: l :: _ => (t, val16 h l)
    | _ => (0x41, 1)

/-- `_handle_get_block_info`: `.error code` for a refused request. -/
def blockInfo (m : Memory) (raw : List UInt8) : Except Nat (List UInt8) :=
  let t := (blockInfoTarget raw).1
  let num := (blockInfoTarget raw).2
  if t ≠ 0x41 ∨ num < 0 then .error 0x8104 else
  match lookup m 0x84 num.toNat with
  | none => .error 0x8104
  | some a =>
    let size := a.data.length
    if num.toNat > 65535 ∨ size > 65535 then .error 0x8000 else
    let d := List.replicate 78 0
    let d := place d 0 [0x30, 0x41]
    let d := place d 11 ([0x41] ++ be16 num.toNat ++ Partner.be32 size)
    let d := place d 40 (be16 size ++ ascii "SNAP7EMU" ++ ascii "EMULATOR" ++ ascii "DB")
    .ok (place d 66 [1])

/-- What `_handle_userdata` answers a job of group `group` and subfunction `sub` with: the data
(`none` for the null acknowledgement) or an error code. -/
def userDataAnswer (now : Clock) (cpu : UInt8) (m : Memory) (group sub : UInt8) (data : List UInt8) :
    Except Nat (Option (List UInt8)) :=
  let need (f : List UInt8 → Except Nat (Option (List UInt8))) : Except Nat (Option (List UInt8)) :=
    match userDataBytes data with
    | none => .error 0x8000
    | some raw => f raw
  let opt (x : Option (List UInt8)) : Except Nat (Option (List UInt8)) :=
    match x with | some d => .ok (some d) | none => .error 0x8000
  if group = 3 then
    if sub = 1 then opt (listAll m)
    else if sub = 2 then need fun raw => opt (listOfType m raw)
    else if sub = 3 then need fun raw => (blockInfo m raw).map some
    else .error 0x8104
  else if group = 4 then
    need fun raw =>
      let (id, index) := match raw with
        | a :: b :: c :: d :: _ => (val16 a b, val16 c d)
        | _ => (0, 0)
      match szlData cpu id with
      | none => .error 0x8104
      | some d => .ok (some (be16 id ++ be16 index ++ d))
  else if group = 7 then
    if sub = 1 then .ok (some (clockBytes now))
    else if sub = 2 then need fun raw => if clockValid raw then .ok none else .error 0x8104
    else .error 0x8104
  else if group = 5 then .ok none
  else .error 0x8104

/-- `_handle_userdata`. -/
def handleUserData (now : Clock) (cpu : UInt8) (m : Memory) (r : Request) : List UInt8 :=
  match r.parameters with
  | _ :: _ :: _ :: _ :: _ :: tg :: sub :: seq :: _ =>
    match userDataAnswer now cpu m (tg &&& 0x0F) sub r.data with
    | .ok d => userDataReply r.sequence (tg &&& 0x0F) sub seq d
    | .error code => userDataError r.sequence (tg &&& 0x0F) sub seq code
  | _ => userDataError r.sequence 0 0 0 0x8104

/-! ## PLC control, upload and download -/

/-- Whether `needle` occurs in `hay` (Python's `bytes in`). -/
def occurs (needle hay : List UInt8) : Bool :=
  (List.range (hay.length + 1)).any fun i => needle.isPrefixOf (hay.drop i)

/-- Whether a PLC control job (`_parse_request_parameters` then `_handle_plc_control`) starts
the CPU: every one does except copy RAM to ROM (`_MODU`), compress (`_GARB`) and delete block
(`_DELE`). -/
def controlStarts (params : List UInt8) : Bool :=
  occurs (ascii "P_PROGRAM") params ||
    !(occurs (ascii "_MODU") params || occurs (ascii "_GARB") params || occurs (ascii "_DELE") params)

/-- `f"{n:05d}"` for a natural number. -/
def digits5 (n : Nat) : List UInt8 :=
  let d := (Nat.toDigits 10 n).map fun c => UInt8.ofNat c.toNat
  List.replicate (5 - d.length) 0x30 ++ d

/-- An upload in progress (`_upload_contexts`): upload ID 1, a DB, the bytes sent so far. -/
structure Upload where
  blockNum : Nat
  offset : Nat
  deriving DecidableEq, Repr

inductive Phase where
  | startAck
  | fragment
  | finish
  deriving DecidableEq, Repr

/-- A download in progress (`_download_contexts`). -/
structure Download where
  blockNum : Nat
  data : List UInt8
  maxSize : Int
  phase : Phase
  sequence : Nat
  deriving DecidableEq, Repr

/-- The server's state: the CPU state (`CPUState`: 0 unknown, 4 STOP, 8 RUN), the areas, and this
client's upload and download. -/
structure State where
  cpu : UInt8
  mem : Memory
  upload : Option Upload := none
  download : Option Download := none
  deriving Repr

/-- `_handle_start_upload`. -/
def startUpload (s : State) (sequence : Nat) (p : List UInt8) : List UInt8 × State :=
  if !(p.length = 18 ∧ p.getD 0 0 = 0x1D ∧ p.getD 8 0 = 9 ∧ p.getD 9 0 = 0x5F ∧ p.getD 10 0 = 0x30 ∧
      p.getD 17 0 = 0x41) then (errorReply sequence 0x8104, s) else
  match asciiInt ((p.drop 12).take 5) with
  | none => (errorReply sequence 0x8104, s)
  | some num =>
    if p.getD 11 0 ≠ 0x41 ∨ num < 0 then (errorReply sequence 0xD209, s) else
    match lookup s.mem 0x84 num.toNat with
    | none => (errorReply sequence 0xD209, s)
    | some a =>
      (ackData sequence ([0x1D, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] ++ digits5 (a.data.length + 36)) [],
        { s with upload := some ⟨num.toNat, 0⟩ })

/-- The 36-byte compact block header the first upload fragment starts with; `none` where
`struct.pack_into` raises. -/
def compactHeader (blockNum size : Nat) : Option (List UInt8) :=
  if blockNum > 65535 ∨ size > 65535 then none else
  some ([0, 0, 1, 0, 5, 0x0A] ++ be16 blockNum ++ Partner.be32 (size + 36) ++ List.replicate 22 0 ++ be16 size)

/-- `_handle_upload`. -/
def upload (s : State) (sequence : Nat) (p : List UInt8) : List UInt8 × State :=
  match s.upload with
  | none => (errorReply sequence 0x8104, s)
  | some u =>
    if !(p.length = 8 ∧ p.getD 0 0 = 0x1E ∧ p.getD 7 0 = 1) then (errorReply sequence 0x8104, s) else
    let block := match lookup s.mem 0x84 u.blockNum with | some a => a.data | none => []
    let header := if u.offset = 0 then compactHeader u.blockNum block.length else some []
    match header with
    | none => (errorReply sequence 0x8000, s)
    | some h =>
      let chunk := (block.drop u.offset).take (462 - h.length)
      let offset := u.offset + chunk.length
      let payload := h ++ chunk
      (ackData sequence [0x1E, if offset ≥ block.length then 0 else 1] (be16 payload.length ++ [0, 0xFB] ++ payload),
        { s with upload := some { u with offset := offset } })

/-- `_handle_end_upload`. -/
def endUpload (s : State) (sequence : Nat) (p : List UInt8) : List UInt8 × State :=
  match s.upload with
  | none => (errorReply sequence 0x8104, s)
  | some u =>
    if !(p.length = 8 ∧ p.getD 0 0 = 0x1F ∧ p.getD 7 0 = 1) then (errorReply sequence 0x8104, s) else
    match lookup s.mem 0x84 u.blockNum with
    | none => (errorReply sequence 0x8000, s)
    | some a =>
      if u.offset < a.data.length then (errorReply sequence 0x8104, s)
      else (ackData sequence [0x1F] [], { s with upload := none })

/-- `_handle_request_download`. -/
def requestDownload (s : State) (sequence : Nat) (p dataSec : List UInt8) : List UInt8 × State :=
  if !(p.length = 32 ∧ p.take 8 = [0x1A, 0, 1, 0, 0, 0, 0, 0] ∧ (p.drop 8).take 3 = [0x09, 0x5F, 0x30] ∧
      (p.drop 17).take 3 = [0x50, 0x0D, 0x31] ∧ dataSec = []) then (errorReply sequence 0x8104, s) else
  match asciiInt ((p.drop 12).take 5), asciiInt ((p.drop 20).take 6), asciiInt ((p.drop 26).take 6) with
  | some num, some declared, some mc7 =>
    if p.getD 11 0 ≠ 0x41 ∨ num < 0 then (errorReply sequence 0x8104, s) else
    match lookup s.mem 0x84 num.toNat with
    | none => (errorReply sequence 0x8104, s)
    | some a =>
      if declared > a.data.length ∨ mc7 > declared then (errorReply sequence 0x8104, s)
      else (ackData sequence [0x1A] [], { s with download := some ⟨num.toNat, [], declared, .startAck, sequence⟩ })
  | _, _, _ => (errorReply sequence 0x8104, s)

/-- `_build_download_service_request`: the job the server sends to ask for the next fragment
(0x1B) or the end (0x1C), and the download with its sequence advanced. -/
def serviceRequest (d : Download) (function : UInt8) : List UInt8 × Download :=
  let seq := (d.sequence + 1) % 65536
  let params := [function, 0, 0, 0, 0, 0, 0, 0, 0x09, 0x5F, 0x30, 0x41] ++ digits5 d.blockNum ++ [0x50]
  ([0x32, 0x01, 0x00, 0x00] ++ be16 seq ++ be16 params.length ++ be16 0 ++ params, { d with sequence := seq })

/-- The checks `_handle_download_response` makes of every ACK_DATA (protocol ID, PDU type, the
sequence of the last service request, no error, exact length): its parameters and data. -/
def checkAck (d : Download) (pdu : List UInt8) : Option (List UInt8 × List UInt8) :=
  let pl := val16 (pdu.getD 6 0) (pdu.getD 7 0)
  let dl := val16 (pdu.getD 8 0) (pdu.getD 9 0)
  if pdu.length < 12 ∨ pdu.take 2 ≠ [0x32, 0x03] ∨ val16 (pdu.getD 4 0) (pdu.getD 5 0) ≠ d.sequence ∨
      val16 (pdu.getD 10 0) (pdu.getD 11 0) ≠ 0 ∨ pdu.length ≠ 12 + pl + dl then none
  else some ((pdu.drop 12).take pl, pdu.drop (12 + pl))

/-- The acknowledgement of DOWNLOAD_ENDED: the areas with the download stored. -/
def finishStep (m : Memory) (d : Download) (params data : List UInt8) : Option Memory :=
  if params ≠ [0x1C] ∨ data ≠ [] then none else
  match lookup m 0x84 d.blockNum with
  | none => none
  | some _ => if (d.data.length : Int) ≠ d.maxSize then none else some (update m 0x84 d.blockNum fun b => replaceAt b 0 d.data)

/-- A DOWNLOAD_BLOCK acknowledgement with one fragment: the download with it appended. -/
def fragmentStep (d : Download) (params data : List UInt8) : Option Download :=
  match params, data with
  | [0x1B, more], l1 :: l2 :: m1 :: m2 :: payload =>
    let size := d.data.length + payload.length
    if more > 1 ∨ val16 m1 m2 ≠ 0xFB ∨ val16 l1 l2 ≠ payload.length ∨ payload.length > 462 ∨
        (size : Int) > d.maxSize ∨ (more = 0) ≠ ((size : Int) = d.maxSize) ∨ (payload = [] ∧ more = 1) then none
    else some { d with data := d.data ++ payload, phase := if more = 0 then .finish else .fragment }
  | _, _ => none

/-- `_handle_download_response`: the client's ACK_DATA to a service request. `none` is no reply;
any refusal ends the download. -/
def downloadResponse (s : State) (pdu : List UInt8) : Option (List UInt8) × State :=
  let sequence := if pdu.length ≥ 6 then val16 (pdu.getD 4 0) (pdu.getD 5 0) else 0
  let reject : Option (List UInt8) × State := (some (errorReply sequence 0x8104), { s with download := none })
  match s.download with
  | none => reject
  | some d =>
    match checkAck d pdu with
    | none => reject
    | some (params, data) =>
      match d.phase with
      | .finish =>
        match finishStep s.mem d params data with
        | none => reject
        | some m' => (none, { s with mem := m', download := none })
      | .startAck => reject
      | .fragment =>
        match fragmentStep d params data with
        | none => reject
        | some d' =>
          let (req, d'') := serviceRequest d' (if d'.phase = .finish then 0x1C else 0x1B)
          (some req, { s with download := some d'' })

/-- `Server._process_request` for one PDU, with `now` the clock reading. -/
def handle (now : Clock) (s : State) (pdu : List UInt8) : Outcome × State :=
  let m := s.mem
  if pdu.getD 1 0 = 0x03 ∧ pdu.length ≥ 2 then
    match downloadResponse s pdu with
    | (some b, s') => (.reply b, s')
    | (none, s') => (.silent, s')
  else
  match parseRequest pdu with
  | none => (.silent, s)
  | some r =>
    if s.download.isSome then (.reply (errorReply r.sequence 0x8104), s) else
    if r.pduType = 0x07 then (.reply (handleUserData now s.cpu m r), s)
    else match r.parameters with
      | [] => (.silent, s)
      | f :: _ =>
        if f = 0xF0 then (.reply (handleSetup r), s)
        else if f = 0x04 then (.reply (handleRead m r), s)
        else if f = 0x05 then let (b, m') := handleWrite m r; (.reply b, { s with mem := m' })
        else if f = 0x28 then
          (.reply (ackData r.sequence [0x28] []), if controlStarts r.parameters then { s with cpu := 8 } else s)
        else if f = 0x29 then (.reply (ackData r.sequence [0x29] []), { s with cpu := 4 })
        else if f = 0x1D then let (b, s') := startUpload s r.sequence r.parameters; (.reply b, s')
        else if f = 0x1E then let (b, s') := upload s r.sequence r.parameters; (.reply b, s')
        else if f = 0x1F then let (b, s') := endUpload s r.sequence r.parameters; (.reply b, s')
        else if f = 0x1A then let (b, s') := requestDownload s r.sequence r.parameters r.data; (.reply b, s')
        else if f = 0x1B ∨ f = 0x1C then (.reply (errorReply r.sequence 0x8104), s)
        else (.reply (errorReply r.sequence 0x8001), s)

/-- One turn of `_handle_client`: the frames the server sends for `pdu` (its reply, then the
first fragment request right after it acknowledges a download request) and the state after. -/
def serve (now : Clock) (s : State) (pdu : List UInt8) : List (List UInt8) × State :=
  let (o, s') := handle now s pdu
  let sent := match o with | .reply b => [b] | .silent => []
  match s'.download with
  | some d =>
    if d.phase = .startAck then
      let (req, d') := serviceRequest { d with phase := .fragment } 0x1B
      (sent ++ [req], { s' with download := some d' })
    else (sent, s')
  | none => (sent, s')

/-! ## Proofs -/

theorem lookup_update_same (m : Memory) (c : UInt8) (i : Nat) (f : List UInt8 → List UInt8) :
    lookup (update m c i f) c i = (lookup m c i).map fun a => { a with data := f a.data } := by
  induction m with
  | nil => rfl
  | cons a rest ih =>
    simp only [lookup, update, List.map_cons, List.find?_cons] at ih ⊢
    by_cases h : a.code = c ∧ a.index = i
    · simp [h]
    · simp only [h, ↓reduceIte]
      have : ¬ (a.code = c ∧ a.index = i) := h
      simp only [this, decide_false]
      exact ih

theorem lookup_update_other (m : Memory) (c c' : UInt8) (i i' : Nat) (f : List UInt8 → List UInt8)
    (h : ¬ (c' = c ∧ i' = i)) : lookup (update m c i f) c' i' = lookup m c' i' := by
  induction m with
  | nil => rfl
  | cons a rest ih =>
    simp only [lookup, update, List.map_cons, List.find?_cons] at ih ⊢
    by_cases ha : a.code = c ∧ a.index = i
    · obtain ⟨rfl, rfl⟩ := ha
      have hne : ¬ (a.code = c' ∧ a.index = i') := fun ⟨h1, h2⟩ => h ⟨h1.symm, h2.symm⟩
      simp only [and_self, ↓reduceIte, hne, decide_false]
      exact ih
    · simp only [ha, ↓reduceIte]
      split <;> simp_all

/-- A read after a successful write of the same range returns what was written. -/
theorem readArea_writeItem (m m' : Memory) (c : UInt8) (i start : Nat) (w : List UInt8)
    (h : writeItem m c i start w = (0xFF, m')) : readArea m' c i start w.length = (0xFF, w) := by
  unfold writeItem at h
  cases hl : lookup m c i with
  | none => rw [hl] at h; simp at h
  | some a =>
    rw [hl] at h
    simp only at h
    split at h
    · simp at h
    split at h
    · simp at h
    rename_i _ hfit
    simp only [Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    unfold readArea
    rw [lookup_update_same, hl]
    simp only [Option.map_some]
    have hlen : (replaceAt a.data start w).length = a.data.length := by
      simp [replaceAt]; omega
    rw [if_neg (by rw [hlen]; omega)]
    simp only [replaceAt, Prod.mk.injEq, true_and]
    rw [List.drop_append_of_le_length (by simp; omega)]
    simp only [List.drop_append, List.length_take]
    have : start - min start a.data.length = 0 := by omega
    simp [this]

/-- A write leaves every other area as it was. -/
theorem writeItem_other (m m' : Memory) (c c' : UInt8) (i i' start : Nat) (w : List UInt8) (rc : UInt8)
    (h : writeItem m c i start w = (rc, m')) (hne : ¬ (c' = c ∧ i' = i)) : lookup m' c' i' = lookup m c' i' := by
  unfold writeItem at h
  split at h
  · simp only [Prod.mk.injEq] at h; rw [← h.2]
  · split at h
    · simp only [Prod.mk.injEq] at h; rw [← h.2]
    split at h
    · simp only [Prod.mk.injEq] at h; rw [← h.2]
    · simp only [Prod.mk.injEq] at h; rw [← h.2, lookup_update_other _ _ _ _ _ _ hne]

/-- A refused write changes nothing. -/
theorem writeItem_refused (m m' : Memory) (c : UInt8) (i start : Nat) (w : List UInt8) (rc : UInt8)
    (h : writeItem m c i start w = (rc, m')) (hrc : rc ≠ 0xFF) : m' = m := by
  unfold writeItem at h
  split at h
  · simp only [Prod.mk.injEq] at h; exact h.2.symm
  · split at h
    · simp only [Prod.mk.injEq] at h; exact h.2.symm
    split at h
    · simp only [Prod.mk.injEq] at h; exact h.2.symm
    · simp only [Prod.mk.injEq] at h; exact absurd h.1.symm hrc

/-- After a successful bit write, the byte holds the written bit and its other seven bits, and
every other byte of the area, are as they were. -/
theorem writeBit_keeps (m m' : Memory) (c : UInt8) (i start bit : Nat) (v : UInt8) (w : List UInt8)
    (hbit : bit < 8) (h : writeBit m c i start bit (v :: w) = (0xFF, m')) :
    ∃ a a', lookup m c i = some a ∧ lookup m' c i = some a' ∧ start < a.data.length ∧
      a'.data.length = a.data.length ∧
      (∀ j, j ≠ start → a'.data[j]? = a.data[j]?) ∧
      ∃ b b', a.data[start]? = some b ∧ a'.data[start]? = some b' ∧
        b'.toNat / 2 ^ bit % 2 = (if v &&& 1 = 1 then 1 else 0) ∧
        ∀ k, k < 8 → k ≠ bit → b'.toNat / 2 ^ k % 2 = b.toNat / 2 ^ k % 2 := by
  unfold writeBit at h
  cases hl : lookup m c i with
  | none => rw [hl] at h; simp at h
  | some a =>
    rw [hl] at h
    simp only at h
    split at h
    · simp at h
    split at h
    · simp at h
    rename_i _ hs
    simp only [Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have hs' : start < a.data.length := by omega
    refine ⟨a, { a with data := a.data.modify start fun b => setBit b bit (v &&& 1 = 1) }, rfl, ?_, hs', by simp, ?_, ?_⟩
    · rw [lookup_update_same, hl]; rfl
    · intro j hj
      simp [Ne.symm hj]
    · obtain ⟨b, hb⟩ : ∃ b, a.data[start]? = some b := ⟨a.data[start], List.getElem?_eq_getElem hs'⟩
      refine ⟨b, setBit b bit (v &&& 1 = 1), hb, by simp [hb], ?_, ?_⟩
      · have hlt := Logo.setBit_lt b.toNat bit (decide (v &&& 1 = 1)) b.toNat_lt hbit
        simp only [setBit, Logo.toNat_ofNat_lt _ hlt]
        rw [Logo.setBit_bit _ _ _ b.toNat_lt hbit]
        by_cases hv : v &&& 1 = 1 <;> simp [hv]
      · intro k hk hkb
        have hlt := Logo.setBit_lt b.toNat bit (decide (v &&& 1 = 1)) b.toNat_lt hbit
        simp only [setBit, Logo.toNat_ofNat_lt _ hlt]
        exact Logo.setBit_other _ _ _ _ b.toNat_lt hbit hk hkb

/-- The reply to a one-item byte read of a registered, in-range area is the ACK_DATA with item
return code 0xFF, transport size 0x04, the bit length and exactly the stored bytes. -/
theorem handle_read (m : Memory) (r : Request) (spec : Spec) (a : Area)
    (hlen : r.parameters.length ≥ 14) (hcount : (r.parameters.getD 1 0).toNat ≤ 1)
    (hspec : parseSpec ((r.parameters.drop 2).take 12) = some spec) (hbyte : spec.wordLen ≠ 0x01)
    (harea : lookup m spec.area spec.db = some a)
    (hfit : spec.start + byteCount spec.wordLen spec.count ≤ a.data.length)
    (hsize : byteCount spec.wordLen spec.count * 8 ≤ 65535) :
    handleRead m r = ackData r.sequence [0x04, 0x01]
      ([0xFF, 0x04] ++ be16 (byteCount spec.wordLen spec.count * 8) ++
        (a.data.drop spec.start).take (byteCount spec.wordLen spec.count)) := by
  have hn : ¬ (r.parameters.getD 1 0).toNat > 1 := by omega
  have hl : ((a.data.drop spec.start).take (byteCount spec.wordLen spec.count)).length =
      byteCount spec.wordLen spec.count := by simp [List.length_take, List.length_drop]; omega
  unfold handleRead
  simp only [hn, and_false, ↓reduceIte, hlen, hspec, readArea, harea, hbyte, false_and]
  have : ¬ spec.start + byteCount spec.wordLen spec.count > a.data.length := by omega
  simp [this, hbyte, hl, Nat.not_lt.mpr hsize]

/-- An accepted job is exactly its header, parameters and data: nothing is ignored or left over. -/
theorem parseRequest_exact (pdu : List UInt8) (r : Request) (h : parseRequest pdu = some r) :
    ∃ header : List UInt8, header.length = 10 ∧ pdu = header ++ r.parameters ++ r.data := by
  match pdu with
  | p0 :: t :: x1 :: x2 :: s1 :: s2 :: pl1 :: pl2 :: dl1 :: dl2 :: rest =>
    simp only [parseRequest] at h
    by_cases h1 : p0 ≠ 50
    · simp [h1] at h
    · by_cases h2 : rest.length ≠ val16 pl1 pl2 + val16 dl1 dl2
      · simp [h1, h2] at h
      · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨[p0, t, x1, x2, s1, s2, pl1, pl2, dl1, dl2], rfl, by simp⟩
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _] =>
    simp [parseRequest] at h

/-! ## USER_DATA proofs -/

/-- A USER_DATA reply: header, a 12-byte parameter section and a data section of at least four
bytes, with the header's lengths those of the sections. -/
def IsUserDataReply (sequence : Nat) (b : List UInt8) : Prop :=
  ∃ params data : List UInt8, params.length = 12 ∧ 4 ≤ data.length ∧ data.length ≤ 65535 ∧
    b = [0x32, 0x07, 0x00, 0x00] ++ be16 sequence ++ be16 params.length ++ be16 data.length ++ params ++ data

theorem userDataError_reply (sequence : Nat) (group sub seq : UInt8) (code : Nat) :
    IsUserDataReply sequence (userDataError sequence group sub seq code) :=
  ⟨[0x00, 0x01, 0x12, 0x08, 0x12, 0x80 ||| group, sub, seq, 0x00, 0x00] ++ be16 code, [0x0A, 0, 0, 0],
    by simp [be16], by simp, by simp, by simp [userDataError, be16]⟩

theorem userDataReply_reply (sequence : Nat) (group sub seq : UInt8) (data : Option (List UInt8)) :
    IsUserDataReply sequence (userDataReply sequence group sub seq data) := by
  unfold userDataReply
  cases data with
  | none => exact ⟨[0x00, 0x01, 0x12, 0x08, 0x12, 0x80 ||| group, sub, seq, 0x00, 0x00, 0x00, 0x00],
      [0x0A, 0x00, 0x00, 0x00], rfl, by simp, by simp, by simp⟩
  | some d =>
    by_cases h : d.length + 4 > 65535
    · simp only [h, ↓reduceIte]; exact userDataError_reply _ _ _ _ _
    · simp only [h, ↓reduceIte]
      exact ⟨[0x00, 0x01, 0x12, 0x08, 0x12, 0x80 ||| group, sub, seq, 0x00, 0x00, 0x00, 0x00],
        [0xFF, 0x09] ++ be16 d.length ++ d, rfl, by simp [be16], by simp [be16]; omega, by simp⟩

/-- Every USER_DATA job is answered with a well-framed USER_DATA reply. -/
theorem handleUserData_reply (now : Clock) (cpu : UInt8) (m : Memory) (r : Request) :
    IsUserDataReply r.sequence (handleUserData now cpu m r) := by
  unfold handleUserData
  split
  · split
    · exact userDataReply_reply _ _ _ _ _
    · exact userDataError_reply _ _ _ _ _
  · exact userDataError_reply _ _ _ _ _

/-- A USER_DATA job changes neither the CPU state nor any area. -/
theorem parseRequest_type (pdu : List UInt8) (r : Request) (h : parseRequest pdu = some r) :
    pdu.getD 1 0 = r.pduType := by
  match pdu with
  | p0 :: t :: x1 :: x2 :: s1 :: s2 :: pl1 :: pl2 :: dl1 :: dl2 :: rest =>
    simp only [parseRequest] at h
    by_cases h1 : p0 ≠ 50
    · simp [h1] at h
    · by_cases h2 : rest.length ≠ val16 pl1 pl2 + val16 dl1 dl2
      · simp [h1, h2] at h
      · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at h
        subst h; rfl
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _] =>
    simp [parseRequest] at h

theorem handle_userData_state (now : Clock) (s : State) (pdu : List UInt8) (r : Request)
    (h : parseRequest pdu = some r) (ht : r.pduType = 0x07) : (handle now s pdu).2 = s := by
  have h3 : ¬ (pdu.getD 1 0 = 0x03 ∧ pdu.length ≥ 2) := by
    rw [parseRequest_type pdu r h, ht]; exact fun ⟨h7, _⟩ => absurd h7 (by decide)
  unfold handle
  simp only [h3, ↓reduceIte, h, ht]
  split <;> rfl

/-- The century byte does not decide whether a clock is set: the 0x20 the server reads its clock
with from 2000 on is accepted wherever 0x19 is. -/
theorem clockValid_century (b2 b3 b4 b5 b6 b7 b8 b9 : UInt8) :
    clockValid [0, 0x20, b2, b3, b4, b5, b6, b7, b8, b9] = clockValid [0, 0x19, b2, b3, b4, b5, b6, b7, b8, b9] := by
  simp [clockValid]

theorem place_length (data w : List UInt8) (offset : Nat) (h : offset + w.length ≤ data.length) :
    (place data offset w).length = data.length := by
  simp [place, replaceAt]; omega

/-- The record lists of SZL 0x0011, 0x0131, 0x0232 and 0x0424 are as long as their headers
(record length, record count) say. -/
theorem szlData_records (cpu : UInt8) (id : Nat) (d : List UInt8) (h : szlData cpu id = some d)
    (hid : id = 0x0011 ∨ id = 0x0131 ∨ id = 0x0232 ∨ id = 0x0424) :
    d.length = 4 + val16 (d.getD 0 0) (d.getD 1 0) * val16 (d.getD 2 0) (d.getD 3 0) := by
  rcases hid with rfl | rfl | rfl | rfl <;> simp [szlData] at h <;> subst h
  all_goals simp [padTo_length, be16, val16, Partner.be32]

/-- Block info is the 78-byte `TResDataBlockInfo`. -/
theorem blockInfo_length (m : Memory) (raw d : List UInt8) (h : blockInfo m raw = .ok d) : d.length = 78 := by
  unfold blockInfo at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i a _ _
        cases h
        have e : (ascii "SNAP7EMU").length = 8 ∧ (ascii "EMULATOR").length = 8 ∧ (ascii "DB").length = 2 := by
          simp only [ascii, List.length_map]
          decide
        have h1 := place_length (List.replicate 78 0) [0x30, 0x41] 0 (by simp)
        have h2 := place_length _ ([0x41] ++ be16 (blockInfoTarget raw).2.toNat ++ Partner.be32 a.data.length) 11
          (by rw [h1]; simp [Partner.be32, be16])
        have h3 := place_length _ (be16 a.data.length ++ ascii "SNAP7EMU" ++ ascii "EMULATOR" ++ ascii "DB") 40
          (by rw [h2, h1]; simp [be16, e.1, e.2.1, e.2.2])
        rw [place_length _ _ _ (by rw [h3, h2, h1]; simp), h3, h2, h1]; simp

theorem insertSorted_length (n : Nat) (l : List Nat) : (insertSorted n l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons x xs ih => unfold insertSorted; split <;> simp [ih]

theorem sortNats_length (l : List Nat) : (sortNats l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sortNats, List.foldr_cons, insertSorted_length] at ih ⊢; exact ih

/-- Listing the DBs gives four bytes for each registered DB. -/
theorem listOfType_db (m : Memory) (raw d : List UInt8) (h : listOfType m raw = some d) :
    d.length = 0 ∨ d.length = 4 * (dbNumbers m).length := by
  unfold listOfType at h
  by_cases h1 : listTarget raw ≠ 0x41
  · rw [if_pos h1, Option.some.injEq] at h; subst h; exact .inl rfl
  · by_cases h2 : ((sortNats (dbNumbers m)).any fun x => decide (x > 65535)) = true
    · rw [if_neg h1, if_pos h2] at h; cases h
    · rw [if_neg h1, if_neg h2, Option.some.injEq] at h
      subst h
      right
      rw [List.length_flatMap, ← sortNats_length (dbNumbers m)]
      have hs : ∀ l : List Nat, (l.map fun _ => 4).sum = 4 * l.length := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; omega
      simp [be16, hs]

/-! ## Control, upload and download proofs -/

/-- A delete-block job leaves the CPU state as it is (and deletes nothing). -/
theorem controlStarts_delete : controlStarts ([0x28, 0, 0, 0, 0, 0, 0, 0xFD, 0, 0] ++ ascii "_DELE") = false := by
  decide

/-- While a download is in progress, every job but the client's ACK_DATA is refused with 0x8104
or ignored, and changes nothing. -/
theorem handle_download_busy (now : Clock) (s : State) (pdu : List UInt8) (h : s.download.isSome)
    (hack : ¬ (pdu.getD 1 0 = 0x03 ∧ pdu.length ≥ 2)) :
    (handle now s pdu).2 = s ∧
      ((handle now s pdu).1 = .silent ∨ ∃ r, (handle now s pdu).1 = .reply (errorReply r 0x8104)) := by
  unfold handle
  simp only [hack, ↓reduceIte]
  split
  · exact ⟨rfl, .inl rfl⟩
  · simp only [h, ↓reduceIte]
    exact ⟨by trivial, .inr ⟨_, rfl⟩⟩

theorem finishStep_some (m m' : Memory) (d : Download) (params data : List UInt8)
    (h : finishStep m d params data = some m') :
    (d.data.length : Int) = d.maxSize ∧ m' = update m 0x84 d.blockNum (fun b => replaceAt b 0 d.data) := by
  unfold finishStep at h
  by_cases h1 : params ≠ [0x1C] ∨ data ≠ []
  · simp [h1] at h
  · rw [if_neg h1] at h
    split at h
    · cases h
    · by_cases h2 : (d.data.length : Int) ≠ d.maxSize
      · simp [h2] at h
      · simp only [h2, ↓reduceIte, Option.some.injEq] at h
        exact ⟨by omega, h.symm⟩

theorem fragmentStep_some (d d' : Download) (params data : List UInt8) (h : fragmentStep d params data = some d') :
    d.data <+: d'.data ∧ (d'.data.length : Int) ≤ d'.maxSize ∧ d'.maxSize = d.maxSize ∧
      d'.blockNum = d.blockNum ∧ (d'.phase = .finish → (d'.data.length : Int) = d'.maxSize) := by
  unfold fragmentStep at h
  split at h
  · rename_i more l1 l2 m1 m2 payload
    dsimp only at h
    split at h
    · cases h
    · rename_i hc
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨List.prefix_append _ _, ?_, rfl, rfl, ?_⟩
      · simp only [List.length_append]; omega
      · intro hf
        have h0 : more = 0 := by
          by_cases hm : more = 0
          · exact hm
          · simp [hm] at hf
        have := hc
        simp only [not_or] at this
        have e := Classical.not_not.mp this.2.2.2.2.2.1
        have h5 : ((d.data.length + payload.length : Nat) : Int) = d.maxSize := e ▸ h0
        simp only [List.length_append]; exact h5
  · cases h

/-- A download is stored only when it ends: the reply that stores it is no reply at all, comes
only after the end request, and writes exactly the received bytes, all `maxSize` of them, at the
start of the DB. -/
theorem downloadResponse_store (s s' : State) (pdu : List UInt8) (d : Download)
    (hd : s.download = some d) (h : downloadResponse s pdu = (none, s')) :
    d.phase = .finish ∧ (d.data.length : Int) = d.maxSize ∧ s'.download = none ∧
      s'.mem = update s.mem 0x84 d.blockNum (fun b => replaceAt b 0 d.data) := by
  unfold downloadResponse at h
  simp only [hd] at h
  cases hc : checkAck d pdu with
  | none => simp [hc] at h
  | some pd =>
    obtain ⟨params, data⟩ := pd
    simp only [hc] at h
    cases hp : d.phase <;> simp only [hp] at h
    · simp at h
    · cases hf : fragmentStep d params data with
      | none => simp [hf] at h
      | some d' => simp [hf] at h
    · cases hf : finishStep s.mem d params data with
      | none => simp [hf] at h
      | some m' =>
        simp only [hf, Prod.mk.injEq, true_and] at h
        obtain ⟨hl, hm⟩ := finishStep_some _ _ _ _ _ hf
        subst h
        exact ⟨rfl, hl, rfl, hm⟩

/-- During a download the received bytes only grow, never past the declared size, and the
download ends (`.finish`) only with all of them received. -/
theorem downloadResponse_bound (s s' : State) (pdu : List UInt8) (reply : Option (List UInt8)) (d d' : Download)
    (hd : s.download = some d) (h : downloadResponse s pdu = (reply, s')) (hd' : s'.download = some d') :
    d.data <+: d'.data ∧ (d'.data.length : Int) ≤ d'.maxSize ∧
      (d'.phase = .finish → (d'.data.length : Int) = d'.maxSize) := by
  unfold downloadResponse at h
  simp only [hd] at h
  cases hc : checkAck d pdu with
  | none => simp only [hc, Prod.mk.injEq] at h; rw [← h.2] at hd'; cases hd'
  | some pd =>
    obtain ⟨params, data⟩ := pd
    simp only [hc] at h
    cases hp : d.phase <;> simp only [hp] at h
    · simp only [Prod.mk.injEq] at h; rw [← h.2] at hd'; cases hd'
    · cases hf : fragmentStep d params data with
      | none => simp only [hf, Prod.mk.injEq] at h; rw [← h.2] at hd'; cases hd'
      | some d₁ =>
        simp only [hf, Prod.mk.injEq] at h
        rw [← h.2] at hd'
        simp only [serviceRequest, Option.some.injEq] at hd'
        subst hd'
        obtain ⟨h1, h2, _, _, h5⟩ := fragmentStep_some _ _ _ _ hf
        exact ⟨h1, h2, h5⟩
    · cases hf : finishStep s.mem d params data with
      | none => simp only [hf, Prod.mk.injEq] at h; rw [← h.2] at hd'; cases hd'
      | some m' => simp only [hf, Prod.mk.injEq] at h; rw [← h.2] at hd'; cases hd'

/-- An upload never runs past the block it reads. -/
theorem upload_offset (s s' : State) (sequence : Nat) (p b : List UInt8) (u u' : Upload) (a : Area)
    (hu : s.upload = some u) (ha : lookup s.mem 0x84 u.blockNum = some a) (hoff : u.offset ≤ a.data.length)
    (h : upload s sequence p = (b, s')) (hu' : s'.upload = some u') : u'.offset ≤ a.data.length := by
  unfold upload at h
  simp only [hu, ha] at h
  split at h
  · cases h; rw [hu] at hu'; cases hu'; exact hoff
  · split at h
    · cases h; rw [hu] at hu'; cases hu'; exact hoff
    · cases h
      simp only [Option.some.injEq] at hu'
      subst hu'
      simp only [List.length_take, List.length_drop]
      omega

end LeanS7.Server
