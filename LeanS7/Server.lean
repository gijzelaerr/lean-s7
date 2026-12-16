import LeanS7.Partner
import LeanS7.Logo

/-!
# The server's read, write and setup jobs

python-snap7's `snap7.server.Server` answers S7 jobs from memory areas registered with
`register_area`. This module models `Server._process_request` for the jobs the client uses most:
setup communication, read var and write var (one item or several), with the areas as a list of
registered areas.

* `parseRequest` is `_parse_request`: the 10-byte header with protocol ID 0x32, the parameter and
  data sections exactly filling the PDU; anything else gets no reply (`Outcome.silent`).
* `handle` is the dispatch of `_process_request`: setup communication answers with a PDU length
  of at most 480; read var and write var are `_handle_read_area` and `_handle_write_area` with
  their multi-item variants, check for check (an address specification with an unknown area
  code is dropped from a multi-item read, and written to DB 0 at offset 0 by a multi-item
  write, as python-snap7 does); download block and download ended are refused with 0x8104,
  other unknown functions with 0x8001. USER_DATA jobs, PLC control and upload/download are
  outside this model (`Outcome.unsupported`).
* `readArea`, `writeItem` and `writeBit` are `_read_from_memory_area`,
  `_write_item_to_memory_area` and `_write_bit_to_memory_area`: item return codes 0x0A for an
  unregistered area, 0x03 for a read-only one, 0x05 for a range outside it, 0xFF on success,
  and nothing written unless the whole item fits.

Proved: a read after a successful write of the same range returns what was written
(`readArea_writeItem`), a write leaves every other area as it was (`writeItem_other`), a
refused write changes nothing (`writeItem_refused`), an accepted job is exactly its header, parameters and data (`parseRequest_exact`), a bit write changes only that bit of that
byte (`writeBit_keeps`), and the reply to a one-item byte read of a registered range is the
ACK_DATA the client's decoder expects, carrying exactly the stored bytes (`handle_read`).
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
  | unsupported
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

/-- `Server._process_request` for one PDU. -/
def handle (m : Memory) (pdu : List UInt8) : Outcome × Memory :=
  if pdu.getD 1 0 = 0x03 ∧ pdu.length ≥ 2 then (.unsupported, m) else
  match parseRequest pdu with
  | none => (.silent, m)
  | some r =>
    if r.pduType = 0x07 then (.unsupported, m)
    else match r.parameters with
      | [] => (.silent, m)
      | f :: _ =>
        if f = 0xF0 then (.reply (handleSetup r), m)
        else if f = 0x04 then (.reply (handleRead m r), m)
        else if f = 0x05 then let (b, m') := handleWrite m r; (.reply b, m')
        else if [0x28, 0x29, 0x1D, 0x1E, 0x1F, 0x1A].contains f then (.unsupported, m)
        else if f = 0x1B ∨ f = 0x1C then (.reply (errorReply r.sequence 0x8104), m)
        else (.reply (errorReply r.sequence 0x8001), m)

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

end LeanS7.Server
