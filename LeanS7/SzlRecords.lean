import LeanS7.Server

set_option linter.unusedSimpArgs false

/-!
The SZL records python-snap7's typed getters read, as `snap7.szl` decodes them:
`parse_cpu_info_szl` (SZL 0x001C, `get_cpu_info`), `parse_cpu_state_szl` (0x0424,
`get_cpu_state`), `parse_cp_info_szl` (0x0131, `get_cp_info`), `parse_order_code_szl`
(0x0011, `get_order_code`) and `parse_protection_szl` (0x0232, `get_protection`).

Each reads the bytes `read_szl` returns, the partial-list header (`LENTHDR`, `N_DR`) included.
They are lenient: only `parse_cpu_state_szl` refuses anything (fewer than 8 bytes); the others
leave a field at its default when the bytes run out and never check the header against the
length. Text fields go into fixed `c_char` arrays, which read back up to their first zero byte:
`visible` models that.

These are the readings of python-snap7, not of the Lean client, whose `S7.parseCpuInfo`,
`S7.parseOrderCode` and `S7.parseCpuState` differ (see docs/COMPLETENESS.md). Not used by the
client.
-/

namespace LeanS7.SzlRecords

open LeanS7.Partner (be16 be32)
open LeanS7.Server (padTo)

/-- Python's `data[a:b]`. -/
def slice (d : List UInt8) (a b : Nat) : List UInt8 := (d.drop a).take (b - a)

/-- `bytes.rstrip(chars)`. -/
def rstrip (strip : List UInt8) (d : List UInt8) : List UInt8 :=
  (d.reverse.dropWhile (· ∈ strip)).reverse

/-- What a `c_char` array field gives back: its bytes up to the first zero. -/
def visible (d : List UInt8) : List UInt8 := d.takeWhile (· != 0)

def u16 (d : List UInt8) (o : Nat) : Nat := (d.getD o 0).toNat * 256 + (d.getD (o + 1) 0).toNat

def u32 (d : List UInt8) (o : Nat) : Nat := u16 d o * 65536 + u16 d (o + 2)

/-- A text field of `parse_cpu_info_szl`: `data[a:b].rstrip(b"\x00")` when `len(data) >= b`. -/
def textField (d : List UInt8) (a b : Nat) : List UInt8 :=
  if b ≤ d.length then visible (rstrip [0] (slice d a b)) else []

structure CpuInfo where
  moduleTypeName : List UInt8
  serialNumber : List UInt8
  asName : List UInt8
  copyright : List UInt8
  moduleName : List UInt8
  deriving Repr, DecidableEq

/-- `parse_cpu_info_szl`. -/
def cpuInfo (d : List UInt8) : CpuInfo where
  asName := textField d 6 30
  moduleName := textField d 40 64
  copyright := textField d 108 134
  serialNumber := textField d 142 166
  moduleTypeName := textField d 176 208

inductive CpuStatus where
  | run
  | stop
  | unknown
  deriving Repr, DecidableEq

/-- The status `parse_cpu_state_szl` gives for the operating-mode byte (`bzu-id`): a zero byte
is unknown, a requested mode (low nibble) of 8 is RUN, anything else STOP. -/
def classify (mode : UInt8) : CpuStatus :=
  if mode = 0 then .unknown else if mode % 16 = 8 then .run else .stop

/-- `parse_cpu_state_szl`: `none` where it raises (fewer than 8 bytes). -/
def cpuState (d : List UInt8) : Option CpuStatus :=
  if d.length < 8 then none else some (classify (d.getD 7 0))

structure CpInfo where
  maxPduLength : Nat
  maxConnections : Nat
  maxMpiRate : Nat
  maxBusRate : Nat
  deriving Repr, DecidableEq

/-- `parse_cp_info_szl`. -/
def cpInfo (d : List UInt8) : CpInfo where
  maxPduLength := if 8 ≤ d.length then u16 d 6 else 0
  maxConnections := if 10 ≤ d.length then u16 d 8 else 0
  maxMpiRate := if 14 ≤ d.length then u32 d 10 else 0
  maxBusRate := if 18 ≤ d.length then u32 d 14 else 0

structure Protection where
  schSchal : Nat
  schPar : Nat
  schRel : Nat
  bartSch : Nat
  anlSch : Nat
  deriving Repr, DecidableEq

/-- `parse_protection_szl`. -/
def protection (d : List UInt8) : Protection where
  schSchal := if 8 ≤ d.length then u16 d 6 else 0
  schPar := if 10 ≤ d.length then u16 d 8 else 0
  schRel := if 12 ≤ d.length then u16 d 10 else 0
  bartSch := if 14 ≤ d.length then u16 d 12 else 0
  anlSch := if 16 ≤ d.length then u16 d 14 else 0

structure OrderCode where
  code : List UInt8
  v1 : UInt8
  v2 : UInt8
  v3 : UInt8
  deriving Repr, DecidableEq

def OrderCode.empty : OrderCode := ⟨[], 0, 0, 0⟩

/-- The state of `_parse_order_code_structured`'s loop. -/
structure Scan where
  oc : OrderCode
  has7 : Bool
  found : Bool

def Scan.setVersion (s : Scan) (a b c : UInt8) : Scan := { s with oc := { s.oc with v1 := a, v2 := b, v3 := c } }

/-- One record of `_parse_order_code_structured` (records of length `len`, at least 22). -/
def visit (len : Nat) (s : Scan) (r : List UInt8) : Scan :=
  let id := u16 r 0
  if id = 1 ∧ 22 ≤ len then
    let s := { s with found := true, oc := { s.oc with code := rstrip [0, 0x20] (slice r 2 22) } }
    if 26 ≤ len ∧ s.has7 = false ∧ (r.getD 23 0 ≠ 0 ∨ r.getD 24 0 ≠ 0) then
      s.setVersion (r.getD 23 0) (r.getD 24 0) (r.getD 25 0)
    else s
  else if id = 2 ∧ 26 ≤ len ∧ s.oc.v1 = 0 ∧ s.has7 = false then
    { s.setVersion (r.getD 23 0) (r.getD 24 0) (r.getD 25 0) with found := true }
  else if id = 7 ∧ 28 ≤ len then
    { s.setVersion (r.getD (len - 3) 0) (r.getD (len - 2) 0) (r.getD (len - 1) 0) with
      found := true, has7 := true }
  else if id = 0x81 then { s with found := true }
  else s

/-- The records `N_DR` and `LENTHDR` announce. -/
def records (d : List UInt8) (len ndr : Nat) : List (List UInt8) :=
  (List.range ndr).map fun i => slice d (4 + i * len) (4 + i * len + len)

/-- The first index of `needle` in `hay`, as `bytes.find`. -/
def find (needle : List UInt8) : List UInt8 → Nat → Option Nat
  | [], i => if needle = [] then some i else none
  | x :: xs, i => if needle <+: x :: xs then some i else find needle xs (i + 1)

/-- The bytes of "6ES7". -/
def mlfbPrefix : List UInt8 := [0x36, 0x45, 0x53, 0x37]

/-- `_parse_order_code_flat`, for S7-300 text records. -/
def flat (d : List UInt8) : OrderCode :=
  let p := d.drop 4
  match find mlfbPrefix p 0 with
  | none => .empty
  | some m =>
    let code := if m + 20 ≤ p.length then rstrip [0, 0x20] (slice p m (m + 20)) else []
    if m + 24 ≤ p.length then ⟨code, p.getD (m + 21) 0, p.getD (m + 22) 0, p.getD (m + 23) 0⟩
    else ⟨code, 0, 0, 0⟩

/-- `parse_order_code_szl`, before the `c_char` field cuts the code at its first zero. -/
def orderCodeRaw (d : List UInt8) : OrderCode :=
  if d.length < 4 then .empty else
  let len := u16 d 0
  let ndr := u16 d 2
  if len < 22 ∨ ndr < 1 ∨ 4 + len * ndr > d.length then .empty else
  let s := (records d len ndr).foldl (visit len) ⟨.empty, false, false⟩
  if s.found then s.oc else flat d

/-- `parse_order_code_szl`. -/
def orderCode (d : List UInt8) : OrderCode :=
  let o := orderCodeRaw d
  { o with code := visible o.code }

/-! ## Field reading -/

theorem getD_at (pre post : List UInt8) (x : UInt8) :
    (pre ++ x :: post).getD pre.length 0 = x := by
  simp [List.getD_eq_getElem?_getD]

theorem u16_be16 (pre post : List UInt8) (n : Nat) (h : n < 65536) :
    u16 (pre ++ be16 n ++ post) pre.length = n := by
  simp only [u16, be16, List.append_assoc, List.cons_append, List.nil_append]
  have h1 := getD_at pre (UInt8.ofNat (n % 256) :: post) (UInt8.ofNat (n / 256))
  have h2 := getD_at (pre ++ [UInt8.ofNat (n / 256)]) post (UInt8.ofNat (n % 256))
  simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at h2
  rw [h1, h2, Logo.toNat_ofNat_lt _ (by omega), Logo.toNat_ofNat_lt _ (by omega)]
  omega

theorem u32_be32 (pre post : List UInt8) (n : Nat) (h : n < 4294967296) :
    u32 (pre ++ be32 n ++ post) pre.length = n := by
  simp only [u32, be32]
  have a := u16_be16 pre (be16 (n % 65536) ++ post) (n / 65536) (by omega)
  have b := u16_be16 (pre ++ be16 (n / 65536)) post (n % 65536) (by omega)
  simp only [List.append_assoc, List.length_append] at a b
  simp only [List.append_assoc]
  rw [a, show pre.length + 2 = pre.length + (be16 (n / 65536)).length by simp [be16], b]
  omega

theorem u16_at {d pre post : List UInt8} {n o : Nat} (hd : d = pre ++ be16 n ++ post)
    (ho : pre.length = o) (h : n < 65536) : u16 d o = n := by
  subst hd ho; exact u16_be16 pre post n h

theorem u32_at {d pre post : List UInt8} {n o : Nat} (hd : d = pre ++ be32 n ++ post)
    (ho : pre.length = o) (h : n < 4294967296) : u32 d o = n := by
  subst hd ho; exact u32_be32 pre post n h

@[simp] theorem be16_length (n : Nat) : (be16 n).length = 2 := rfl
@[simp] theorem be32_length (n : Nat) : (be32 n).length = 4 := rfl

/-- An SZL 0x0131 index 1 reply as `read_szl` returns it: one 40-byte record. -/
def encodeCpInfo (pdu connections mpi bus : Nat) : List UInt8 :=
  be16 40 ++ be16 1 ++ be16 1 ++ be16 pdu ++ be16 connections ++ be32 mpi ++ be32 bus ++
    List.replicate 26 0

theorem cpInfo_encodeCpInfo (pdu connections mpi bus : Nat) (hp : pdu < 65536)
    (hc : connections < 65536) (hm : mpi < 4294967296) (hb : bus < 4294967296) :
    cpInfo (encodeCpInfo pdu connections mpi bus) = ⟨pdu, connections, mpi, bus⟩ := by
  have hl : (encodeCpInfo pdu connections mpi bus).length = 44 := by simp [encodeCpInfo]
  simp only [cpInfo, hl]
  simp only [show 8 ≤ 44 from by omega, show 10 ≤ 44 from by omega, show 14 ≤ 44 from by omega,
    show 18 ≤ 44 from by omega, ite_true]
  rw [u16_at (pre := be16 40 ++ be16 1 ++ be16 1) (by simp only [encodeCpInfo, List.append_assoc]; rfl) (by simp) hp,
    u16_at (pre := be16 40 ++ be16 1 ++ be16 1 ++ be16 pdu) (by simp only [encodeCpInfo, List.append_assoc]; rfl) (by simp) hc,
    u32_at (pre := be16 40 ++ be16 1 ++ be16 1 ++ be16 pdu ++ be16 connections)
      (by simp only [encodeCpInfo, List.append_assoc]; rfl) (by simp) hm,
    u32_at (pre := be16 40 ++ be16 1 ++ be16 1 ++ be16 pdu ++ be16 connections ++ be32 mpi)
      (by simp only [encodeCpInfo, List.append_assoc]; rfl) (by simp) hb]


theorem dropWhile_replicate_append (p : UInt8 → Bool) (a : UInt8) (k : Nat) (l : List UInt8)
    (h : p a = true) : (List.replicate k a ++ l).dropWhile p = l.dropWhile p := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, h, ih]

theorem rstrip_pad (strip : List UInt8) (x : List UInt8) (k : Nat) (a : UInt8) (ha : a ∈ strip)
    (hx : ∀ b, x.getLast? = some b → b ∉ strip) :
    rstrip strip (x ++ List.replicate k a) = x := by
  simp only [rstrip, List.reverse_append, List.reverse_replicate]
  rw [dropWhile_replicate_append _ a k _ (by simpa using ha)]
  cases hr : x.reverse with
  | nil => simp at hr; simp [hr]
  | cons b bs =>
    have hb : x.getLast? = some b := by
      rw [← List.head?_reverse, hr]; rfl
    have := hx b hb
    rw [List.dropWhile_cons, if_neg (by simpa using this), ← hr, List.reverse_reverse]

theorem visible_self (x : List UInt8) (h : (0 : UInt8) ∉ x) : visible x = x := by
  induction x with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.mem_cons, not_or] at h
    simp [visible, Ne.symm h.1] at ih ⊢
    exact ih h.2

theorem padTo_eq (w : Nat) (a : UInt8) (x : List UInt8) (h : x.length ≤ w) :
    padTo w a x = x ++ List.replicate (w - x.length) a := by
  simp only [padTo]
  rw [List.take_append, List.take_of_length_le h]
  simp

theorem textField_at {d pre post x : List UInt8} {w a b : Nat}
    (hd : d = pre ++ padTo w 0 x ++ post) (ha : pre.length = a) (hb : b = a + w)
    (hw : x.length ≤ w) (hz : (0 : UInt8) ∉ x) : textField d a b = x := by
  subst hd ha hb
  have hlen : (padTo w 0 x).length = w := Server.padTo_length _ _ _
  have hs : slice (pre ++ padTo w 0 x ++ post) pre.length (pre.length + w) = padTo w 0 x := by
    simp only [slice, List.append_assoc, List.drop_left, Nat.add_sub_cancel_left]
    exact List.take_left' hlen
  have hle : pre.length + w ≤ (pre ++ padTo w 0 x ++ post).length := by simp [hlen]
  rw [textField, if_pos hle, hs, padTo_eq w 0 x hw]
  rw [rstrip_pad [0] x _ 0 (by simp), visible_self x hz]
  intro c hc hmem
  simp only [List.mem_singleton] at hmem
  subst hmem
  exact hz (List.mem_of_getLast? hc)

/-- An SZL 0x001C reply as `read_szl` returns it, with the five text fields at the offsets
`parse_cpu_info_szl` reads. -/
def encodeCpuInfo (asName moduleName copyright serialNumber moduleTypeName : List UInt8) :
    List UInt8 :=
  be16 34 ++ be16 6 ++ [0, 0] ++ padTo 24 0 asName ++ List.replicate 10 0 ++ padTo 24 0 moduleName ++
    List.replicate 44 0 ++ padTo 26 0 copyright ++ List.replicate 8 0 ++ padTo 24 0 serialNumber ++
    List.replicate 10 0 ++ padTo 32 0 moduleTypeName

/-- Text without zero bytes that fits its field reads back as written. -/
theorem cpuInfo_encodeCpuInfo (asName moduleName copyright serialNumber moduleTypeName : List UInt8)
    (h1 : asName.length ≤ 24) (h2 : moduleName.length ≤ 24) (h3 : copyright.length ≤ 26)
    (h4 : serialNumber.length ≤ 24) (h5 : moduleTypeName.length ≤ 32)
    (z1 : (0 : UInt8) ∉ asName) (z2 : (0 : UInt8) ∉ moduleName) (z3 : (0 : UInt8) ∉ copyright)
    (z4 : (0 : UInt8) ∉ serialNumber) (z5 : (0 : UInt8) ∉ moduleTypeName) :
    cpuInfo (encodeCpuInfo asName moduleName copyright serialNumber moduleTypeName) =
      ⟨moduleTypeName, serialNumber, asName, copyright, moduleName⟩ := by
  simp only [cpuInfo]
  congr 1
  · exact textField_at (post := []) (pre := be16 34 ++ be16 6 ++ [0, 0] ++ padTo 24 0 asName ++ List.replicate 10 0 ++ padTo 24 0 moduleName ++ List.replicate 44 0 ++ padTo 26 0 copyright ++ List.replicate 8 0 ++ padTo 24 0 serialNumber ++ List.replicate 10 0)
      (by simp only [encodeCpuInfo, List.append_assoc, List.append_nil] <;> rfl)
      (by simp [Server.padTo_length, be16]) rfl h5 z5
  · exact textField_at (pre := be16 34 ++ be16 6 ++ [0, 0] ++ padTo 24 0 asName ++ List.replicate 10 0 ++ padTo 24 0 moduleName ++ List.replicate 44 0 ++ padTo 26 0 copyright ++ List.replicate 8 0)
      (by simp only [encodeCpuInfo, List.append_assoc, List.append_nil] <;> rfl)
      (by simp [Server.padTo_length, be16]) rfl h4 z4
  · exact textField_at (pre := be16 34 ++ be16 6 ++ [0, 0])
      (by simp only [encodeCpuInfo, List.append_assoc, List.append_nil] <;> rfl)
      (by simp [Server.padTo_length, be16]) rfl h1 z1
  · exact textField_at (pre := be16 34 ++ be16 6 ++ [0, 0] ++ padTo 24 0 asName ++ List.replicate 10 0 ++ padTo 24 0 moduleName ++ List.replicate 44 0)
      (by simp only [encodeCpuInfo, List.append_assoc, List.append_nil] <;> rfl)
      (by simp [Server.padTo_length, be16]) rfl h3 z3
  · exact textField_at (pre := be16 34 ++ be16 6 ++ [0, 0] ++ padTo 24 0 asName ++ List.replicate 10 0)
      (by simp only [encodeCpuInfo, List.append_assoc, List.append_nil] <;> rfl)
      (by simp [Server.padTo_length, be16]) rfl h2 z2


/-! ## Order code -/

/-- The firmware version a scan holds once it has seen an 0x0007 record. -/
def Scan.holds (s : Scan) (len : Nat) (r : List UInt8) : Prop :=
  s.has7 = true ∧ s.found = true ∧
    s.oc.v1 = r.getD (len - 3) 0 ∧ s.oc.v2 = r.getD (len - 2) 0 ∧ s.oc.v3 = r.getD (len - 1) 0

theorem visit_firmware (len : Nat) (h : 28 ≤ len) (s : Scan) (r : List UInt8) (hr : u16 r 0 = 7) :
    (visit len s r).holds len r := by
  simp [visit, hr, h, Scan.setVersion, Scan.holds]

theorem visit_keeps (len : Nat) (s : Scan) (r q : List UInt8) (hs : s.holds len r)
    (hq : u16 q 0 ≠ 7) : (visit len s q).holds len r := by
  obtain ⟨h7, hf, h1, h2, h3⟩ := hs
  simp only [visit]
  repeat' split
  all_goals simp_all [Scan.holds, Scan.setVersion]

/-- `_parse_order_code_structured` takes the version from the last firmware record (index
0x0007) whenever there is one, whatever catalog (0x0001, 0x0002) or boot-loader (0x0081)
records come before or after it. -/
theorem foldl_firmware (len : Nat) (h : 28 ≤ len) (s : Scan) (pre post : List (List UInt8))
    (r : List UInt8) (hr : u16 r 0 = 7) (hpost : ∀ q ∈ post, u16 q 0 ≠ 7) :
    ((pre ++ r :: post).foldl (visit len) s).holds len r := by
  rw [List.foldl_append, List.foldl_cons]
  have start := visit_firmware len h (pre.foldl (visit len) s) r hr
  generalize visit len (pre.foldl (visit len) s) r = t at start
  induction post generalizing t with
  | nil => exact start
  | cons q qs ih =>
    rw [List.foldl_cons]
    exact ih (fun x hx => hpost x (List.mem_cons_of_mem _ hx)) _
      (visit_keeps len t r q start (hpost q (List.mem_cons_self ..)))


/-- An SZL 0x0232 index 4 reply as `read_szl` returns it: one 12-byte record. -/
def encodeProtection (schal par rel bart anl : Nat) : List UInt8 :=
  be16 12 ++ be16 1 ++ be16 4 ++ be16 schal ++ be16 par ++ be16 rel ++ be16 bart ++ be16 anl

theorem protection_encodeProtection (schal par rel bart anl : Nat) (h1 : schal < 65536)
    (h2 : par < 65536) (h3 : rel < 65536) (h4 : bart < 65536) (h5 : anl < 65536) :
    protection (encodeProtection schal par rel bart anl) = ⟨schal, par, rel, bart, anl⟩ := by
  have hl : (encodeProtection schal par rel bart anl).length = 16 := by simp [encodeProtection]
  simp only [protection, hl, show 8 ≤ 16 from by omega, show 10 ≤ 16 from by omega,
    show 12 ≤ 16 from by omega, show 14 ≤ 16 from by omega, show 16 ≤ 16 from by omega, ite_true]
  rw [u16_at (pre := be16 12 ++ be16 1 ++ be16 4)
      (by simp only [encodeProtection, List.append_assoc]; rfl) (by simp) h1,
    u16_at (pre := be16 12 ++ be16 1 ++ be16 4 ++ be16 schal)
      (by simp only [encodeProtection, List.append_assoc]; rfl) (by simp) h2,
    u16_at (pre := be16 12 ++ be16 1 ++ be16 4 ++ be16 schal ++ be16 par)
      (by simp only [encodeProtection, List.append_assoc]; rfl) (by simp) h3,
    u16_at (pre := be16 12 ++ be16 1 ++ be16 4 ++ be16 schal ++ be16 par ++ be16 rel)
      (by simp only [encodeProtection, List.append_assoc]; rfl) (by simp) h4,
    u16_at (pre := be16 12 ++ be16 1 ++ be16 4 ++ be16 schal ++ be16 par ++ be16 rel ++ be16 bart)
      (post := []) (by simp only [encodeProtection, List.append_assoc, List.append_nil]) (by simp) h5]

/-- An SZL 0x0424 reply as `read_szl` returns it: one 20-byte record (event, `ae`, `bzu-id`, then
zeros). -/
def encodeCpuState (event : Nat) (mode : UInt8) : List UInt8 :=
  be16 20 ++ be16 1 ++ be16 event ++ [0xFF, mode] ++ List.replicate 16 0

theorem cpuState_encodeCpuState (event : Nat) (mode : UInt8) :
    cpuState (encodeCpuState event mode) = some (classify mode) := by
  simp [cpuState, encodeCpuState, be16]

/-- `parse_cpu_state_szl` reports RUN exactly when the requested mode (low nibble) is 8, whatever
the previous mode in the high nibble. -/
theorem classify_run (mode : UInt8) : classify mode = .run ↔ mode % 16 = 8 := by
  unfold classify
  constructor
  · intro h
    split at h
    · cases h
    · split at h
      · assumption
      · cases h
  · intro h
    have hne : mode ≠ 0 := by intro hz; subst hz; revert h; decide
    simp [hne, h]

theorem cpuState_short (d : List UInt8) (h : d.length < 8) : cpuState d = none := by
  simp [cpuState, h]

theorem orderCode_firmware (d : List UInt8) (pre post : List (List UInt8)) (r : List UInt8)
    (h4 : 4 ≤ d.length) (hlen : 28 ≤ u16 d 0) (hndr : 1 ≤ u16 d 2)
    (hfit : 4 + u16 d 0 * u16 d 2 ≤ d.length)
    (hrecs : records d (u16 d 0) (u16 d 2) = pre ++ r :: post) (hr : u16 r 0 = 7)
    (hpost : ∀ q ∈ post, u16 q 0 ≠ 7) :
    (orderCode d).v1 = r.getD (u16 d 0 - 3) 0 ∧ (orderCode d).v2 = r.getD (u16 d 0 - 2) 0 ∧
      (orderCode d).v3 = r.getD (u16 d 0 - 1) 0 := by
  have hs := foldl_firmware (u16 d 0) hlen ⟨.empty, false, false⟩ pre post r hr hpost
  rw [← hrecs] at hs
  obtain ⟨_, hf, h1, h2, h3⟩ := hs
  have hn4 : ¬ d.length < 4 := by omega
  have hok : ¬ (u16 d 0 < 22 ∨ u16 d 2 < 1 ∨ 4 + u16 d 0 * u16 d 2 > d.length) := by omega
  simp only [orderCode, orderCodeRaw, hn4, hok, ite_false, hf, ite_true]
  exact ⟨h1, h2, h3⟩

/-! ## python-snap7's server answers, read by python-snap7's client -/

set_option maxRecDepth 20000 in
theorem server_orderCode : (Server.szlData 8 0x0011).map orderCode =
    some ⟨Server.ascii "6ES7 315-2EH14-0AB0", 3, 3, 0⟩ := by decide

set_option maxRecDepth 20000 in
theorem server_cpuInfo : (Server.szlData 8 0x001C).map cpuInfo =
    some ⟨Server.ascii "CPU 315-2 PN/DP", Server.ascii "S C-C2UR28922012", Server.ascii "SNAP7-SERVER",
      Server.ascii "Original Siemens Equipment", Server.ascii "CPU 315-2 PN/DP"⟩ := by decide

theorem server_cpInfo : (Server.szlData 8 0x0131).map cpInfo = some ⟨480, 32, 12, 12⟩ := by decide

theorem server_protection : (Server.szlData 8 0x0232).map protection = some ⟨1, 0, 0, 0, 0⟩ := by decide

theorem server_cpuState (cpu : UInt8) :
    (Server.szlData cpu 0x0424).map cpuState = some (some (classify cpu)) := by
  simp [Server.szlData, cpuState, be16]

end LeanS7.SzlRecords
