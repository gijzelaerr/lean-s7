import LeanS7.Binary

/-!
# S7CommPlus variable-length integers (isolated, exploratory)

lean-s7 implements classic S7 only. This module is a separate start on S7CommPlus
codecs: the variable-length quantities (VLQ) that S7CommPlus uses for unsigned and
signed 32- and 64-bit integers. Nothing in the classic client imports it, and it is
not part of `coreProtocolAssurance`.

The reference is `s7commplus/vlq.py` of the s7commplus Python library (commit
`f332eca`). Its rules, restated:

* Bytes are big-endian groups of seven bits; bit 7 is set on every byte except the
  last.
* Signed values are seven-bit-group two's complement: bit 6 of the first byte is the
  sign.
* The 32-bit decoders read at most five bytes, reject a fifth byte with the
  continuation bit, and reject values outside the type.
* The 64-bit decoders read at most eight seven-bit groups. When the eighth byte still
  has the continuation bit, a ninth byte follows that carries eight data bits. They
  reject nothing but truncated input; every accepted value fits the type (proved
  below).
* The encoders use the shortest group form for unsigned values. The signed encoders
  stop on `abs(value) < 0x40 << 7k`, so `-64 * 128^k` gets one byte more than its
  shortest form (`-64` is `ff 40`, not `40`). The 64-bit encoders switch to the nine-byte
  form at `value ≥ 2^56` (unsigned) and `abs(value) ≥ 2^55` (signed), so `-2^55` takes
  nine bytes although eight hold it.
* The decoders accept over-long forms (`80 00` is 0) and, for 64-bit, the nine-byte
  form of every value.

The decoders here are total functions over `List UInt8`; the `Cursor` readers
decode a bounded window of at most nine bytes at the cursor, so no read can index
past the data.
-/

namespace LeanS7.Plus.Vlq

/-! ## Byte forms -/

/-- A byte with the continuation flag, carrying the low seven bits of `g`
    (two's complement for a negative `g`). -/
def contByte (g : Int) : UInt8 := UInt8.ofNat ((g % 128).toNat + 128)

/-- A final byte (no continuation flag) carrying the low seven bits of `g`. -/
def lastByte (g : Int) : UInt8 := UInt8.ofNat (g % 128).toNat

/-- The ninth byte of the 64-bit form: the low eight bits of `g`. -/
def fullByte (g : Int) : UInt8 := UInt8.ofNat (g % 256).toNat

/-- `shiftDown k v` is `v` shifted arithmetically right by `7 * k` bits
    (Python `v >> (7 * k)`). -/
def shiftDown : Nat → Int → Int
  | 0, v => v
  | k + 1, v => shiftDown k (v / 128)

/-- `contGroups k w`: the low `7 * k` bits of `w` as `k` continuation bytes, most
    significant group first. -/
def contGroups : Nat → Int → List UInt8
  | 0, _ => []
  | k + 1, w => contGroups k (w / 128) ++ [contByte w]

/-- The `n`-byte group form of `v` (`n ≥ 1`): the low `7 * n` bits of `v` in `n`
    seven-bit groups, all but the last with the continuation flag. -/
def groupForm (n : Nat) (v : Int) : List UInt8 :=
  contGroups (n - 1) (v / 128) ++ [lastByte v]

/-- The nine-byte form of the 64-bit variants: eight continuation groups carrying
    `v / 256`, then a byte with the low eight bits of `v`. -/
def specialForm (v : Int) : List UInt8 :=
  contGroups 8 (v / 256) ++ [fullByte v]

/-- `v` fits the unsigned `n`-byte group form: its top group, `v >> 7(n-1)`, is a
    seven-bit unsigned number (for `n ≥ 1` this is `0 ≤ v < 128 ^ n`). -/
def UFits (n : Nat) (v : Int) : Prop :=
  0 ≤ shiftDown (n - 1) v ∧ shiftDown (n - 1) v < 128

/-- `v` fits the signed `n`-byte group form: its top group, `v >> 7(n-1)`, is a
    seven-bit two's-complement number (for `n ≥ 1` this is
    `-64 * 128 ^ (n-1) ≤ v < 64 * 128 ^ (n-1)`). -/
def SFits (n : Nat) (v : Int) : Prop :=
  -64 ≤ shiftDown (n - 1) v ∧ shiftDown (n - 1) v < 64

/-! ## Encoders (byte-for-byte the choices of `vlq.py`) -/

/-- Bytes `encode_uint32_vlq` emits: the shortest group form. -/
def uint32Length (v : Int) : Nat :=
  if v < 2 ^ 7 then 1 else if v < 2 ^ 14 then 2 else if v < 2 ^ 21 then 3
  else if v < 2 ^ 28 then 4 else 5

/-- Bytes `encode_int32_vlq` emits: the fewest groups with `|v| < 64 * 128^(n-1)`. -/
def int32Length (v : Int) : Nat :=
  if -2 ^ 6 < v ∧ v < 2 ^ 6 then 1 else if -2 ^ 13 < v ∧ v < 2 ^ 13 then 2
  else if -2 ^ 20 < v ∧ v < 2 ^ 20 then 3 else if -2 ^ 27 < v ∧ v < 2 ^ 27 then 4 else 5

/-- Bytes `encode_uint64_vlq` emits; 9 means the nine-byte form. -/
def uint64Length (v : Int) : Nat :=
  if v < 2 ^ 7 then 1 else if v < 2 ^ 14 then 2 else if v < 2 ^ 21 then 3
  else if v < 2 ^ 28 then 4 else if v < 2 ^ 35 then 5 else if v < 2 ^ 42 then 6
  else if v < 2 ^ 49 then 7 else if v < 2 ^ 56 then 8 else 9

/-- Bytes `encode_int64_vlq` emits; 9 means the nine-byte form. -/
def int64Length (v : Int) : Nat :=
  if -2 ^ 6 < v ∧ v < 2 ^ 6 then 1 else if -2 ^ 13 < v ∧ v < 2 ^ 13 then 2
  else if -2 ^ 20 < v ∧ v < 2 ^ 20 then 3 else if -2 ^ 27 < v ∧ v < 2 ^ 27 then 4
  else if -2 ^ 34 < v ∧ v < 2 ^ 34 then 5 else if -2 ^ 41 < v ∧ v < 2 ^ 41 then 6
  else if -2 ^ 48 < v ∧ v < 2 ^ 48 then 7 else if -2 ^ 55 < v ∧ v < 2 ^ 55 then 8 else 9

def encodeUInt32List (x : UInt32) : List UInt8 :=
  groupForm (uint32Length x.toNat) x.toNat

def encodeInt32List (x : Int32) : List UInt8 :=
  groupForm (int32Length x.toInt) x.toInt

def encodeUInt64List (x : UInt64) : List UInt8 :=
  if uint64Length x.toNat = 9 then specialForm x.toNat
  else groupForm (uint64Length x.toNat) x.toNat

def encodeInt64List (x : Int64) : List UInt8 :=
  if int64Length x.toInt = 9 then specialForm x.toInt
  else groupForm (int64Length x.toInt) x.toInt

def encodeUInt32 (x : UInt32) : ByteArray := ⟨(encodeUInt32List x).toArray⟩
def encodeInt32 (x : Int32) : ByteArray := ⟨(encodeInt32List x).toArray⟩
def encodeUInt64 (x : UInt64) : ByteArray := ⟨(encodeUInt64List x).toArray⟩
def encodeInt64 (x : Int64) : ByteArray := ⟨(encodeInt64List x).toArray⟩

/-! ## Decoders (total, mirroring the loops of `vlq.py`) -/

inductive VlqError where
  /-- The input ended inside the value ("Unexpected end of VLQ data"). -/
  | truncated
  /-- A 32-bit value whose fifth byte has the continuation flag. -/
  | unterminated
  /-- A 32-bit value outside the type (five groups carry 35 bits). -/
  | outOfRange
  deriving Repr, BEq, DecidableEq

/-- First byte, unsigned: its seven data bits. -/
def unsignedFirst (b : UInt8) : Int := ((b.toNat % 128 : Nat) : Int)

/-- First byte, signed: its seven data bits as two's complement (bit 6 is the sign). -/
def signedFirst (b : UInt8) : Int :=
  if b.toNat % 128 < 64 then ((b.toNat % 128 : Nat) : Int)
  else ((b.toNat % 128 : Nat) : Int) - 128

/-- After a continuation byte, read at most `fuel` more seven-bit groups. The flag is
    `true` when a byte without the continuation flag ended the value and `false`
    when the fuel ran out after a continuation byte. -/
def readMore : Nat → Int → List UInt8 → Except VlqError (Int × Bool × List UInt8)
  | 0, acc, rest => .ok (acc, false, rest)
  | _ + 1, _, [] => .error .truncated
  | fuel + 1, acc, b :: rest =>
    if b.toNat < 128 then .ok (acc * 128 + ((b.toNat % 128 : Nat) : Int), true, rest)
    else readMore fuel (acc * 128 + ((b.toNat % 128 : Nat) : Int)) rest

/-- Read at most `maxBytes` seven-bit groups, interpreting the first with `first`. -/
def readGroups (first : UInt8 → Int) (maxBytes : Nat) :
    List UInt8 → Except VlqError (Int × Bool × List UInt8)
  | [] => .error .truncated
  | b :: rest =>
    if b.toNat < 128 then .ok (first b, true, rest)
    else readMore (maxBytes - 1) (first b) rest

/-- `decode_uint32_vlq`: value and remaining input. -/
def decodeUInt32Value (input : List UInt8) : Except VlqError (Int × List UInt8) :=
  match readGroups unsignedFirst 5 input with
  | .error e => .error e
  | .ok (_, false, _) => .error .unterminated
  | .ok (v, true, rest) => if v ≤ 0xFFFFFFFF then .ok (v, rest) else .error .outOfRange

/-- `decode_int32_vlq`: value and remaining input. -/
def decodeInt32Value (input : List UInt8) : Except VlqError (Int × List UInt8) :=
  match readGroups signedFirst 5 input with
  | .error e => .error e
  | .ok (_, false, _) => .error .unterminated
  | .ok (v, true, rest) =>
    if -0x80000000 ≤ v ∧ v ≤ 0x7FFFFFFF then .ok (v, rest) else .error .outOfRange

/-- The 64-bit tail: after eight continuation groups a full eight-bit byte follows. -/
def finish64 : Except VlqError (Int × Bool × List UInt8) → Except VlqError (Int × List UInt8)
  | .error e => .error e
  | .ok (v, true, rest) => .ok (v, rest)
  | .ok (_, false, []) => .error .truncated
  | .ok (v, false, b :: rest) => .ok (v * 256 + (b.toNat : Int), rest)

/-- `decode_uint64_vlq`: value and remaining input. -/
def decodeUInt64Value (input : List UInt8) : Except VlqError (Int × List UInt8) :=
  finish64 (readGroups unsignedFirst 8 input)

/-- `decode_int64_vlq`: value and remaining input. -/
def decodeInt64Value (input : List UInt8) : Except VlqError (Int × List UInt8) :=
  finish64 (readGroups signedFirst 8 input)

def decodeUInt32List (input : List UInt8) : Except VlqError (UInt32 × List UInt8) :=
  match decodeUInt32Value input with
  | .error e => .error e
  | .ok (v, rest) => .ok (UInt32.ofNat v.toNat, rest)

def decodeInt32List (input : List UInt8) : Except VlqError (Int32 × List UInt8) :=
  match decodeInt32Value input with
  | .error e => .error e
  | .ok (v, rest) => .ok (Int32.ofInt v, rest)

def decodeUInt64List (input : List UInt8) : Except VlqError (UInt64 × List UInt8) :=
  match decodeUInt64Value input with
  | .error e => .error e
  | .ok (v, rest) => .ok (UInt64.ofNat v.toNat, rest)

def decodeInt64List (input : List UInt8) : Except VlqError (Int64 × List UInt8) :=
  match decodeInt64Value input with
  | .error e => .error e
  | .ok (v, rest) => .ok (Int64.ofInt v, rest)

/-! ## Cursor readers -/

/-- The at most nine bytes at the cursor: no VLQ is longer. -/
def window (cursor : Cursor) : List UInt8 :=
  (cursor.data.extract cursor.offset (cursor.offset + 9)).data.toList

def VlqError.toDecodeError (error : VlqError) (offset available : Nat) (label : String) :
    DecodeError :=
  match error with
  | .truncated => .unexpectedEnd (offset + available) 1 0
  | .unterminated => .invalidField offset s!"unterminated {label} VLQ"
  | .outOfRange => .invalidField offset s!"{label} VLQ out of range"

/-- Decode with `decode` at the cursor and advance past the consumed bytes. -/
def readWith {α : Type} (decode : List UInt8 → Except VlqError (α × List UInt8))
    (label : String) (cursor : Cursor) : Except DecodeError (α × Cursor) :=
  let input := window cursor
  match decode input with
  | .ok (x, rest) => .ok (x, { cursor with offset := cursor.offset + (input.length - rest.length) })
  | .error e => .error (e.toDecodeError cursor.offset input.length label)

def readUInt32 (cursor : Cursor) : Except DecodeError (UInt32 × Cursor) :=
  readWith decodeUInt32List "uint32" cursor

def readInt32 (cursor : Cursor) : Except DecodeError (Int32 × Cursor) :=
  readWith decodeInt32List "int32" cursor

def readUInt64 (cursor : Cursor) : Except DecodeError (UInt64 × Cursor) :=
  readWith decodeUInt64List "uint64" cursor

def readInt64 (cursor : Cursor) : Except DecodeError (Int64 × Cursor) :=
  readWith decodeInt64List "int64" cursor

/-! ## Structural lemmas -/

theorem byte_ext {a b : UInt8} (h : a.toNat = b.toNat) : a = b := UInt8.toNat_inj.1 h

@[simp] theorem contByte_toNat (g : Int) : (contByte g).toNat = (g % 128).toNat + 128 := by
  simp only [contByte, UInt8.toNat_ofNat']
  omega

@[simp] theorem lastByte_toNat (g : Int) : (lastByte g).toNat = (g % 128).toNat := by
  simp only [lastByte, UInt8.toNat_ofNat']
  omega

@[simp] theorem fullByte_toNat (g : Int) : (fullByte g).toNat = (g % 256).toNat := by
  simp only [fullByte, UInt8.toNat_ofNat']
  omega

theorem shiftDown_succ' (k : Nat) (v : Int) : shiftDown (k + 1) v = shiftDown k v / 128 := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => exact ih (v / 128)

theorem contGroups_succ' (k : Nat) (w : Int) :
    contGroups (k + 1) w = contByte (shiftDown k w) :: contGroups k w := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    rw [contGroups, ih (w / 128)]
    rfl

theorem groupForm_one (v : Int) : groupForm 1 v = [lastByte v] := rfl

theorem groupForm_succ (k : Nat) (v : Int) (hk : 1 ≤ k) :
    groupForm (k + 1) v = contByte (shiftDown k v) :: groupForm k v := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [groupForm, Nat.add_sub_cancel, contGroups_succ']
  rfl

@[simp] theorem contGroups_length (k : Nat) (w : Int) : (contGroups k w).length = k := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => simp [contGroups, ih]

theorem groupForm_length (n : Nat) (v : Int) (hn : 1 ≤ n) : (groupForm n v).length = n := by
  simp [groupForm]
  omega

@[simp] theorem specialForm_length (v : Int) : (specialForm v).length = 9 := by
  simp [specialForm]

/-- Requirements on a first-byte interpretation with value range `R`. -/
structure FirstByte (first : UInt8 → Int) (R : Int → Prop) : Prop where
  range : ∀ b, R (first b)
  cont : ∀ b, 128 ≤ b.toNat → contByte (first b) = b
  last : ∀ b, b.toNat < 128 → lastByte (first b) = b
  ofCont : ∀ s, R s → first (contByte s) = s
  ofLast : ∀ s, R s → first (lastByte s) = s

theorem unsignedFirst_spec : FirstByte unsignedFirst (fun s => 0 ≤ s ∧ s < 128) where
  range b := by simp only [unsignedFirst]; omega
  cont b h := byte_ext (by simp only [contByte_toNat, unsignedFirst]; have := b.toNat_lt; omega)
  last b h := byte_ext (by simp only [lastByte_toNat, unsignedFirst]; omega)
  ofCont s h := by simp only [unsignedFirst, contByte_toNat]; omega
  ofLast s h := by simp only [unsignedFirst, lastByte_toNat]; omega

theorem signedFirst_spec : FirstByte signedFirst (fun s => -64 ≤ s ∧ s < 64) where
  range b := by simp only [signedFirst]; split <;> omega
  cont b h := byte_ext (by
    simp only [contByte_toNat, signedFirst]; have := b.toNat_lt; split <;> omega)
  last b h := byte_ext (by simp only [lastByte_toNat, signedFirst]; split <;> omega)
  ofCont s h := by simp only [signedFirst, contByte_toNat]; split <;> omega
  ofLast s h := by simp only [signedFirst, lastByte_toNat]; split <;> omega

/-! ## Group-reading lemmas -/

/-- A value ended by a final byte is a group form whose top part is the accumulator. -/
theorem readMore_ended (fuel : Nat) (acc v : Int) (input rest : List UInt8)
    (h : readMore fuel acc input = .ok (v, true, rest)) :
    ∃ k, 1 ≤ k ∧ k ≤ fuel ∧ input = groupForm k v ++ rest ∧ shiftDown k v = acc := by
  induction fuel generalizing acc input with
  | zero => simp [readMore] at h
  | succ fuel ih =>
    cases input with
    | nil => simp [readMore] at h
    | cons b tail =>
      simp only [readMore] at h
      split at h
      · simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨1, by omega, by omega, ?_, ?_⟩
        · simp only [groupForm_one, List.cons_append, List.nil_append, List.cons.injEq, and_true]
          exact byte_ext (by simp only [lastByte_toNat]; omega)
        · simp only [shiftDown]; omega
      · obtain ⟨k, hk1, hk2, hin, hs⟩ := ih _ _ h
        refine ⟨k + 1, by omega, by omega, ?_, ?_⟩
        · rw [groupForm_succ k v hk1, hin, hs, List.cons_append]
          congr 1
          exact byte_ext (by simp only [contByte_toNat]; have := b.toNat_lt; omega)
        · rw [shiftDown_succ', hs]; omega

/-- A value cut off by the fuel is a run of continuation groups. -/
theorem readMore_cont (fuel : Nat) (acc v : Int) (input rest : List UInt8)
    (h : readMore fuel acc input = .ok (v, false, rest)) :
    input = contGroups fuel v ++ rest ∧ shiftDown fuel v = acc := by
  induction fuel generalizing acc input with
  | zero =>
    simp only [readMore, Except.ok.injEq, Prod.mk.injEq, true_and] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | succ fuel ih =>
    cases input with
    | nil => simp [readMore] at h
    | cons b tail =>
      simp only [readMore] at h
      split at h
      · simp at h
      · obtain ⟨hin, hs⟩ := ih _ _ h
        refine ⟨?_, ?_⟩
        · rw [contGroups_succ', hin, hs, List.cons_append]
          congr 1
          exact byte_ext (by simp only [contByte_toNat]; have := b.toNat_lt; omega)
        · rw [shiftDown_succ', hs]; omega

theorem readMore_groupForm (k fuel : Nat) (acc v : Int) (rest : List UInt8)
    (hk : 1 ≤ k) (hfuel : k ≤ fuel) (hs : shiftDown k v = acc) :
    readMore fuel acc (groupForm k v ++ rest) = .ok (v, true, rest) := by
  induction k generalizing fuel acc with
  | zero => omega
  | succ k ih =>
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.zero_add, groupForm_one, List.cons_append, List.nil_append, readMore, lastByte_toNat]
      have hlt : (v % 128).toNat < 128 := by omega
      simp only [hlt, ite_true, Except.ok.injEq, Prod.mk.injEq, and_true]
      simp only [shiftDown] at hs
      omega
    · rw [groupForm_succ k v (by omega), List.cons_append]
      simp only [readMore, contByte_toNat]
      have hge : ¬ (shiftDown k v % 128).toNat + 128 < 128 := by omega
      simp only [hge, ite_false]
      apply ih fuel _ (by omega) (by omega)
      rw [shiftDown_succ'] at hs
      omega

theorem readMore_contGroups (k : Nat) (acc w : Int) (rest : List UInt8)
    (hs : shiftDown k w = acc) :
    readMore k acc (contGroups k w ++ rest) = .ok (w, false, rest) := by
  induction k generalizing acc with
  | zero => simp only [shiftDown] at hs; subst hs; rfl
  | succ k ih =>
    rw [contGroups_succ', List.cons_append]
    simp only [readMore, contByte_toNat]
    have hge : ¬ (shiftDown k w % 128).toNat + 128 < 128 := by omega
    simp only [hge, ite_false]
    apply ih
    rw [shiftDown_succ'] at hs
    omega

theorem readGroups_ended {first : UInt8 → Int} {R : Int → Prop} (hf : FirstByte first R)
    (m : Nat) (hm : 1 ≤ m) (v : Int) (input rest : List UInt8)
    (h : readGroups first m input = .ok (v, true, rest)) :
    ∃ n, 1 ≤ n ∧ n ≤ m ∧ R (shiftDown (n - 1) v) ∧ input = groupForm n v ++ rest := by
  cases input with
  | nil => simp [readGroups] at h
  | cons b tail =>
    simp only [readGroups] at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨1, by omega, hm, hf.range b, ?_⟩
      rw [groupForm_one, hf.last b (by assumption)]
      rfl
    · obtain ⟨k, hk1, hk2, hin, hs⟩ := readMore_ended _ _ _ _ _ h
      refine ⟨k + 1, by omega, by omega, ?_, ?_⟩
      · simp only [Nat.add_sub_cancel, hs]; exact hf.range b
      · rw [groupForm_succ k v hk1, hin, hs, hf.cont b (by omega)]
        rfl

theorem readGroups_cont {first : UInt8 → Int} {R : Int → Prop} (hf : FirstByte first R)
    (m : Nat) (hm : 1 ≤ m) (v : Int) (input rest : List UInt8)
    (h : readGroups first m input = .ok (v, false, rest)) :
    R (shiftDown (m - 1) v) ∧ input = contGroups m v ++ rest := by
  cases input with
  | nil => simp [readGroups] at h
  | cons b tail =>
    simp only [readGroups] at h
    split at h
    · simp at h
    · obtain ⟨hin, hs⟩ := readMore_cont _ _ _ _ _ h
      refine ⟨hs ▸ hf.range b, ?_⟩
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hin hs
      rw [contGroups_succ', hs, hf.cont b (by omega), hin]
      rfl

theorem readGroups_groupForm {first : UInt8 → Int} {R : Int → Prop} (hf : FirstByte first R)
    (m n : Nat) (v : Int) (rest : List UInt8) (hn : 1 ≤ n) (hnm : n ≤ m)
    (hR : R (shiftDown (n - 1) v)) :
    readGroups first m (groupForm n v ++ rest) = .ok (v, true, rest) := by
  by_cases h1 : n = 1
  · subst h1
    simp only [groupForm_one, List.cons_append, List.nil_append, readGroups, lastByte_toNat]
    have hlt : (v % 128).toNat < 128 := by omega
    simp only [hlt, ite_true, Except.ok.injEq, Prod.mk.injEq, and_true]
    exact hf.ofLast v hR
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hR
    rw [groupForm_succ k v (by omega), List.cons_append]
    simp only [readGroups, contByte_toNat]
    have hge : ¬ (shiftDown k v % 128).toNat + 128 < 128 := by omega
    simp only [hge, ite_false, hf.ofCont _ hR]
    exact readMore_groupForm k (m - 1) _ v rest (by omega) (by omega) rfl

theorem readGroups_contGroups {first : UInt8 → Int} {R : Int → Prop} (hf : FirstByte first R)
    (m : Nat) (hm : 1 ≤ m) (w : Int) (rest : List UInt8) (hR : R (shiftDown (m - 1) w)) :
    readGroups first m (contGroups m w ++ rest) = .ok (w, false, rest) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hR
  rw [contGroups_succ', List.cons_append]
  simp only [readGroups, contByte_toNat]
  have hge : ¬ (shiftDown j w % 128).toNat + 128 < 128 := by omega
  simp only [hge, ite_false, hf.ofCont _ hR, Nat.add_sub_cancel]
  exact readMore_contGroups j _ w rest rfl

/-- Fitting a group form persists at every longer length. -/
theorem uFits_mono {n m : Nat} {v : Int} (h : UFits n v) (hnm : n ≤ m) : UFits m v := by
  induction m with
  | zero => have : n = 0 := by omega
            subst this; exact h
  | succ m ih =>
    by_cases hn : n = m + 1
    · subst hn; exact h
    · have := ih (by omega)
      unfold UFits at *
      by_cases hm : m = 0
      · subst hm
        have hn0 : n = 0 := by omega
        subst hn0; exact h
      · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at *
        rw [shiftDown_succ']
        omega

theorem sFits_mono {n m : Nat} {v : Int} (h : SFits n v) (hnm : n ≤ m) : SFits m v := by
  induction m with
  | zero => have : n = 0 := by omega
            subst this; exact h
  | succ m ih =>
    by_cases hn : n = m + 1
    · subst hn; exact h
    · have := ih (by omega)
      unfold SFits at *
      by_cases hm : m = 0
      · subst hm
        have hn0 : n = 0 := by omega
        subst hn0; exact h
      · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at *
        rw [shiftDown_succ']
        omega

theorem shiftDown_nonneg (k : Nat) (v : Int) (h : 0 ≤ shiftDown k v) : 0 ≤ v := by
  induction k generalizing v with
  | zero => exact h
  | succ k ih => have := ih (v / 128) h; omega

/-! ## Encoder lengths -/

theorem uint32Length_cases (v : Int) :
    (uint32Length v = 1 ∧ v < 2 ^ 7) ∨ (uint32Length v = 2 ∧ 2 ^ 7 ≤ v ∧ v < 2 ^ 14) ∨
    (uint32Length v = 3 ∧ 2 ^ 14 ≤ v ∧ v < 2 ^ 21) ∨
    (uint32Length v = 4 ∧ 2 ^ 21 ≤ v ∧ v < 2 ^ 28) ∨ (uint32Length v = 5 ∧ 2 ^ 28 ≤ v) := by
  unfold uint32Length
  by_cases h1 : v < 2 ^ 7
  · rw [ite_eq_left h1]
    exact (Or.inl ⟨rfl, by omega⟩)
  rw [ite_eq_right h1]
  by_cases h2 : v < 2 ^ 14
  · rw [ite_eq_left h2]
    exact (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))
  rw [ite_eq_right h2]
  clear h1
  by_cases h3 : v < 2 ^ 21
  · rw [ite_eq_left h3]
    exact (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)))
  rw [ite_eq_right h3]
  clear h2
  by_cases h4 : v < 2 ^ 28
  · rw [ite_eq_left h4]
    exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))))
  rw [ite_eq_right h4]
  clear h3
  exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))))

theorem int32Length_cases (v : Int) :
    (int32Length v = 1 ∧ -2 ^ 6 < v ∧ v < 2 ^ 6) ∨
    (int32Length v = 2 ∧ -2 ^ 13 < v ∧ v < 2 ^ 13 ∧ ¬ (-2 ^ 6 < v ∧ v < 2 ^ 6)) ∨
    (int32Length v = 3 ∧ -2 ^ 20 < v ∧ v < 2 ^ 20 ∧ ¬ (-2 ^ 13 < v ∧ v < 2 ^ 13)) ∨
    (int32Length v = 4 ∧ -2 ^ 27 < v ∧ v < 2 ^ 27 ∧ ¬ (-2 ^ 20 < v ∧ v < 2 ^ 20)) ∨
    (int32Length v = 5 ∧ ¬ (-2 ^ 27 < v ∧ v < 2 ^ 27)) := by
  unfold int32Length
  by_cases h1 : -2 ^ 6 < v ∧ v < 2 ^ 6
  · rw [ite_eq_left h1]
    exact (Or.inl ⟨rfl, by omega, by omega⟩)
  rw [ite_eq_right h1]
  by_cases h2 : -2 ^ 13 < v ∧ v < 2 ^ 13
  · rw [ite_eq_left h2]
    exact (Or.inr (Or.inl ⟨rfl, by omega, by omega, h1⟩))
  rw [ite_eq_right h2]
  clear h1
  by_cases h3 : -2 ^ 20 < v ∧ v < 2 ^ 20
  · rw [ite_eq_left h3]
    exact (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega, h2⟩)))
  rw [ite_eq_right h3]
  clear h2
  by_cases h4 : -2 ^ 27 < v ∧ v < 2 ^ 27
  · rw [ite_eq_left h4]
    exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega, h3⟩))))
  rw [ite_eq_right h4]
  clear h3
  exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h4⟩))))

theorem uint64Length_cases (v : Int) :
    (uint64Length v = 1 ∧ v < 2 ^ 7) ∨ (uint64Length v = 2 ∧ 2 ^ 7 ≤ v ∧ v < 2 ^ 14) ∨
    (uint64Length v = 3 ∧ 2 ^ 14 ≤ v ∧ v < 2 ^ 21) ∨
    (uint64Length v = 4 ∧ 2 ^ 21 ≤ v ∧ v < 2 ^ 28) ∨
    (uint64Length v = 5 ∧ 2 ^ 28 ≤ v ∧ v < 2 ^ 35) ∨
    (uint64Length v = 6 ∧ 2 ^ 35 ≤ v ∧ v < 2 ^ 42) ∨
    (uint64Length v = 7 ∧ 2 ^ 42 ≤ v ∧ v < 2 ^ 49) ∨
    (uint64Length v = 8 ∧ 2 ^ 49 ≤ v ∧ v < 2 ^ 56) ∨ (uint64Length v = 9 ∧ 2 ^ 56 ≤ v) := by
  unfold uint64Length
  by_cases h1 : v < 2 ^ 7
  · rw [ite_eq_left h1]
    exact (Or.inl ⟨rfl, by omega⟩)
  rw [ite_eq_right h1]
  by_cases h2 : v < 2 ^ 14
  · rw [ite_eq_left h2]
    exact (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))
  rw [ite_eq_right h2]
  clear h1
  by_cases h3 : v < 2 ^ 21
  · rw [ite_eq_left h3]
    exact (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)))
  rw [ite_eq_right h3]
  clear h2
  by_cases h4 : v < 2 ^ 28
  · rw [ite_eq_left h4]
    exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))))
  rw [ite_eq_right h4]
  clear h3
  by_cases h5 : v < 2 ^ 35
  · rw [ite_eq_left h5]
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)))))
  rw [ite_eq_right h5]
  clear h4
  by_cases h6 : v < 2 ^ 42
  · rw [ite_eq_left h6]
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))))))
  rw [ite_eq_right h6]
  clear h5
  by_cases h7 : v < 2 ^ 49
  · rw [ite_eq_left h7]
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)))))))
  rw [ite_eq_right h7]
  clear h6
  by_cases h8 : v < 2 ^ 56
  · rw [ite_eq_left h8]
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))))))))
  rw [ite_eq_right h8]
  clear h7
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))))))))

theorem int64Length_cases (v : Int) :
    (int64Length v = 1 ∧ -2 ^ 6 < v ∧ v < 2 ^ 6) ∨
    (int64Length v = 2 ∧ -2 ^ 13 < v ∧ v < 2 ^ 13 ∧ ¬ (-2 ^ 6 < v ∧ v < 2 ^ 6)) ∨
    (int64Length v = 3 ∧ -2 ^ 20 < v ∧ v < 2 ^ 20 ∧ ¬ (-2 ^ 13 < v ∧ v < 2 ^ 13)) ∨
    (int64Length v = 4 ∧ -2 ^ 27 < v ∧ v < 2 ^ 27 ∧ ¬ (-2 ^ 20 < v ∧ v < 2 ^ 20)) ∨
    (int64Length v = 5 ∧ -2 ^ 34 < v ∧ v < 2 ^ 34 ∧ ¬ (-2 ^ 27 < v ∧ v < 2 ^ 27)) ∨
    (int64Length v = 6 ∧ -2 ^ 41 < v ∧ v < 2 ^ 41 ∧ ¬ (-2 ^ 34 < v ∧ v < 2 ^ 34)) ∨
    (int64Length v = 7 ∧ -2 ^ 48 < v ∧ v < 2 ^ 48 ∧ ¬ (-2 ^ 41 < v ∧ v < 2 ^ 41)) ∨
    (int64Length v = 8 ∧ -2 ^ 55 < v ∧ v < 2 ^ 55 ∧ ¬ (-2 ^ 48 < v ∧ v < 2 ^ 48)) ∨
    (int64Length v = 9 ∧ ¬ (-2 ^ 55 < v ∧ v < 2 ^ 55)) := by
  unfold int64Length
  by_cases h1 : -2 ^ 6 < v ∧ v < 2 ^ 6
  · rw [ite_eq_left h1]
    exact (Or.inl ⟨rfl, by omega, by omega⟩)
  rw [ite_eq_right h1]
  by_cases h2 : -2 ^ 13 < v ∧ v < 2 ^ 13
  · rw [ite_eq_left h2]
    exact (Or.inr (Or.inl ⟨rfl, by omega, by omega, h1⟩))
  rw [ite_eq_right h2]
  clear h1
  by_cases h3 : -2 ^ 20 < v ∧ v < 2 ^ 20
  · rw [ite_eq_left h3]
    exact (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega, h2⟩)))
  rw [ite_eq_right h3]
  clear h2
  by_cases h4 : -2 ^ 27 < v ∧ v < 2 ^ 27
  · rw [ite_eq_left h4]
    exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega, h3⟩))))
  rw [ite_eq_right h4]
  clear h3
  by_cases h5 : -2 ^ 34 < v ∧ v < 2 ^ 34
  · rw [ite_eq_left h5]
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega, h4⟩)))))
  rw [ite_eq_right h5]
  clear h4
  by_cases h6 : -2 ^ 41 < v ∧ v < 2 ^ 41
  · rw [ite_eq_left h6]
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega, h5⟩))))))
  rw [ite_eq_right h6]
  clear h5
  by_cases h7 : -2 ^ 48 < v ∧ v < 2 ^ 48
  · rw [ite_eq_left h7]
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega, h6⟩)))))))
  rw [ite_eq_right h7]
  clear h6
  by_cases h8 : -2 ^ 55 < v ∧ v < 2 ^ 55
  · rw [ite_eq_left h8]
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega, h7⟩))))))))
  rw [ite_eq_right h8]
  clear h7
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h8⟩))))))))

theorem uint32Length_bounds (v : Int) : 1 ≤ uint32Length v ∧ uint32Length v ≤ 5 := by
  have := uint32Length_cases v; omega

theorem int32Length_bounds (v : Int) : 1 ≤ int32Length v ∧ int32Length v ≤ 5 := by
  have := int32Length_cases v; omega

theorem uint64Length_bounds (v : Int) : 1 ≤ uint64Length v ∧ uint64Length v ≤ 9 := by
  have := uint64Length_cases v; omega

theorem int64Length_bounds (v : Int) : 1 ≤ int64Length v ∧ int64Length v ≤ 9 := by
  have := int64Length_cases v; omega

/-- The unsigned 32-bit encoder's length fits the value. -/
theorem uint32Length_fits (v : Int) (h0 : 0 ≤ v) (h1 : v < 2 ^ 32) : UFits (uint32Length v) v := by
  have := uint32Length_cases v
  rcases this with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
    (rw [h]; simp only [UFits, Nat.reduceSub, shiftDown]; omega)

theorem int32Length_fits (v : Int) (h0 : -2 ^ 31 ≤ v) (h1 : v < 2 ^ 31) :
    SFits (int32Length v) v := by
  have := int32Length_cases v
  rcases this with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
    (rw [h]; simp only [SFits, Nat.reduceSub, shiftDown]; omega)

theorem uint64Length_fits (v : Int) (h0 : 0 ≤ v) (h9 : uint64Length v ≠ 9) :
    UFits (uint64Length v) v := by
  have := uint64Length_cases v
  rcases this with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
      ⟨h, _⟩ <;>
    (rw [h] at h9 ⊢; simp only [UFits, Nat.reduceSub, shiftDown]; omega)

theorem int64Length_fits (v : Int) (h9 : int64Length v ≠ 9) : SFits (int64Length v) v := by
  have := int64Length_cases v
  rcases this with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
      ⟨h, _⟩ <;>
    (rw [h] at h9 ⊢; simp only [SFits, Nat.reduceSub, shiftDown]; omega)

/-- The unsigned encoders are shortest: no shorter group form holds the value. -/
theorem uint32Length_minimal (v : Int) (n : Nat) (hn : 1 ≤ n) (hlt : n < uint32Length v) :
    ¬ UFits n v := by
  have := uint32Length_cases v
  obtain rfl | rfl | rfl | rfl : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  all_goals (simp only [UFits, Nat.reduceSub, shiftDown]; omega)

theorem uint64Length_minimal (v : Int) (n : Nat) (hn : 1 ≤ n) (hn8 : n ≤ 8)
    (hlt : n < uint64Length v) : ¬ UFits n v := by
  have := uint64Length_cases v
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  all_goals (simp only [UFits, Nat.reduceSub, shiftDown]; omega)

/-- The signed encoders are shortest except at `-64 * 128 ^ (n - 1)`, which fits `n`
    bytes but gets more (`vlq.py` compares `abs(value)` with `0x40 << 7k`). -/
theorem int32Length_shortest_except (v : Int) (n : Nat) (hn : 1 ≤ n) (hlt : n < int32Length v)
    (hfit : SFits n v) : v = -64 * 128 ^ (n - 1) := by
  have := int32Length_cases v
  obtain rfl | rfl | rfl | rfl : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  all_goals (simp only [SFits, Nat.reduceSub, shiftDown] at hfit; simp only [Nat.reduceSub, Int.reducePow]; omega)

theorem int64Length_shortest_except (v : Int) (n : Nat) (hn : 1 ≤ n) (hn8 : n ≤ 8)
    (hlt : n < int64Length v) (hfit : SFits n v) : v = -64 * 128 ^ (n - 1) := by
  have := int64Length_cases v
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  all_goals (simp only [SFits, Nat.reduceSub, shiftDown] at hfit; simp only [Nat.reduceSub, Int.reducePow]; omega)

/-- Exact encoded lengths. -/
theorem encodeUInt32List_length (x : UInt32) :
    (encodeUInt32List x).length = uint32Length x.toNat :=
  groupForm_length _ _ (uint32Length_bounds _).1

theorem encodeInt32List_length (x : Int32) :
    (encodeInt32List x).length = int32Length x.toInt :=
  groupForm_length _ _ (int32Length_bounds _).1

theorem encodeUInt64List_length (x : UInt64) :
    (encodeUInt64List x).length = uint64Length x.toNat := by
  unfold encodeUInt64List
  split
  · simp only [specialForm_length]; omega
  · exact groupForm_length _ _ (uint64Length_bounds _).1

theorem encodeInt64List_length (x : Int64) :
    (encodeInt64List x).length = int64Length x.toInt := by
  unfold encodeInt64List
  split
  · simp only [specialForm_length]; omega
  · exact groupForm_length _ _ (int64Length_bounds _).1

theorem encodeUInt32_length_bounds (x : UInt32) :
    1 ≤ (encodeUInt32List x).length ∧ (encodeUInt32List x).length ≤ 5 := by
  rw [encodeUInt32List_length]; exact uint32Length_bounds _

theorem encodeInt32_length_bounds (x : Int32) :
    1 ≤ (encodeInt32List x).length ∧ (encodeInt32List x).length ≤ 5 := by
  rw [encodeInt32List_length]; exact int32Length_bounds _

theorem encodeUInt64_length_bounds (x : UInt64) :
    1 ≤ (encodeUInt64List x).length ∧ (encodeUInt64List x).length ≤ 9 := by
  rw [encodeUInt64List_length]; exact uint64Length_bounds _

theorem encodeInt64_length_bounds (x : Int64) :
    1 ≤ (encodeInt64List x).length ∧ (encodeInt64List x).length ≤ 9 := by
  rw [encodeInt64List_length]; exact int64Length_bounds _

/-! ## Exact acceptance: which byte strings each decoder accepts -/

theorem uint32_ofInt_toNat (x : UInt32) : UInt32.ofNat (((x.toNat : Nat) : Int).toNat) = x := by
  simp

theorem int32_ofInt_toInt (x : Int32) : Int32.ofInt x.toInt = x :=
  Int32.toInt_inj.1 (Int32.toInt_ofInt_of_le x.le_toInt x.toInt_lt)

theorem uint64_ofInt_toNat (x : UInt64) : UInt64.ofNat (((x.toNat : Nat) : Int).toNat) = x := by
  simp

theorem int64_ofInt_toInt (x : Int64) : Int64.ofInt x.toInt = x :=
  Int64.toInt_inj.1 (Int64.toInt_ofInt_of_le x.le_toInt x.toInt_lt)

/-- Every group form that holds the value decodes to it, leaving the rest untouched. -/
theorem decodeUInt32List_groupForm (x : UInt32) (n : Nat) (rest : List UInt8)
    (hn : 1 ≤ n) (hn5 : n ≤ 5) (hfit : UFits n x.toNat) :
    decodeUInt32List (groupForm n x.toNat ++ rest) = .ok (x, rest) := by
  have hx := x.toNat_lt
  simp only [decodeUInt32List, decodeUInt32Value,
    readGroups_groupForm unsignedFirst_spec 5 n _ rest hn hn5 hfit]
  have hle : ((x.toNat : Nat) : Int) ≤ 0xFFFFFFFF := by omega
  simp only [hle, ite_true, uint32_ofInt_toNat]

theorem decodeInt32List_groupForm (x : Int32) (n : Nat) (rest : List UInt8)
    (hn : 1 ≤ n) (hn5 : n ≤ 5) (hfit : SFits n x.toInt) :
    decodeInt32List (groupForm n x.toInt ++ rest) = .ok (x, rest) := by
  have h1 := x.le_toInt
  have h2 := x.toInt_lt
  simp only [decodeInt32List, decodeInt32Value,
    readGroups_groupForm signedFirst_spec 5 n _ rest hn hn5 hfit]
  have hr : -0x80000000 ≤ x.toInt ∧ x.toInt ≤ 0x7FFFFFFF := by omega
  simp only [hr, and_self, ite_true, int32_ofInt_toInt]

theorem decodeUInt64List_groupForm (x : UInt64) (n : Nat) (rest : List UInt8)
    (hn : 1 ≤ n) (hn8 : n ≤ 8) (hfit : UFits n x.toNat) :
    decodeUInt64List (groupForm n x.toNat ++ rest) = .ok (x, rest) := by
  simp only [decodeUInt64List, decodeUInt64Value,
    readGroups_groupForm unsignedFirst_spec 8 n _ rest hn hn8 hfit, finish64,
    uint64_ofInt_toNat]

theorem decodeInt64List_groupForm (x : Int64) (n : Nat) (rest : List UInt8)
    (hn : 1 ≤ n) (hn8 : n ≤ 8) (hfit : SFits n x.toInt) :
    decodeInt64List (groupForm n x.toInt ++ rest) = .ok (x, rest) := by
  simp only [decodeInt64List, decodeInt64Value,
    readGroups_groupForm signedFirst_spec 8 n _ rest hn hn8 hfit, finish64, int64_ofInt_toInt]

/-- The nine-byte form decodes to every unsigned 64-bit value. -/
theorem decodeUInt64List_specialForm (x : UInt64) (rest : List UInt8) :
    decodeUInt64List (specialForm x.toNat ++ rest) = .ok (x, rest) := by
  have hx := x.toNat_lt
  have hR : 0 ≤ shiftDown (8 - 1) ((x.toNat : Int) / 256) ∧
      shiftDown (8 - 1) ((x.toNat : Int) / 256) < 128 := by
    simp only [Nat.reduceSub, shiftDown]; omega
  simp only [decodeUInt64List, decodeUInt64Value, specialForm, List.append_assoc,
    List.singleton_append, readGroups_contGroups unsignedFirst_spec 8 (by omega) _ _ hR,
    finish64, fullByte_toNat]
  have hv : ((x.toNat : Int) / 256 * 256 + (((x.toNat : Int) % 256).toNat : Int)) =
      (x.toNat : Int) := by omega
  rw [hv, uint64_ofInt_toNat]

theorem decodeInt64List_specialForm (x : Int64) (rest : List UInt8) :
    decodeInt64List (specialForm x.toInt ++ rest) = .ok (x, rest) := by
  have h1 := x.le_toInt
  have h2 := x.toInt_lt
  have hR : -64 ≤ shiftDown (8 - 1) (x.toInt / 256) ∧ shiftDown (8 - 1) (x.toInt / 256) < 64 := by
    simp only [Nat.reduceSub, shiftDown]; omega
  simp only [decodeInt64List, decodeInt64Value, specialForm, List.append_assoc,
    List.singleton_append, readGroups_contGroups signedFirst_spec 8 (by omega) _ _ hR,
    finish64, fullByte_toNat]
  have hv : x.toInt / 256 * 256 + ((x.toInt % 256).toNat : Int) = x.toInt := by omega
  rw [hv, int64_ofInt_toInt]

/-- Raw value of an accepted unsigned 32-bit input. -/
theorem decodeUInt32Value_spec (input rest : List UInt8) (v : Int)
    (h : decodeUInt32Value input = .ok (v, rest)) :
    0 ≤ v ∧ v ≤ 0xFFFFFFFF ∧
      ∃ n, 1 ≤ n ∧ n ≤ 5 ∧ UFits n v ∧ input = groupForm n v ++ rest := by
  unfold decodeUInt32Value at h
  split at h
  · simp at h
  · simp at h
  · rename_i w rest' hread
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨n, hn1, hn5, hR, hin⟩ := readGroups_ended unsignedFirst_spec 5 (by omega) _ _ _ hread
      exact ⟨shiftDown_nonneg _ _ hR.1, by assumption, n, hn1, hn5, hR, hin⟩
    · simp at h

theorem decodeInt32Value_spec (input rest : List UInt8) (v : Int)
    (h : decodeInt32Value input = .ok (v, rest)) :
    -0x80000000 ≤ v ∧ v ≤ 0x7FFFFFFF ∧
      ∃ n, 1 ≤ n ∧ n ≤ 5 ∧ SFits n v ∧ input = groupForm n v ++ rest := by
  unfold decodeInt32Value at h
  split at h
  · simp at h
  · simp at h
  · rename_i w rest' hread
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨n, hn1, hn5, hR, hin⟩ := readGroups_ended signedFirst_spec 5 (by omega) _ _ _ hread
      rename_i hrange
      exact ⟨hrange.1, hrange.2, n, hn1, hn5, hR, hin⟩
    · simp at h

/-- Raw value of an accepted unsigned 64-bit input: it always fits the type, so the
    absent range check in `decode_uint64_vlq` loses nothing. -/
theorem decodeUInt64Value_spec (input rest : List UInt8) (v : Int)
    (h : decodeUInt64Value input = .ok (v, rest)) :
    0 ≤ v ∧ v < 2 ^ 64 ∧
      ((∃ n, 1 ≤ n ∧ n ≤ 8 ∧ UFits n v ∧ input = groupForm n v ++ rest) ∨
        input = specialForm v ++ rest) := by
  unfold decodeUInt64Value finish64 at h
  split at h
  · simp at h
  · rename_i w rest' hread
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨n, hn1, hn8, hR, hin⟩ := readGroups_ended unsignedFirst_spec 8 (by omega) _ _ _ hread
    have h8 := uFits_mono hR hn8
    simp only [UFits, Nat.reduceSub, shiftDown] at h8
    exact ⟨shiftDown_nonneg _ _ hR.1, by omega, Or.inl ⟨n, hn1, hn8, hR, hin⟩⟩
  · simp at h
  · rename_i w b rest' hread
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hR, hin⟩ := readGroups_cont unsignedFirst_spec 8 (by omega) _ _ _ hread
    simp only [Nat.reduceSub, shiftDown] at hR
    have hb := b.toNat_lt
    refine ⟨by omega, by omega, Or.inr ?_⟩
    have hdiv : (w * 256 + (b.toNat : Int)) / 256 = w := by omega
    rw [hin, specialForm, hdiv, List.append_assoc]
    congr 2
    exact byte_ext (by simp only [fullByte_toNat]; omega)

theorem decodeInt64Value_spec (input rest : List UInt8) (v : Int)
    (h : decodeInt64Value input = .ok (v, rest)) :
    -2 ^ 63 ≤ v ∧ v < 2 ^ 63 ∧
      ((∃ n, 1 ≤ n ∧ n ≤ 8 ∧ SFits n v ∧ input = groupForm n v ++ rest) ∨
        input = specialForm v ++ rest) := by
  unfold decodeInt64Value finish64 at h
  split at h
  · simp at h
  · rename_i w rest' hread
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨n, hn1, hn8, hR, hin⟩ := readGroups_ended signedFirst_spec 8 (by omega) _ _ _ hread
    have h8 := sFits_mono hR hn8
    simp only [SFits, Nat.reduceSub, shiftDown] at h8
    exact ⟨by omega, by omega, Or.inl ⟨n, hn1, hn8, hR, hin⟩⟩
  · simp at h
  · rename_i w b rest' hread
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hR, hin⟩ := readGroups_cont signedFirst_spec 8 (by omega) _ _ _ hread
    simp only [Nat.reduceSub, shiftDown] at hR
    have hb := b.toNat_lt
    refine ⟨by omega, by omega, Or.inr ?_⟩
    have hdiv : (w * 256 + (b.toNat : Int)) / 256 = w := by omega
    rw [hin, specialForm, hdiv, List.append_assoc]
    congr 2
    exact byte_ext (by simp only [fullByte_toNat]; omega)

/-- `decode_uint32_vlq` accepts exactly the group forms of one to five bytes that hold
    the value; the remaining input is returned untouched. -/
theorem decodeUInt32List_eq_ok_iff (input rest : List UInt8) (x : UInt32) :
    decodeUInt32List input = .ok (x, rest) ↔
      ∃ n, 1 ≤ n ∧ n ≤ 5 ∧ UFits n x.toNat ∧ input = groupForm n x.toNat ++ rest := by
  constructor
  · intro h
    unfold decodeUInt32List at h
    split at h
    · simp at h
    · rename_i v rest' hv
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h0, h1, n, hn1, hn5, hR, hin⟩ := decodeUInt32Value_spec _ _ _ hv
      have hx : (((UInt32.ofNat v.toNat).toNat : Nat) : Int) = v := by
        simp only [UInt32.toNat_ofNat']; omega
      rw [hx]
      exact ⟨n, hn1, hn5, hR, hin⟩
  · rintro ⟨n, hn1, hn5, hR, rfl⟩
    exact decodeUInt32List_groupForm x n rest hn1 hn5 hR

theorem decodeInt32List_eq_ok_iff (input rest : List UInt8) (x : Int32) :
    decodeInt32List input = .ok (x, rest) ↔
      ∃ n, 1 ≤ n ∧ n ≤ 5 ∧ SFits n x.toInt ∧ input = groupForm n x.toInt ++ rest := by
  constructor
  · intro h
    unfold decodeInt32List at h
    split at h
    · simp at h
    · rename_i v rest' hv
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h0, h1, n, hn1, hn5, hR, hin⟩ := decodeInt32Value_spec _ _ _ hv
      have hx : (Int32.ofInt v).toInt = v := Int32.toInt_ofInt_of_le (by omega) (by omega)
      rw [hx]
      exact ⟨n, hn1, hn5, hR, hin⟩
  · rintro ⟨n, hn1, hn5, hR, rfl⟩
    exact decodeInt32List_groupForm x n rest hn1 hn5 hR

/-- `decode_uint64_vlq` accepts exactly the group forms of one to eight bytes that hold
    the value and the nine-byte form of every value. -/
theorem decodeUInt64List_eq_ok_iff (input rest : List UInt8) (x : UInt64) :
    decodeUInt64List input = .ok (x, rest) ↔
      (∃ n, 1 ≤ n ∧ n ≤ 8 ∧ UFits n x.toNat ∧ input = groupForm n x.toNat ++ rest) ∨
        input = specialForm x.toNat ++ rest := by
  constructor
  · intro h
    unfold decodeUInt64List at h
    split at h
    · simp at h
    · rename_i v rest' hv
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h0, h1, hforms⟩ := decodeUInt64Value_spec _ _ _ hv
      have hx : (((UInt64.ofNat v.toNat).toNat : Nat) : Int) = v := by
        simp only [UInt64.toNat_ofNat']; omega
      rw [hx]
      exact hforms
  · rintro (⟨n, hn1, hn8, hR, rfl⟩ | rfl)
    · exact decodeUInt64List_groupForm x n rest hn1 hn8 hR
    · exact decodeUInt64List_specialForm x rest

theorem decodeInt64List_eq_ok_iff (input rest : List UInt8) (x : Int64) :
    decodeInt64List input = .ok (x, rest) ↔
      (∃ n, 1 ≤ n ∧ n ≤ 8 ∧ SFits n x.toInt ∧ input = groupForm n x.toInt ++ rest) ∨
        input = specialForm x.toInt ++ rest := by
  constructor
  · intro h
    unfold decodeInt64List at h
    split at h
    · simp at h
    · rename_i v rest' hv
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h0, h1, hforms⟩ := decodeInt64Value_spec _ _ _ hv
      have hx : (Int64.ofInt v).toInt = v := Int64.toInt_ofInt_of_le (by omega) (by omega)
      rw [hx]
      exact hforms
  · rintro (⟨n, hn1, hn8, hR, rfl⟩ | rfl)
    · exact decodeInt64List_groupForm x n rest hn1 hn8 hR
    · exact decodeInt64List_specialForm x rest

/-! ## Round trips over the full value range -/

theorem decodeUInt32List_encodeUInt32List (x : UInt32) (rest : List UInt8) :
    decodeUInt32List (encodeUInt32List x ++ rest) = .ok (x, rest) := by
  have hx := x.toNat_lt
  exact decodeUInt32List_groupForm x _ rest (uint32Length_bounds _).1 (uint32Length_bounds _).2
    (uint32Length_fits _ (by omega) (by omega))

theorem decodeInt32List_encodeInt32List (x : Int32) (rest : List UInt8) :
    decodeInt32List (encodeInt32List x ++ rest) = .ok (x, rest) :=
  decodeInt32List_groupForm x _ rest (int32Length_bounds _).1 (int32Length_bounds _).2
    (int32Length_fits _ x.le_toInt x.toInt_lt)

theorem decodeUInt64List_encodeUInt64List (x : UInt64) (rest : List UInt8) :
    decodeUInt64List (encodeUInt64List x ++ rest) = .ok (x, rest) := by
  unfold encodeUInt64List
  split
  · exact decodeUInt64List_specialForm x rest
  · rename_i h9
    have := uint64Length_bounds (x.toNat : Int)
    exact decodeUInt64List_groupForm x _ rest this.1 (by omega)
      (uint64Length_fits _ (by omega) h9)

theorem decodeInt64List_encodeInt64List (x : Int64) (rest : List UInt8) :
    decodeInt64List (encodeInt64List x ++ rest) = .ok (x, rest) := by
  unfold encodeInt64List
  split
  · exact decodeInt64List_specialForm x rest
  · rename_i h9
    have := int64Length_bounds x.toInt
    exact decodeInt64List_groupForm x _ rest this.1 (by omega) (int64Length_fits _ h9)

/-! ## Canonicity: an accepted input re-encodes to the same bytes exactly when it has
the encoder's length; the longer accepted forms are characterised above. -/

theorem decodeUInt32List_canonical (input rest : List UInt8) (x : UInt32)
    (h : decodeUInt32List input = .ok (x, rest))
    (hlen : input.length = (encodeUInt32List x).length + rest.length) :
    input = encodeUInt32List x ++ rest := by
  obtain ⟨n, hn1, _, _, rfl⟩ := (decodeUInt32List_eq_ok_iff _ _ _).1 h
  simp only [List.length_append, groupForm_length _ _ hn1, encodeUInt32List_length] at hlen
  have hn : n = uint32Length x.toNat := by omega
  simp only [encodeUInt32List, hn]

theorem decodeInt32List_canonical (input rest : List UInt8) (x : Int32)
    (h : decodeInt32List input = .ok (x, rest))
    (hlen : input.length = (encodeInt32List x).length + rest.length) :
    input = encodeInt32List x ++ rest := by
  obtain ⟨n, hn1, _, _, rfl⟩ := (decodeInt32List_eq_ok_iff _ _ _).1 h
  simp only [List.length_append, groupForm_length _ _ hn1, encodeInt32List_length] at hlen
  have hn : n = int32Length x.toInt := by omega
  simp only [encodeInt32List, hn]

theorem decodeUInt64List_canonical (input rest : List UInt8) (x : UInt64)
    (h : decodeUInt64List input = .ok (x, rest))
    (hlen : input.length = (encodeUInt64List x).length + rest.length) :
    input = encodeUInt64List x ++ rest := by
  rw [encodeUInt64List_length] at hlen
  unfold encodeUInt64List
  rcases (decodeUInt64List_eq_ok_iff _ _ _).1 h with ⟨n, hn1, hn8, _, rfl⟩ | rfl
  · simp only [List.length_append, groupForm_length _ _ hn1] at hlen
    have h9 : ¬ uint64Length x.toNat = 9 := by omega
    have hn : n = uint64Length x.toNat := by omega
    simp only [h9, ↓reduceIte, hn]
  · simp only [List.length_append, specialForm_length] at hlen
    have h9 : uint64Length x.toNat = 9 := by omega
    simp only [h9, ↓reduceIte]

theorem decodeInt64List_canonical (input rest : List UInt8) (x : Int64)
    (h : decodeInt64List input = .ok (x, rest))
    (hlen : input.length = (encodeInt64List x).length + rest.length) :
    input = encodeInt64List x ++ rest := by
  rw [encodeInt64List_length] at hlen
  unfold encodeInt64List
  rcases (decodeInt64List_eq_ok_iff _ _ _).1 h with ⟨n, hn1, hn8, _, rfl⟩ | rfl
  · simp only [List.length_append, groupForm_length _ _ hn1] at hlen
    have h9 : ¬ int64Length x.toInt = 9 := by omega
    have hn : n = int64Length x.toInt := by omega
    simp only [h9, ↓reduceIte, hn]
  · simp only [List.length_append, specialForm_length] at hlen
    have h9 : int64Length x.toInt = 9 := by omega
    simp only [h9, ↓reduceIte]

/-- Every accepted input consumes one to five bytes (32-bit) and leaves a suffix. -/
theorem decodeUInt32List_consumes (input rest : List UInt8) (x : UInt32)
    (h : decodeUInt32List input = .ok (x, rest)) :
    ∃ pre, input = pre ++ rest ∧ 1 ≤ pre.length ∧ pre.length ≤ 5 := by
  obtain ⟨n, hn1, hn5, _, rfl⟩ := (decodeUInt32List_eq_ok_iff _ _ _).1 h
  exact ⟨_, rfl, by rw [groupForm_length _ _ hn1]; omega, by rw [groupForm_length _ _ hn1]; omega⟩

theorem decodeInt32List_consumes (input rest : List UInt8) (x : Int32)
    (h : decodeInt32List input = .ok (x, rest)) :
    ∃ pre, input = pre ++ rest ∧ 1 ≤ pre.length ∧ pre.length ≤ 5 := by
  obtain ⟨n, hn1, hn5, _, rfl⟩ := (decodeInt32List_eq_ok_iff _ _ _).1 h
  exact ⟨_, rfl, by rw [groupForm_length _ _ hn1]; omega, by rw [groupForm_length _ _ hn1]; omega⟩

theorem decodeUInt64List_consumes (input rest : List UInt8) (x : UInt64)
    (h : decodeUInt64List input = .ok (x, rest)) :
    ∃ pre, input = pre ++ rest ∧ 1 ≤ pre.length ∧ pre.length ≤ 9 := by
  rcases (decodeUInt64List_eq_ok_iff _ _ _).1 h with ⟨n, hn1, hn8, _, rfl⟩ | rfl
  · exact ⟨_, rfl, by rw [groupForm_length _ _ hn1]; omega,
      by rw [groupForm_length _ _ hn1]; omega⟩
  · exact ⟨_, rfl, by simp, by simp⟩

theorem decodeInt64List_consumes (input rest : List UInt8) (x : Int64)
    (h : decodeInt64List input = .ok (x, rest)) :
    ∃ pre, input = pre ++ rest ∧ 1 ≤ pre.length ∧ pre.length ≤ 9 := by
  rcases (decodeInt64List_eq_ok_iff _ _ _).1 h with ⟨n, hn1, hn8, _, rfl⟩ | rfl
  · exact ⟨_, rfl, by rw [groupForm_length _ _ hn1]; omega,
      by rw [groupForm_length _ _ hn1]; omega⟩
  · exact ⟨_, rfl, by simp, by simp⟩

/-! ## Behaviour of `vlq.py` worth knowing (witnesses) -/

/-- The signed encoder spends a second byte on `-64`, ... -/
theorem encodeInt32List_neg64 : encodeInt32List (-64) = [0xFF, 0x40] := by decide

/-- ... although the one-byte form decodes to the same value. -/
theorem decodeInt32List_neg64_short : decodeInt32List [0x40] = .ok (-64, []) := by rfl

/-- `-2^55` takes the nine-byte form although an eight-byte group form holds it. -/
theorem encodeInt64List_neg2pow55_length :
    (encodeInt64List (-36028797018963968)).length = 9 := by decide

theorem decodeInt64List_neg2pow55_short (rest : List UInt8) :
    decodeInt64List (groupForm 8 (-36028797018963968) ++ rest) =
      .ok (-36028797018963968, rest) := by
  have h := decodeInt64List_groupForm (-36028797018963968) 8 rest (by omega) (by omega)
    (by simp only [SFits, Nat.reduceSub, shiftDown]; decide)
  exact h

/-- Over-long forms are accepted (also pinned by s7commplus's own tests). -/
theorem decodeUInt32List_overlong_zero : decodeUInt32List [0x80, 0x00] = .ok (0, []) := by
  rfl

/-! ## Cursor readers -/

theorem window_surrounded (pre suffix : ByteArray) (bytes : List UInt8) (hlen : bytes.length ≤ 9) :
    window { data := pre ++ (⟨bytes.toArray⟩ ++ suffix), offset := pre.size } =
      bytes ++ suffix.data.toList.take (9 - bytes.length) := by
  simp only [window, ByteArray.data_extract, ByteArray.data_append, Array.toList_extract,
    Array.toList_append, List.extract_eq_take_drop]
  have hpre : pre.size = pre.data.toList.length := by rw [Array.length_toList, ByteArray.size_data]
  rw [hpre, List.drop_left, Nat.add_sub_cancel_left, List.take_append,
    List.take_of_length_le (by simpa using hlen)]

/-- A reader decodes an encoding embedded at any offset, consuming exactly its bytes. -/
theorem readWith_surrounded {α : Type} (decode : List UInt8 → Except VlqError (α × List UInt8))
    (label : String) (bytes : List UInt8) (x : α)
    (hdecode : ∀ rest, decode (bytes ++ rest) = .ok (x, rest)) (hlen : bytes.length ≤ 9)
    (pre suffix : ByteArray) :
    readWith decode label { data := pre ++ (⟨bytes.toArray⟩ ++ suffix), offset := pre.size } =
      .ok (x, { data := pre ++ (⟨bytes.toArray⟩ ++ suffix),
                offset := pre.size + bytes.length }) := by
  simp only [readWith, window_surrounded pre suffix bytes hlen, hdecode, List.length_append,
    Nat.add_sub_cancel]

/-- A successful read stays on the same data and advances one to nine bytes, never
    past the end. -/
theorem readWith_bounded {α : Type} (decode : List UInt8 → Except VlqError (α × List UInt8))
    (label : String) (cursor next : Cursor) (x : α)
    (hdecode : ∀ input y rest, decode input = .ok (y, rest) →
      ∃ pre, input = pre ++ rest ∧ 1 ≤ pre.length)
    (h : readWith decode label cursor = .ok (x, next)) :
    next.data = cursor.data ∧ cursor.offset < next.offset ∧
      next.offset ≤ cursor.data.size ∧ next.offset ≤ cursor.offset + 9 := by
  unfold readWith at h
  dsimp only at h
  split at h
  · rename_i y rest hd
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨pre, hin, hpre⟩ := hdecode _ _ _ hd
    have hwl : (window cursor).length = min (cursor.offset + 9) cursor.data.size - cursor.offset := by
      simp [window]
      omega
    have hl := congrArg List.length hin
    simp only [List.length_append] at hl
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp only <;> omega
  · simp at h

theorem encodeUInt32_size (x : UInt32) : (encodeUInt32 x).size = (encodeUInt32List x).length := by
  show (encodeUInt32List x).toArray.size = _
  simp

theorem readUInt32_surrounded (pre suffix : ByteArray) (x : UInt32) :
    readUInt32 { data := pre ++ (encodeUInt32 x ++ suffix), offset := pre.size } =
      .ok (x, { data := pre ++ (encodeUInt32 x ++ suffix),
                offset := pre.size + (encodeUInt32 x).size }) := by
  rw [encodeUInt32_size]
  exact readWith_surrounded decodeUInt32List "uint32" (encodeUInt32List x) x
    (decodeUInt32List_encodeUInt32List x) (by have := encodeUInt32_length_bounds x; omega) pre suffix

theorem encodeInt32_size (x : Int32) : (encodeInt32 x).size = (encodeInt32List x).length := by
  show (encodeInt32List x).toArray.size = _
  simp

theorem readInt32_surrounded (pre suffix : ByteArray) (x : Int32) :
    readInt32 { data := pre ++ (encodeInt32 x ++ suffix), offset := pre.size } =
      .ok (x, { data := pre ++ (encodeInt32 x ++ suffix),
                offset := pre.size + (encodeInt32 x).size }) := by
  rw [encodeInt32_size]
  exact readWith_surrounded decodeInt32List "int32" (encodeInt32List x) x
    (decodeInt32List_encodeInt32List x) (by have := encodeInt32_length_bounds x; omega) pre suffix

theorem encodeUInt64_size (x : UInt64) : (encodeUInt64 x).size = (encodeUInt64List x).length := by
  show (encodeUInt64List x).toArray.size = _
  simp

theorem readUInt64_surrounded (pre suffix : ByteArray) (x : UInt64) :
    readUInt64 { data := pre ++ (encodeUInt64 x ++ suffix), offset := pre.size } =
      .ok (x, { data := pre ++ (encodeUInt64 x ++ suffix),
                offset := pre.size + (encodeUInt64 x).size }) := by
  rw [encodeUInt64_size]
  exact readWith_surrounded decodeUInt64List "uint64" (encodeUInt64List x) x
    (decodeUInt64List_encodeUInt64List x) (encodeUInt64_length_bounds x).2 pre suffix

theorem encodeInt64_size (x : Int64) : (encodeInt64 x).size = (encodeInt64List x).length := by
  show (encodeInt64List x).toArray.size = _
  simp

theorem readInt64_surrounded (pre suffix : ByteArray) (x : Int64) :
    readInt64 { data := pre ++ (encodeInt64 x ++ suffix), offset := pre.size } =
      .ok (x, { data := pre ++ (encodeInt64 x ++ suffix),
                offset := pre.size + (encodeInt64 x).size }) := by
  rw [encodeInt64_size]
  exact readWith_surrounded decodeInt64List "int64" (encodeInt64List x) x
    (decodeInt64List_encodeInt64List x) (encodeInt64_length_bounds x).2 pre suffix

theorem readUInt32_bounded (cursor next : Cursor) (x : UInt32)
    (h : readUInt32 cursor = .ok (x, next)) :
    next.data = cursor.data ∧ cursor.offset < next.offset ∧
      next.offset ≤ cursor.data.size ∧ next.offset ≤ cursor.offset + 9 :=
  readWith_bounded _ _ _ _ _ (fun input y rest hd => by
    obtain ⟨pre, h1, h2, _⟩ := decodeUInt32List_consumes input rest y hd
    exact ⟨pre, h1, h2⟩) h

theorem readInt32_bounded (cursor next : Cursor) (x : Int32)
    (h : readInt32 cursor = .ok (x, next)) :
    next.data = cursor.data ∧ cursor.offset < next.offset ∧
      next.offset ≤ cursor.data.size ∧ next.offset ≤ cursor.offset + 9 :=
  readWith_bounded _ _ _ _ _ (fun input y rest hd => by
    obtain ⟨pre, h1, h2, _⟩ := decodeInt32List_consumes input rest y hd
    exact ⟨pre, h1, h2⟩) h

theorem readUInt64_bounded (cursor next : Cursor) (x : UInt64)
    (h : readUInt64 cursor = .ok (x, next)) :
    next.data = cursor.data ∧ cursor.offset < next.offset ∧
      next.offset ≤ cursor.data.size ∧ next.offset ≤ cursor.offset + 9 :=
  readWith_bounded _ _ _ _ _ (fun input y rest hd => by
    obtain ⟨pre, h1, h2, _⟩ := decodeUInt64List_consumes input rest y hd
    exact ⟨pre, h1, h2⟩) h

theorem readInt64_bounded (cursor next : Cursor) (x : Int64)
    (h : readInt64 cursor = .ok (x, next)) :
    next.data = cursor.data ∧ cursor.offset < next.offset ∧
      next.offset ≤ cursor.data.size ∧ next.offset ≤ cursor.offset + 9 :=
  readWith_bounded _ _ _ _ _ (fun input y rest hd => by
    obtain ⟨pre, h1, h2, _⟩ := decodeInt64List_consumes input rest y hd
    exact ⟨pre, h1, h2⟩) h

end LeanS7.Plus.Vlq
