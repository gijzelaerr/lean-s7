import LeanS7.TagAddress
import LeanS7.DateTime

/-!
# Tag values

The bytes a parsed `Tag` covers and the values in them, as python-snap7's `read_tag` and
`write_tag` (`decode_tag`, `encode_tag`) read and write them since
gijzelaerr/python-snap7#1043:

* a `BOOL` tag of `count` elements is `count` bits from the tag's bit on, packed as a data
  block packs Array of Bool, over `(bit + count + 7) / 8` bytes; writing it keeps every other
  bit of those bytes (`encodeTag_keeps_other_bits`);
* any other fixed-size type is `count` elements of its width, one after the other.

Every codec round-trips (`decodeTag_encodeTag`) and covers exactly `Tag.size` bytes
(`decodeTag_size`, `encodeTag_size`); every codec except S5TIME is canonical
(`encodeTag_decodeTag`). Values are plain numbers: REAL and LREAL are their IEEE 754 bits,
the date and time types the numbers of `LeanS7.DateTime`. Where python-snap7 rounds or wraps a
value it cannot hold, `encodeTag` refuses it. String types are not covered yet.
-/

namespace LeanS7.TagValue

open LeanS7.DateTime
open LeanS7.TagAddress (Tag boolType fixedSizes)

/-- One element of a tag. -/
inductive Scalar where
  | bool (b : Bool)
  | nat (n : Nat)
  | int (i : Int)
  | dt (v : Dt)
  | dtl (v : Dtl)
  deriving DecidableEq, Repr

/-- A value as text: BOOL `0`/`1`, numbers as numbers, DT and DTL as their fields joined by
    `:` (DT: year, month, day, hour, minute, second, millisecond, weekday; DTL: year, month,
    day, weekday, hour, minute, second, nanosecond). -/
def Scalar.text : Scalar → String
  | .bool b => if b then "1" else "0"
  | .nat n => toString n
  | .int i => toString i
  | .dt v => ":".intercalate ([v.year, v.month, v.day, v.hour, v.minute, v.second, v.millisecond, v.weekday].map toString)
  | .dtl v => ":".intercalate ([v.year, v.month, v.day, v.weekday, v.hour, v.minute, v.second, v.nanosecond].map toString)

/-! ## Element codecs -/

/-- A fixed-width codec with its round-trip facts. `encode` refuses a value the type cannot
    hold exactly. A strict codec is also canonical. -/
structure Codec where
  width : Nat
  decode : List UInt8 → Option Scalar
  encode : Scalar → Option (List UInt8)
  strict : Bool
  encode_length : ∀ v b, encode v = some b → b.length = width
  decode_length : ∀ b v, decode b = some v → b.length = width
  decode_encode : ∀ v b, encode v = some b → decode b = some v
  reencode : ∀ b v, decode b = some v → ∃ b', encode v = some b'
  canonical : strict = true → ∀ b v, decode b = some v → encode v = some b

theorem beN_length' (k n : Nat) : (beN k n).length = k := beN_length k n

/-- An unsigned big-endian number of `k` bytes that `ok` accepts. -/
def natCodec (k : Nat) (ok : Nat → Bool) : Codec where
  width := k
  decode b := (decodeUnsigned k ok b).map .nat
  encode
    | .nat n => if n < 256 ^ k ∧ ok n = true then some (beN k n) else none
    | _ => none
  strict := true
  encode_length := by
    intro v b h
    cases v <;> simp only [reduceCtorEq] at h
    split at h
    · cases h; exact beN_length _ _
    · cases h
  decode_length := by
    intro b v h
    cases hd : decodeUnsigned k ok b with
    | none => simp [hd] at h
    | some n =>
      unfold decodeUnsigned at hd
      split at hd
      · rename_i hc; exact hc.1
      · cases hd
  decode_encode := by
    intro v b h
    cases v <;> simp only [reduceCtorEq] at h
    split at h
    · rename_i hc
      cases h
      simp [decodeUnsigned_beN k ok _ hc.1 hc.2]
    · cases h
  reencode := by
    intro b v h
    cases hd : decodeUnsigned k ok b with
    | none => simp [hd] at h
    | some n =>
      simp only [hd, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨-, hok, hlt⟩ := decodeUnsigned_canonical k ok b n hd
      exact ⟨beN k n, by simp [hlt, hok]⟩
  canonical := by
    intro _ b v h
    cases hd : decodeUnsigned k ok b with
    | none => simp [hd] at h
    | some n =>
      simp only [hd, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨he, hok, hlt⟩ := decodeUnsigned_canonical k ok b n hd
      simp [hlt, hok, he]

/-- A two's complement number of `k` bytes. -/
def intCodec (k : Nat) : Codec where
  width := k
  decode b := (decodeSigned k b).map .int
  encode
    | .int v =>
      if -((256 ^ k : Nat) : Int) ≤ 2 * v ∧ 2 * v < ((256 ^ k : Nat) : Int) then some (encodeSigned k v)
      else none
    | _ => none
  strict := true
  encode_length := by
    intro v b h
    cases v <;> simp only [reduceCtorEq] at h
    split at h
    · cases h; exact beN_length _ _
    · cases h
  decode_length := by
    intro b v h
    cases hd : decodeSigned k b with
    | none => simp [hd] at h
    | some n =>
      unfold decodeSigned at hd
      split at hd
      · assumption
      · cases hd
  decode_encode := by
    intro v b h
    cases v <;> simp only [reduceCtorEq] at h
    split at h
    · rename_i hc
      cases h
      simp [decodeSigned_encodeSigned k _ hc.1 hc.2]
    · cases h
  reencode := by
    intro b v h
    cases hd : decodeSigned k b with
    | none => simp [hd] at h
    | some n =>
      simp only [hd, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨-, hlo, hhi⟩ := decodeSigned_canonical k b n hd
      exact ⟨encodeSigned k n, by simp only [hlo, hhi, and_self, ↓reduceIte]⟩
  canonical := by
    intro _ b v h
    cases hd : decodeSigned k b with
    | none => simp [hd] at h
    | some n =>
      simp only [hd, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨he, hlo, hhi⟩ := decodeSigned_canonical k b n hd
      simp only [hlo, hhi, and_self, ↓reduceIte, he]

theorem encodeDt_length (v : Dt) : (encodeDt v).length = 8 := rfl

theorem decodeDt_length (b : List UInt8) (v : Dt) (h : decodeDt b = some v) : b.length = 8 := by
  rw [← (decodeDt_canonical b v h).1]; rfl

/-- DATE_AND_TIME. -/
def dtCodec : Codec where
  width := 8
  decode b := (decodeDt b).map .dt
  encode
    | .dt v => if v.valid then some (encodeDt v) else none
    | _ => none
  strict := true
  encode_length := by
    intro v b h
    cases v <;> simp only [reduceCtorEq] at h
    split at h
    · cases h; rfl
    · cases h
  decode_length := by
    intro b v h
    cases hd : decodeDt b with
    | none => simp [hd] at h
    | some n => exact decodeDt_length b n hd
  decode_encode := by
    intro v b h
    cases v <;> simp only [reduceCtorEq] at h
    split at h
    · rename_i hc
      cases h
      simp [decodeDt_encodeDt _ hc]
    · cases h
  reencode := by
    intro b v h
    cases hd : decodeDt b with
    | none => simp [hd] at h
    | some n =>
      simp only [hd, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨encodeDt n, by simp [(decodeDt_canonical b n hd).2]⟩
  canonical := by
    intro _ b v h
    cases hd : decodeDt b with
    | none => simp [hd] at h
    | some n =>
      simp only [hd, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨he, hv⟩ := decodeDt_canonical b n hd
      simp [hv, he]

theorem encodeDtl_length (v : Dtl) : (encodeDtl v).length = 12 := by
  simp [encodeDtl, beN_length]

theorem decodeDtl_length (b : List UInt8) (v : Dtl) (h : decodeDtl b = some v) : b.length = 12 := by
  rw [← (decodeDtl_canonical b v h).1]; exact encodeDtl_length v

/-- DTL. -/
def dtlCodec : Codec where
  width := 12
  decode b := (decodeDtl b).map .dtl
  encode
    | .dtl v => if v.valid then some (encodeDtl v) else none
    | _ => none
  strict := true
  encode_length := by
    intro v b h
    cases v <;> simp only [reduceCtorEq] at h
    split at h
    · cases h; exact encodeDtl_length _
    · cases h
  decode_length := by
    intro b v h
    cases hd : decodeDtl b with
    | none => simp [hd] at h
    | some n => exact decodeDtl_length b n hd
  decode_encode := by
    intro v b h
    cases v <;> simp only [reduceCtorEq] at h
    split at h
    · rename_i hc
      cases h
      simp [decodeDtl_encodeDtl _ hc]
    · cases h
  reencode := by
    intro b v h
    cases hd : decodeDtl b with
    | none => simp [hd] at h
    | some n =>
      simp only [hd, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨encodeDtl n, by simp [(decodeDtl_canonical b n hd).2]⟩
  canonical := by
    intro _ b v h
    cases hd : decodeDtl b with
    | none => simp [hd] at h
    | some n =>
      simp only [hd, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨he, hv⟩ := decodeDtl_canonical b n hd
      simp [hv, he]

theorem decodeS5Time_length (b : List UInt8) (ms : Nat) (h : decodeS5Time b = some ms) : b.length = 2 := by
  match b, h with
  | [_, _], _ => rfl

/-- S5TIME in milliseconds. A value `set_s5time` would round down is refused; one value has
    several encodings, so this codec is not canonical. -/
def s5Codec : Codec where
  width := 2
  decode b := (decodeS5Time b).map .nat
  encode
    | .nat ms => if decodeS5Time (encodeS5Time ms) = some ms then some (encodeS5Time ms) else none
    | _ => none
  strict := false
  encode_length := by
    intro v b h
    cases v <;> simp only [reduceCtorEq] at h
    split at h
    · cases h; rfl
    · cases h
  decode_length := by
    intro b v h
    cases hd : decodeS5Time b with
    | none => simp [hd] at h
    | some n => exact decodeS5Time_length b n hd
  decode_encode := by
    intro v b h
    cases v <;> simp only [reduceCtorEq] at h
    split at h
    · rename_i hc
      cases h
      simp [hc]
    · cases h
  reencode := by
    intro b v h
    cases hd : decodeS5Time b with
    | none => simp [hd] at h
    | some n =>
      simp only [hd, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨encodeS5Time n, by simp [decodeS5Time_reencode b n hd]⟩
  canonical := by intro h; cases h

/-- The codec of each fixed-size type but BOOL: `_decode_scalar` and `_encode_scalar`. REAL
    and LREAL are their bits. -/
def codecs : List (List Char × Codec) :=
  [("BYTE".toList, natCodec 1 fun _ => true), ("SINT".toList, intCodec 1),
   ("USINT".toList, natCodec 1 fun _ => true), ("CHAR".toList, natCodec 1 fun _ => true),
   ("INT".toList, intCodec 2), ("UINT".toList, natCodec 2 fun _ => true),
   ("WORD".toList, natCodec 2 fun _ => true),
   ("WCHAR".toList, natCodec 2 fun c => c < 0xD800 || 0xDFFF < c),
   ("DATE".toList, natCodec 2 (· ≤ dateMaxDays)), ("S5TIME".toList, s5Codec),
   ("DINT".toList, intCodec 4), ("UDINT".toList, natCodec 4 fun _ => true),
   ("DWORD".toList, natCodec 4 fun _ => true), ("REAL".toList, natCodec 4 fun _ => true),
   ("TIME".toList, intCodec 4), ("TOD".toList, natCodec 4 (· ≤ todMaxMs)),
   ("LINT".toList, intCodec 8), ("ULINT".toList, natCodec 8 fun _ => true),
   ("LWORD".toList, natCodec 8 fun _ => true), ("LREAL".toList, natCodec 8 fun _ => true),
   ("LTIME".toList, intCodec 8), ("LTOD".toList, natCodec 8 (· ≤ ltodMaxNs)),
   ("LDT".toList, natCodec 8 (· ≤ ldtMaxNs)), ("DT".toList, dtCodec), ("DTL".toList, dtlCodec)]

/-- The codecs' widths are python-snap7's `_TYPE_SIZE` for every type but BOOL. -/
theorem codecs_widths :
    codecs.map (fun p => (p.1, p.2.width)) = fixedSizes.filter (fun p => p.1 != boolType) := by
  rfl

theorem lookup_map_width (d : List Char) (c : Codec) :
    ∀ (l : List (List Char × Codec)), l.lookup d = some c →
      (l.map (fun p => (p.1, p.2.width))).lookup d = some c.width
  | [], h => by simp [List.lookup] at h
  | (k, c') :: rest, h => by
    simp only [List.lookup, List.map] at h ⊢
    split at h
    · rename_i hk; cases h; simp at hk; subst hk; simp
    · rename_i hk
      have hk' : (d == k) = false := by simpa using hk
      have := lookup_map_width d c rest h
      simpa [hk'] using this

theorem lookup_mem (d : List Char) (c : Codec) :
    ∀ (l : List (List Char × Codec)), l.lookup d = some c → d ∈ l.map (·.1)
  | [], h => by simp [List.lookup] at h
  | (k, c') :: rest, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hk; simp at hk; simp [hk]
    · exact List.mem_cons_of_mem _ (lookup_mem d c rest h)

theorem lookup_mem' (d : List Char) (c : Codec) :
    ∀ (l : List (List Char × Codec)), l.lookup d = some c → (d, c) ∈ l
  | [], h => by simp [List.lookup] at h
  | (k, c') :: rest, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hk; simp at hk; cases h; simp [hk]
    · exact List.mem_cons_of_mem _ (lookup_mem' d c rest h)

/-! ## Arrays of one codec -/

def decodeElems (c : Codec) : Nat → List UInt8 → Option (List Scalar)
  | 0, [] => some []
  | 0, _ :: _ => none
  | n + 1, bytes => do
    let v ← c.decode (bytes.take c.width)
    let rest ← decodeElems c n (bytes.drop c.width)
    pure (v :: rest)

def encodeElems (c : Codec) : List Scalar → Option (List UInt8)
  | [] => some []
  | v :: vs => do
    let b ← c.encode v
    let rest ← encodeElems c vs
    pure (b ++ rest)

theorem encodeElems_length (c : Codec) :
    ∀ (vs : List Scalar) (b : List UInt8), encodeElems c vs = some b → b.length = c.width * vs.length
  | [], b, h => by simp [encodeElems] at h; subst h; rfl
  | v :: vs, b, h => by
    simp only [encodeElems, bind, Option.bind] at h
    cases hv : c.encode v with
    | none => simp [hv] at h
    | some bv =>
      cases hr : encodeElems c vs with
      | none => simp [hv, hr] at h
      | some br =>
        simp only [hv, hr, pure, Option.some.injEq] at h
        subst h
        simp only [List.length_append, c.encode_length v bv hv, encodeElems_length c vs br hr,
          List.length_cons, Nat.mul_succ]
        omega

theorem decodeElems_length (c : Codec) :
    ∀ (n : Nat) (b : List UInt8) (vs : List Scalar), decodeElems c n b = some vs →
      vs.length = n ∧ b.length = c.width * n
  | 0, [], vs, h => by simp [decodeElems] at h; subst h; simp
  | 0, _ :: _, vs, h => by simp [decodeElems] at h
  | n + 1, b, vs, h => by
    simp only [decodeElems, bind, Option.bind] at h
    cases hv : c.decode (b.take c.width) with
    | none => simp [hv] at h
    | some v =>
      cases hr : decodeElems c n (b.drop c.width) with
      | none => simp [hv, hr] at h
      | some r =>
        simp only [hv, hr, pure, Option.some.injEq] at h
        subst h
        have hl := c.decode_length _ _ hv
        obtain ⟨h1, h2⟩ := decodeElems_length c n _ r hr
        simp only [List.length_take, List.length_drop] at hl h2
        refine ⟨by simp [h1], ?_⟩
        rw [Nat.mul_succ]
        omega

theorem decodeElems_encodeElems (c : Codec) :
    ∀ (vs : List Scalar) (b : List UInt8), encodeElems c vs = some b → decodeElems c vs.length b = some vs
  | [], b, h => by simp [encodeElems] at h; subst h; rfl
  | v :: vs, b, h => by
    simp only [encodeElems, bind, Option.bind] at h
    cases hv : c.encode v with
    | none => simp [hv] at h
    | some bv =>
      cases hr : encodeElems c vs with
      | none => simp [hv, hr] at h
      | some br =>
        simp only [hv, hr, pure, Option.some.injEq] at h
        subst h
        have hl := c.encode_length v bv hv
        simp only [List.length_cons, decodeElems, bind, Option.bind]
        rw [List.take_left' hl, List.drop_left' hl, c.decode_encode v bv hv,
          decodeElems_encodeElems c vs br hr]
        rfl

theorem encodeElems_decodeElems (c : Codec) (hs : c.strict = true) :
    ∀ (n : Nat) (b : List UInt8) (vs : List Scalar), decodeElems c n b = some vs → encodeElems c vs = some b
  | 0, [], vs, h => by simp [decodeElems] at h; subst h; rfl
  | 0, _ :: _, vs, h => by simp [decodeElems] at h
  | n + 1, b, vs, h => by
    simp only [decodeElems, bind, Option.bind] at h
    cases hv : c.decode (b.take c.width) with
    | none => simp [hv] at h
    | some v =>
      cases hr : decodeElems c n (b.drop c.width) with
      | none => simp [hv, hr] at h
      | some r =>
        simp only [hv, hr, pure, Option.some.injEq] at h
        subst h
        simp only [encodeElems, bind, Option.bind]
        rw [c.canonical hs _ _ hv, encodeElems_decodeElems c hs n _ r hr]
        simp

theorem decodeElems_reencode (c : Codec) :
    ∀ (n : Nat) (b : List UInt8) (vs : List Scalar), decodeElems c n b = some vs →
      ∃ b', encodeElems c vs = some b'
  | 0, [], vs, h => by simp [decodeElems] at h; subst h; exact ⟨[], rfl⟩
  | 0, _ :: _, vs, h => by simp [decodeElems] at h
  | n + 1, b, vs, h => by
    simp only [decodeElems, bind, Option.bind] at h
    cases hv : c.decode (b.take c.width) with
    | none => simp [hv] at h
    | some v =>
      cases hr : decodeElems c n (b.drop c.width) with
      | none => simp [hv, hr] at h
      | some r =>
        simp only [hv, hr, pure, Option.some.injEq] at h
        subst h
        obtain ⟨bv, hbv⟩ := c.reencode _ _ hv
        obtain ⟨br, hbr⟩ := decodeElems_reencode c n _ r hr
        exact ⟨bv ++ br, by simp [encodeElems, hbv, hbr]⟩

/-! ## Bits -/

/-- A byte's bits, least significant first: bit `i` of the byte is element `i`. -/
def byteBits (b : UInt8) : List Bool :=
  [b.toNat.testBit 0, b.toNat.testBit 1, b.toNat.testBit 2, b.toNat.testBit 3, b.toNat.testBit 4,
    b.toNat.testBit 5, b.toNat.testBit 6, b.toNat.testBit 7]

def bitsByte : List Bool → UInt8
  | [a, b, c, d, e, f, g, h] =>
    UInt8.ofNat ((((((((h.toNat * 2 + g.toNat) * 2 + f.toNat) * 2 + e.toNat) * 2 + d.toNat) * 2 + c.toNat) * 2
      + b.toNat) * 2) + a.toNat)
  | _ => 0

set_option maxRecDepth 8000 in
theorem bitsByte_byteBits : ∀ b : UInt8, bitsByte (byteBits b) = b := by decide

theorem byteBits_length (b : UInt8) : (byteBits b).length = 8 := by simp [byteBits]

theorem byteBits_bitsByte (a b c d e f g h : Bool) :
    byteBits (bitsByte [a, b, c, d, e, f, g, h]) = [a, b, c, d, e, f, g, h] := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;> decide

/-- The bits of a byte string, byte by byte, each least significant first: bit `p` is bit
    `p % 8` of byte `p / 8`, as `get_bool(data, p // 8, p % 8)` reads it. -/
def toBits (bytes : List UInt8) : List Bool := bytes.flatMap byteBits

def ofBits : List Bool → List UInt8
  | a :: b :: c :: d :: e :: f :: g :: h :: rest => bitsByte [a, b, c, d, e, f, g, h] :: ofBits rest
  | _ => []

theorem toBits_length (bytes : List UInt8) : (toBits bytes).length = 8 * bytes.length := by
  induction bytes with
  | nil => rfl
  | cons b bs ih =>
    simp only [toBits, List.flatMap_cons, List.length_append, byteBits_length] at ih ⊢
    rw [ih, List.length_cons]; omega

theorem ofBits_toBits : ∀ bytes : List UInt8, ofBits (toBits bytes) = bytes
  | [] => rfl
  | b :: bs => by
    have ih := ofBits_toBits bs
    simp only [toBits, List.flatMap_cons] at ih ⊢
    have hb := bitsByte_byteBits b
    simp only [byteBits] at hb ⊢
    simp only [List.cons_append, List.nil_append, ofBits, hb, ih]

theorem toBits_ofBits : ∀ (bits : List Bool), bits.length % 8 = 0 → toBits (ofBits bits) = bits
  | a :: b :: c :: d :: e :: f :: g :: h :: rest, hl => by
    simp only [ofBits, toBits, List.flatMap_cons] at hl ⊢
    rw [byteBits_bitsByte]
    have := toBits_ofBits rest (by simp at hl; omega)
    simp only [toBits] at this
    rw [this]; rfl
  | [], _ => rfl
  | [_], hl | [_, _], hl | [_, _, _], hl | [_, _, _, _], hl | [_, _, _, _, _], hl
  | [_, _, _, _, _, _], hl | [_, _, _, _, _, _, _], hl => by simp at hl

theorem ofBits_length : ∀ (bits : List Bool), (ofBits bits).length = bits.length / 8
  | a :: b :: c :: d :: e :: f :: g :: h :: rest => by
    simp only [ofBits, List.length_cons, ofBits_length rest]; omega
  | [] => rfl
  | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] => by
    simp [ofBits]

/-- The bytes `count` bits from bit `bit` on touch. -/
def bitBytes (bit count : Nat) : Nat := (bit + count + 7) / 8

/-- `count` bits from bit `bit` on. -/
def decodeBits (bit count : Nat) (bytes : List UInt8) : Option (List Bool) :=
  if bytes.length = bitBytes bit count then some (((toBits bytes).drop bit).take count) else none

/-- Bits `bit` to `bit + count - 1` of `current` replaced by `values`, every other bit kept. -/
def encodeBits (bit count : Nat) (current : List UInt8) (values : List Bool) : Option (List UInt8) :=
  if current.length = bitBytes bit count ∧ values.length = count then
    let bits := toBits current
    some (ofBits (bits.take bit ++ values ++ bits.drop (bit + count)))
  else none

theorem spliced_length (bit count : Nat) (current : List UInt8) (values : List Bool)
    (hc : current.length = bitBytes bit count) (hv : values.length = count) :
    ((toBits current).take bit ++ values ++ (toBits current).drop (bit + count)).length =
      8 * current.length := by
  simp only [List.length_append, List.length_take, List.length_drop, toBits_length, hv]
  unfold bitBytes at hc
  omega

theorem encodeBits_length (bit count : Nat) (current : List UInt8) (values : List Bool) (b : List UInt8)
    (h : encodeBits bit count current values = some b) : b.length = bitBytes bit count := by
  unfold encodeBits at h
  split at h
  · rename_i hc
    cases h
    rw [ofBits_length, spliced_length bit count current values hc.1 hc.2]
    omega
  · cases h

theorem decodeBits_encodeBits (bit count : Nat) (current : List UInt8) (values : List Bool) (b : List UInt8)
    (h : encodeBits bit count current values = some b) : decodeBits bit count b = some values := by
  have hl := encodeBits_length bit count current values b h
  unfold encodeBits at h
  split at h
  · rename_i hc
    cases h
    unfold decodeBits
    simp only [hl, ↓reduceIte]
    rw [toBits_ofBits _ (by rw [spliced_length bit count current values hc.1 hc.2]; omega)]
    have ht : ((toBits current).take bit).length = bit := by
      simp only [List.length_take, toBits_length]; unfold bitBytes at hc; omega
    rw [List.append_assoc, List.drop_left' ht, List.take_left' hc.2]
  · cases h

theorem encodeBits_decodeBits (bit count : Nat) (bytes : List UInt8) (values : List Bool)
    (h : decodeBits bit count bytes = some values) : encodeBits bit count bytes values = some bytes := by
  unfold decodeBits at h
  split at h
  · rename_i hl
    cases h
    have hlen : (((toBits bytes).drop bit).take count).length = count := by
      simp only [List.length_take, List.length_drop, toBits_length]; unfold bitBytes at hl; omega
    unfold encodeBits
    simp only [hl, hlen, and_self, ↓reduceIte]
    simp only [Option.some.injEq]
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop, ofBits_toBits]
  · cases h

/-- Writing bits keeps every bit outside them. -/
theorem encodeBits_keeps (bit count : Nat) (current : List UInt8) (values : List Bool) (b : List UInt8)
    (h : encodeBits bit count current values = some b) (p : Nat) (hp : p < bit ∨ bit + count ≤ p) :
    (toBits b)[p]? = (toBits current)[p]? := by
  have hl := encodeBits_length bit count current values b h
  unfold encodeBits at h
  split at h
  · rename_i hc
    cases h
    rw [toBits_ofBits _ (by rw [spliced_length bit count current values hc.1 hc.2]; omega)]
    have ht : ((toBits current).take bit).length = bit := by
      simp only [List.length_take, toBits_length]; unfold bitBytes at hc; omega
    rcases hp with hp | hp
    · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt hp]
    · rw [List.getElem?_append_right (by simp [ht, hc.2]; omega)]
      simp only [List.length_append, ht, hc.2, List.getElem?_drop]
      congr 1
      omega
  · cases h

/-! ## Tags -/

/-- How a type's elements lie in memory. -/
inductive Layout where
  | bits
  | elems (c : Codec)

def layout (datatype : List Char) : Option Layout :=
  if datatype = boolType then some .bits else (codecs.lookup datatype).map .elems

/-- `Tag.size` with BOOL arrays packed bit by bit, as python-snap7 counts it since #1043. -/
def size (t : Tag) : Option Nat := t.size

def toBools : List Scalar → Option (List Bool)
  | [] => some []
  | .bool b :: rest => (toBools rest).map (b :: ·)
  | _ :: _ => none

theorem toBools_map (bs : List Bool) : toBools (bs.map .bool) = some bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [toBools, ih]

theorem toBools_some : ∀ (vs : List Scalar) (bs : List Bool), toBools vs = some bs → vs = bs.map .bool
  | [], bs, h => by simp [toBools] at h; subst h; rfl
  | .bool b :: rest, bs, h => by
    simp only [toBools] at h
    cases hr : toBools rest with
    | none => simp [hr] at h
    | some r =>
      simp only [hr, Option.map_some, Option.some.injEq] at h
      subst h
      simp [toBools_some rest r hr]
  | .nat _ :: _, _, h | .int _ :: _, _, h | .dt _ :: _, _, h | .dtl _ :: _, _, h => by simp [toBools] at h

/-- `decode_tag`: the values in a tag's bytes. -/
def decodeTag (t : Tag) (bytes : List UInt8) : Option (List Scalar) :=
  match layout t.datatype with
  | some .bits => (decodeBits t.bit t.count bytes).map (·.map .bool)
  | some (.elems c) => decodeElems c t.count bytes
  | none => none

/-- `encode_tag`: the bytes to write. `current` is what the tag's bytes hold now; only a BOOL
    tag keeps anything of it. -/
def encodeTag (t : Tag) (current : List UInt8) (values : List Scalar) : Option (List UInt8) :=
  match layout t.datatype with
  | some .bits => do encodeBits t.bit t.count current (← toBools values)
  | some (.elems c) => if values.length = t.count then encodeElems c values else none
  | none => none

theorem layout_elems_size (t : Tag) (c : Codec) (h : layout t.datatype = some (.elems c)) :
    t.size = some (c.width * t.count) := by
  unfold layout at h
  split at h
  · cases h
  · rename_i hb
    cases hl : codecs.lookup t.datatype with
    | none => simp [hl] at h
    | some c' =>
      simp only [hl, Option.map_some, Option.some.injEq, Layout.elems.injEq] at h
      subst h
      have hw := lookup_map_width t.datatype c' codecs hl
      rw [codecs_widths] at hw
      have hf : fixedSizes.lookup t.datatype = some c'.width := by
        rw [← hw]
        clear hw hl
        induction fixedSizes with
        | nil => rfl
        | cons p rest ih =>
          simp only [List.filter_cons]
          split
          · simp only [List.lookup]; split <;> simp_all
          · rename_i hp
            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hp
            simp only [List.lookup]
            have : (t.datatype == p.1) = false := by
              simp only [beq_eq_false_iff_ne]; rw [hp]; exact hb
            simp [this, ih]
      have ht : TagAddress.textType t.datatype = none := by
        have hm := lookup_mem t.datatype c' codecs hl
        simp only [codecs, List.map, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
          h | h | h | h | h <;> rw [h] <;> decide
      simp [Tag.size, ht, hf, hb]

theorem layout_bits (t : Tag) (h : layout t.datatype = some .bits) : t.datatype = boolType := by
  unfold layout at h
  split at h
  · assumption
  · cases hl : codecs.lookup t.datatype <;> simp [hl] at h

theorem layout_bits_size (t : Tag) (h : layout t.datatype = some .bits) :
    t.size = some (bitBytes t.bit t.count) := by
  have hb := layout_bits t h
  have ht : TagAddress.textType boolType = none := by decide
  simp [Tag.size, ht, hb, bitBytes]

/-- What `decodeTag` accepts is exactly `Tag.size` bytes long, and one value per element. -/
theorem decodeTag_size (t : Tag) (bytes : List UInt8) (vs : List Scalar) (h : decodeTag t bytes = some vs) :
    t.size = some bytes.length ∧ vs.length = t.count := by
  unfold decodeTag at h
  split at h
  · rename_i hl
    cases hd : decodeBits t.bit t.count bytes with
    | none => simp [hd] at h
    | some bs =>
      simp only [hd, Option.map_some, Option.some.injEq] at h
      subst h
      unfold decodeBits at hd
      split at hd
      · rename_i hlen
        cases hd
        rw [layout_bits_size t hl, hlen]
        simp only [List.length_map, List.length_take, List.length_drop, toBits_length, true_and]
        unfold bitBytes at hlen; omega
      · cases hd
  · rename_i c hl
    obtain ⟨h1, h2⟩ := decodeElems_length c t.count bytes vs h
    exact ⟨by rw [layout_elems_size t c hl, h2], h1⟩
  · cases h

/-- What `encodeTag` produces is exactly `Tag.size` bytes long. -/
theorem encodeTag_size (t : Tag) (current : List UInt8) (vs : List Scalar) (b : List UInt8)
    (h : encodeTag t current vs = some b) : t.size = some b.length := by
  unfold encodeTag at h
  split at h
  · rename_i hl
    cases hv : toBools vs with
    | none => simp [hv, bind, Option.bind] at h
    | some bs =>
      simp only [hv, bind, Option.bind] at h
      rw [layout_bits_size t hl, encodeBits_length _ _ _ _ _ h]
  · rename_i c hl
    split at h
    · rename_i hc
      rw [layout_elems_size t c hl, encodeElems_length c vs b h, hc]
    · cases h
  · cases h

/-- Every value written reads back. -/
theorem decodeTag_encodeTag (t : Tag) (current : List UInt8) (vs : List Scalar) (b : List UInt8)
    (h : encodeTag t current vs = some b) : decodeTag t b = some vs := by
  unfold encodeTag at h
  unfold decodeTag
  split at h
  · rename_i hl
    try rw [hl]
    cases hv : toBools vs with
    | none => simp [hv, bind, Option.bind] at h
    | some bs =>
      simp only [hv, bind, Option.bind] at h
      simp only [decodeBits_encodeBits _ _ _ _ _ h, Option.map_some, toBools_some vs bs hv]
  · rename_i c hl
    try rw [hl]
    split at h
    · rename_i hc
      rw [← hc]; exact decodeElems_encodeElems c vs b h
    · cases h
  · cases h

/-- Every tag value read is written back as the same bytes, except S5TIME, whose values have
    several encodings; those are written back in some encoding (`encodeTag_reencode`). -/
theorem encodeTag_decodeTag (t : Tag) (bytes : List UInt8) (vs : List Scalar)
    (hs : t.datatype ≠ "S5TIME".toList) (h : decodeTag t bytes = some vs) :
    encodeTag t bytes vs = some bytes := by
  have hcount := (decodeTag_size t bytes vs h).2
  unfold decodeTag at h
  unfold encodeTag
  split at h
  · rename_i hl
    try rw [hl]
    cases hd : decodeBits t.bit t.count bytes with
    | none => simp [hd] at h
    | some bs =>
      simp only [hd, Option.map_some, Option.some.injEq] at h
      subst h
      simp only [toBools_map, bind, Option.bind]
      exact encodeBits_decodeBits _ _ _ _ hd
  · rename_i c hl
    try rw [hl]
    simp only [hcount, ↓reduceIte]
    refine encodeElems_decodeElems c ?_ t.count bytes vs h
    unfold layout at hl
    split at hl
    · cases hl
    · cases hc : codecs.lookup t.datatype with
      | none => simp [hc] at hl
      | some c' =>
        simp only [hc, Option.map_some, Option.some.injEq, Layout.elems.injEq] at hl
        subst hl
        have hm := lookup_mem' t.datatype c' codecs hc
        simp only [codecs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h2 <;> first | rfl | exact absurd h1 hs
  · cases h

/-- An S5TIME tag read is written back in some encoding. -/
theorem encodeTag_reencode (t : Tag) (bytes : List UInt8) (vs : List Scalar)
    (h : decodeTag t bytes = some vs) : ∃ b, encodeTag t bytes vs = some b := by
  have hcount := (decodeTag_size t bytes vs h).2
  unfold decodeTag at h
  unfold encodeTag
  split at h
  · rename_i hl
    try rw [hl]
    cases hd : decodeBits t.bit t.count bytes with
    | none => simp [hd] at h
    | some bs =>
      simp only [hd, Option.map_some, Option.some.injEq] at h
      subst h
      simp only [toBools_map, bind, Option.bind]
      exact ⟨bytes, encodeBits_decodeBits _ _ _ _ hd⟩
  · rename_i c hl
    try rw [hl]
    simp only [hcount, ↓reduceIte]
    exact decodeElems_reencode c t.count bytes vs h
  · cases h

/-- Writing a BOOL tag changes only its own bits: every other bit of the bytes it covers is
    what `current` held. python-snap7 before #1043 broke this for BOOL arrays. -/
theorem encodeTag_keeps_other_bits (t : Tag) (current : List UInt8) (vs : List Scalar) (b : List UInt8)
    (hb : t.datatype = boolType) (h : encodeTag t current vs = some b) (p : Nat)
    (hp : p < t.bit ∨ t.bit + t.count ≤ p) : (toBits b)[p]? = (toBits current)[p]? := by
  have hl : layout t.datatype = some .bits := by simp [layout, hb]
  unfold encodeTag at h
  rw [hl] at h
  cases hv : toBools vs with
  | none => simp [hv, bind, Option.bind] at h
  | some bs =>
    simp only [hv, bind, Option.bind] at h
    exact encodeBits_keeps _ _ _ _ _ h p hp

end LeanS7.TagValue
