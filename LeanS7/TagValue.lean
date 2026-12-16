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
* any other fixed-size type is `count` elements of its width, one after the other;
* `STRING[n]`, `FSTRING[n]` and `WSTRING[n]` as `get_string`, `get_fstring` and `get_wstring`
  read them and `set_string`, `set_fstring` and `set_wstring` write them (latin-1, so a
  STRING's characters are its bytes; a WSTRING's are UTF-16 code units).

Every codec round-trips (`decodeTag_encodeTag`) and covers exactly `Tag.size` bytes
(`decodeTag_size`, `encodeTag_size`); every type but S5TIME, STRING and WSTRING is canonical
(`encodeTag_decodeTag`), and those three are written back in some encoding
(`encodeTag_reencode`). Values are plain numbers: REAL and LREAL are their IEEE 754 bits, the
date and time types the numbers of `LeanS7.DateTime`. Where python-snap7 rounds or wraps a
value it cannot hold, `encodeTag` refuses it.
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
  /-- The bytes of a STRING or FSTRING (latin-1: one byte per character). -/
  | chars (c : List UInt8)
  /-- The UTF-16 code units of a WSTRING. -/
  | wchars (u : List Nat)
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
  | .chars c => if c.isEmpty then "-" else String.join (c.map fun b => hex2 b.toNat)
  | .wchars u => if u.isEmpty then "-" else String.join (u.map fun w => hex2 (w / 256) ++ hex2 (w % 256))
where
  hexDigit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  hex2 (n : Nat) : String := String.ofList [hexDigit (n / 16 % 16), hexDigit (n % 16)]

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

/-! ## Strings -/

theorem iteTrue {α : Sort _} {c : Prop} [Decidable c] (h : c) {a b : α} : (if c then a else b) = a := by
  simp [h]

/-- STRING[n] as `get_string` reads it: a maximum byte, a length byte and `n` bytes, of which
    the first `length` are the text. Like python-snap7, the maximum may be anything from the
    length to 254 and the bytes after the text anything; unlike it, a declared length above
    254 (no S7 STRING) is refused. -/
def decodeStr (n : Nat) : List UInt8 → Option Scalar
  | m :: l :: rest =>
    if rest.length = n ∧ n ≤ 254 ∧ l.toNat ≤ m.toNat ∧ m.toNat ≤ 254 ∧ l.toNat ≤ n then
      some (.chars (rest.take l.toNat))
    else none
  | _ => none

/-- `set_string`: maximum `n`, the length, the text and spaces up to `n` bytes. -/
def encodeStr (n : Nat) : Scalar → Option (List UInt8)
  | .chars c =>
    if c.length ≤ n ∧ n ≤ 254 then
      some (UInt8.ofNat n :: UInt8.ofNat c.length :: (c ++ List.replicate (n - c.length) 0x20))
    else none
  | _ => none

theorem encodeStr_length (n : Nat) (v : Scalar) (b : List UInt8) (h : encodeStr n v = some b) :
    b.length = 2 + n := by
  cases v <;> simp only [encodeStr, reduceCtorEq] at h
  split at h
  · rename_i hc; cases h; simp; omega
  · cases h

theorem decodeStr_length (n : Nat) (b : List UInt8) (v : Scalar) (h : decodeStr n b = some v) :
    b.length = 2 + n := by
  match b, h with
  | m :: l :: rest, h =>
    simp only [decodeStr] at h
    split at h
    · rename_i hc; simp; omega
    · cases h

theorem decodeStr_encodeStr (n : Nat) (v : Scalar) (b : List UInt8) (h : encodeStr n v = some b) :
    decodeStr n b = some v := by
  cases v <;> simp only [encodeStr, reduceCtorEq] at h
  rename_i c
  split at h
  · rename_i hc
    cases h
    have h1 : (UInt8.ofNat n).toNat = n := by simp only [UInt8.toNat_ofNat']; omega
    have h2 : (UInt8.ofNat c.length).toNat = c.length := by simp only [UInt8.toNat_ofNat']; omega
    simp only [decodeStr, h1, h2, List.length_append, List.length_replicate]
    rw [iteTrue (by omega)]
    simp
  · cases h

theorem decodeStr_reencode (n : Nat) (b : List UInt8) (v : Scalar) (h : decodeStr n b = some v) :
    ∃ b', encodeStr n v = some b' := by
  match b, h with
  | m :: l :: rest, h =>
    simp only [decodeStr] at h
    split at h
    · rename_i hc
      cases h
      have hc' : (rest.take l.toNat).length ≤ n ∧ n ≤ 254 := ⟨by simp; omega, hc.2.1⟩
      exact ⟨_, by simp only [encodeStr]; rw [iteTrue hc']⟩
    · cases h

def strCodec (n : Nat) : Codec where
  width := 2 + n
  decode := decodeStr n
  encode := encodeStr n
  strict := false
  encode_length := encodeStr_length n
  decode_length := decodeStr_length n
  decode_encode := decodeStr_encodeStr n
  reencode := decodeStr_reencode n
  canonical := by intro h; cases h

/-- The bytes of a list without its trailing spaces. -/
def stripSpaces (b : List UInt8) : List UInt8 := (b.reverse.dropWhile (· == 0x20)).reverse

theorem dropWhile_spaces (k : Nat) (l : List UInt8) :
    (List.replicate k (0x20 : UInt8) ++ l).dropWhile (· == 0x20) = l.dropWhile (· == 0x20) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

theorem dropWhile_head (l : List UInt8) (h : l.head? ≠ some 0x20) : l.dropWhile (· == 0x20) = l := by
  cases l with
  | nil => rfl
  | cons a rest =>
    simp only [List.head?_cons, ne_eq, Option.some.injEq] at h
    simp [h]

theorem spaces_dropWhile : ∀ (l : List UInt8),
    l = List.replicate (l.length - (l.dropWhile (· == 0x20)).length) 0x20 ++ l.dropWhile (· == 0x20)
  | [] => rfl
  | a :: rest => by
    by_cases ha : a = 0x20
    · subst ha
      have ih := spaces_dropWhile rest
      have hl : (rest.dropWhile (· == 0x20)).length ≤ rest.length := by
        exact (List.dropWhile_suffix _).length_le
      simp only [List.dropWhile_cons, beq_self_eq_true, ↓reduceIte, List.length_cons]
      rw [show rest.length + 1 - (rest.dropWhile (· == 0x20)).length =
          (rest.length - (rest.dropWhile (· == 0x20)).length) + 1 by omega, List.replicate_succ,
        List.cons_append, ← ih]
    · have : (a == 0x20) = false := by simpa using ha
      simp [this]

theorem stripSpaces_append (c : List UInt8) (k : Nat) (hc : c.getLast? ≠ some 0x20) :
    stripSpaces (c ++ List.replicate k 0x20) = c := by
  unfold stripSpaces
  rw [List.reverse_append, List.reverse_replicate, dropWhile_spaces,
    dropWhile_head _ (by rw [List.head?_reverse]; exact hc), List.reverse_reverse]

theorem stripSpaces_getLast (b : List UInt8) : (stripSpaces b).getLast? ≠ some 0x20 := by
  unfold stripSpaces
  rw [List.getLast?_reverse]
  generalize b.reverse = l
  induction l with
  | nil => simp
  | cons a rest ih =>
    by_cases ha : a = 0x20
    · subst ha; simpa using ih
    · have : (a == 0x20) = false := by simpa using ha
      simp [this, ha]

theorem stripSpaces_spaces (b : List UInt8) :
    stripSpaces b ++ List.replicate (b.length - (stripSpaces b).length) 0x20 = b := by
  unfold stripSpaces
  have h := spaces_dropWhile b.reverse
  simp only [List.length_reverse] at h ⊢
  conv => rhs; rw [← List.reverse_reverse b, h]
  rw [List.reverse_append, List.reverse_replicate]

/-- FSTRING[n] as `get_fstring` reads it: `n` bytes without their trailing spaces. -/
def decodeFStr (n : Nat) (b : List UInt8) : Option Scalar :=
  if b.length = n then some (.chars (stripSpaces b)) else none

/-- `set_fstring`: the text padded with spaces. A text ending in a space is refused: it would
    not read back. -/
def encodeFStr (n : Nat) : Scalar → Option (List UInt8)
  | .chars c => if c.length ≤ n ∧ c.getLast? ≠ some 0x20 then some (c ++ List.replicate (n - c.length) 0x20) else none
  | _ => none

def fstrCodec (n : Nat) : Codec where
  width := n
  decode := decodeFStr n
  encode := encodeFStr n
  strict := true
  encode_length := by
    intro v b h
    cases v <;> simp only [encodeFStr, reduceCtorEq] at h
    split at h
    · rename_i hc; cases h; simp; omega
    · cases h
  decode_length := by
    intro b v h
    unfold decodeFStr at h
    split at h
    · assumption
    · cases h
  decode_encode := by
    intro v b h
    cases v <;> simp only [encodeFStr, reduceCtorEq] at h
    split at h
    · rename_i c hc
      cases h
      simp only [decodeFStr, List.length_append, List.length_replicate]
      rw [iteTrue (by omega), stripSpaces_append _ _ hc.2]
    · cases h
  reencode := by
    intro b v h
    unfold decodeFStr at h
    split at h
    · rename_i hl
      cases h
      have hle : (stripSpaces b).length ≤ n := by
        have := congrArg List.length (stripSpaces_spaces b); simp at this; omega
      exact ⟨_, by simp only [encodeFStr]; rw [iteTrue ⟨hle, stripSpaces_getLast b⟩]⟩
    · cases h
  canonical := by
    intro _ b v h
    unfold decodeFStr at h
    split at h
    · rename_i hl
      cases h
      have hle : (stripSpaces b).length ≤ n := by
        have := congrArg List.length (stripSpaces_spaces b); simp at this; omega
      simp only [encodeFStr]
      rw [iteTrue ⟨hle, stripSpaces_getLast b⟩, ← hl, stripSpaces_spaces]
    · cases h

/-- Big-endian 16-bit units. -/
def units : List UInt8 → List Nat
  | a :: b :: rest => beVal [a, b] :: units rest
  | _ => []

def notSurrogate (u : Nat) : Bool := u < 0xD800 || 0xDFFF < u

theorem units_flatMap (us : List Nat) (h : ∀ u ∈ us, u < 65536) : units (us.flatMap (beN 2)) = us := by
  induction us with
  | nil => rfl
  | cons u rest ih =>
    have hu := h u (by simp)
    have hb : beN 2 u = [(beN 2 u)[0]!, (beN 2 u)[1]!] := by simp [beN]
    simp only [List.flatMap_cons]
    rw [hb, List.cons_append, List.cons_append, List.nil_append, units, ← hb, beVal_beN,
      Nat.mod_eq_of_lt (by simpa using hu), ih (fun x hx => h x (by simp [hx]))]

theorem flatMap_units (b : List UInt8) (h : b.length % 2 = 0) : (units b).flatMap (beN 2) = b := by
  match b, h with
  | [], _ => rfl
  | [_], h => simp at h
  | a :: c :: rest, h =>
    have ih := flatMap_units rest (by simp at h; omega)
    simp only [units, List.flatMap_cons, ih]
    have := beN_beVal [a, c]
    simp only [List.length_cons, List.length_nil] at this
    rw [this]; rfl

theorem units_lt (b : List UInt8) : ∀ u ∈ units b, u < 65536 := by
  match b with
  | [] | [_] => simp [units]
  | a :: c :: rest =>
    intro u hu
    simp only [units, List.mem_cons] at hu
    rcases hu with hu | hu
    · subst hu; have := beVal_lt [a, c]; simpa using this
    · exact units_lt rest u hu

theorem units_length (b : List UInt8) : (units b).length = b.length / 2 := by
  match b with
  | [] | [_] => simp [units]
  | a :: c :: rest => simp only [units, List.length_cons, units_length rest]; omega

/-- WSTRING[n] as `get_wstring` reads it: a maximum and a length in characters (16 bits each)
    and `2n` bytes, of which the first `2 * length` are the text in UTF-16. Like python-snap7
    the maximum may be anything from the length to 16382; unlike it, a surrogate (a character
    outside the Basic Multilingual Plane, which `set_wstring` refuses) is refused. -/
def decodeWStr (n : Nat) : List UInt8 → Option Scalar
  | m1 :: m2 :: l1 :: l2 :: rest =>
    let m := beVal [m1, m2]
    let l := beVal [l1, l2]
    if rest.length = 2 * n ∧ n ≤ 16382 ∧ l ≤ m ∧ m ≤ 16382 ∧ l ≤ n ∧
        (units (rest.take (2 * l))).all notSurrogate then
      some (.wchars (units (rest.take (2 * l))))
    else none
  | _ => none

/-- `set_wstring` into the zeroed buffer `write_tag` makes. -/
def encodeWStr (n : Nat) : Scalar → Option (List UInt8)
  | .wchars us =>
    if us.length ≤ n ∧ n ≤ 16382 ∧ us.all (fun u => u < 65536 && notSurrogate u) then
      some (beN 2 n ++ beN 2 us.length ++ us.flatMap (beN 2) ++ List.replicate (2 * (n - us.length)) 0)
    else none
  | _ => none

theorem flatMap_beN_length (us : List Nat) : (us.flatMap (beN 2)).length = 2 * us.length := by
  induction us with
  | nil => rfl
  | cons u rest ih => simp only [List.flatMap_cons, List.length_append, beN_length, ih, List.length_cons]; omega

theorem encodeWStr_length (n : Nat) (v : Scalar) (b : List UInt8) (h : encodeWStr n v = some b) :
    b.length = 4 + 2 * n := by
  cases v <;> simp only [encodeWStr, reduceCtorEq] at h
  split at h
  · rename_i hc; cases h
    simp only [List.length_append, beN_length, flatMap_beN_length, List.length_replicate]; omega
  · cases h

theorem decodeWStr_length (n : Nat) (b : List UInt8) (v : Scalar) (h : decodeWStr n b = some v) :
    b.length = 4 + 2 * n := by
  match b, h with
  | m1 :: m2 :: l1 :: l2 :: rest, h =>
    simp only [decodeWStr] at h
    split at h
    · rename_i hc; simp; omega
    · cases h

theorem decodeWStr_encodeWStr (n : Nat) (v : Scalar) (b : List UInt8) (h : encodeWStr n v = some b) :
    decodeWStr n b = some v := by
  cases v <;> simp only [encodeWStr, reduceCtorEq] at h
  rename_i us
  split at h
  · rename_i hc
    obtain ⟨hlen, hn, hall⟩ := hc
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hall
    cases h
    have e1 : beN 2 n = [UInt8.ofNat (n / 256 % 256), UInt8.ofNat (n % 256)] := by simp [beN]
    have e2 : beN 2 us.length = [UInt8.ofNat (us.length / 256 % 256), UInt8.ofNat (us.length % 256)] := by
      simp [beN]
    have v1 : beVal [UInt8.ofNat (n / 256 % 256), UInt8.ofNat (n % 256)] = n := by
      rw [← e1, beVal_beN]; exact Nat.mod_eq_of_lt (by simp; omega)
    have v2 : beVal [UInt8.ofNat (us.length / 256 % 256), UInt8.ofNat (us.length % 256)] = us.length := by
      rw [← e2, beVal_beN]; exact Nat.mod_eq_of_lt (by simp; omega)
    have ht : (us.flatMap (beN 2) ++ List.replicate (2 * (n - us.length)) 0).take (2 * us.length) =
        us.flatMap (beN 2) := List.take_left' (flatMap_beN_length us)
    have hu : units (us.flatMap (beN 2)) = us := units_flatMap us (fun u hu => (hall u hu).1)
    rw [e1, e2]
    simp only [List.cons_append, List.nil_append, decodeWStr]
    rw [v1, v2, ht, hu]
    rw [iteTrue ⟨by rw [List.length_append, flatMap_beN_length, List.length_replicate]; omega, hn, hlen, by omega, hlen,
      by simp only [List.all_eq_true]; exact fun u hu => (hall u hu).2⟩]
  · cases h

theorem decodeWStr_reencode (n : Nat) (b : List UInt8) (v : Scalar) (h : decodeWStr n b = some v) :
    ∃ b', encodeWStr n v = some b' := by
  match b, h with
  | m1 :: m2 :: l1 :: l2 :: rest, h =>
    simp only [decodeWStr] at h
    split at h
    · rename_i hc
      obtain ⟨hr, hn, hlm, hm, hl, hs⟩ := hc
      cases h
      have hlen : (units (rest.take (2 * beVal [l1, l2]))).length = beVal [l1, l2] := by
        rw [units_length, List.length_take]; omega
      have hall : (units (rest.take (2 * beVal [l1, l2]))).all (fun u => u < 65536 && notSurrogate u) = true := by
        simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs ⊢
        exact fun u hu => ⟨units_lt _ u hu, hs u hu⟩
      exact ⟨_, by simp only [encodeWStr]; rw [iteTrue ⟨by omega, hn, hall⟩]⟩
    · cases h

def wstrCodec (n : Nat) : Codec where
  width := 4 + 2 * n
  decode := decodeWStr n
  encode := encodeWStr n
  strict := false
  encode_length := encodeWStr_length n
  decode_length := decodeWStr_length n
  decode_encode := decodeWStr_encodeWStr n
  reencode := decodeWStr_reencode n
  canonical := by intro h; cases h

/-- The codec of `STRING[n]`, `WSTRING[n]` or `FSTRING[n]`. -/
def textCodec (kind : List Char) (n : Nat) : Codec :=
  if kind = TagAddress.fstringType then fstrCodec n
  else if kind = TagAddress.stringType then strCodec n
  else wstrCodec n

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
  if datatype = boolType then some .bits
  else match TagAddress.textType datatype with
    | some (kind, n) => some (.elems (textCodec kind n))
    | none => (codecs.lookup datatype).map .elems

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
  | .nat _ :: _, _, h | .int _ :: _, _, h | .dt _ :: _, _, h | .dtl _ :: _, _, h | .chars _ :: _, _, h
  | .wchars _ :: _, _, h => by simp [toBools] at h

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
    split at h
    · rename_i kind n ht
      cases h
      simp only [Tag.size, ht]
      unfold textCodec
      by_cases h1 : kind = TagAddress.fstringType
      · simp [h1, fstrCodec]
      · by_cases h2 : kind = TagAddress.stringType
        · subst h2; simp [h1, strCodec]
        · simp [h1, h2, wstrCodec]
    · rename_i ht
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
        simp [Tag.size, ht, hf, hb]

theorem layout_bits (t : Tag) (h : layout t.datatype = some .bits) : t.datatype = boolType := by
  unfold layout at h
  split at h
  · assumption
  · split at h
    · cases h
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

/-- Whether a type's values have one encoding each: all but S5TIME, STRING and WSTRING (whose
    unused bytes and maximum are not part of the value). -/
def strictType (datatype : List Char) : Bool :=
  match layout datatype with
  | some (.elems c) => c.strict
  | _ => true

/-- Every tag value of a strict type read is written back as the same bytes; the others are
    written back in some encoding (`encodeTag_reencode`). -/
theorem encodeTag_decodeTag (t : Tag) (bytes : List UInt8) (vs : List Scalar)
    (hs : strictType t.datatype = true) (h : decodeTag t bytes = some vs) :
    encodeTag t bytes vs = some bytes := by
  have hcount := (decodeTag_size t bytes vs h).2
  unfold decodeTag at h
  unfold encodeTag
  unfold strictType at hs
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
    try rw [hl] at ⊢
    simp only [hl] at hs
    simp only [hcount, ↓reduceIte]
    exact encodeElems_decodeElems c hs t.count bytes vs h
  · cases h

/-- Every tag value read is written back in some encoding. -/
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
