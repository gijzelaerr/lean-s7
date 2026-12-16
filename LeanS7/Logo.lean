import LeanS7.TagAddress

/-!
# LOGO! VM addresses

A LOGO! 0BA7/0BA8 exposes its variable memory (VM) as DB 1. python-snap7's `snap7.logo`
names VM locations with short addresses:

* `V10.3`: bit 3 of byte 10 (one to four digits before the dot, a bit from 0 to 7);
* `V10`: byte 10;
* `VW20`: the 16-bit word at byte 20;
* `VD30`: the 32-bit double word at byte 30.

`parseVm` follows `parse_address` (python-snap7 after gijzelaerr/python-snap7#1038): the
whole address, ASCII digits only, leading zeros accepted as `int()` accepts them. It
returns what `parse_address` returns: the kind and the start, which for a bit is
`8 * byte + bit`. `VmAddress.access` is the DB 1 range `Logo.read()` and `Logo.write()`
then read, and `decodeVm` how `Logo.read()` turns those bytes into an integer.

`parseVm_renderVm`: every address with a bit start below 80000 is read back from its
text, and `renderVm_injective` follows. `parseVm_access_size`: an accepted address reads
1, 2 or 4 bytes, and a bit address a byte below 10000.
-/

namespace LeanS7.Logo

open LeanS7.TagAddress

/-- The width of a VM access (python-snap7's `WordLen.Bit`, `Byte`, `Word`, `DWord`). -/
inductive VmKind where
  | bit
  | byte
  | word
  | dword
  deriving DecidableEq, Repr, BEq

/-- What `parse_address` returns: the kind and the start, `8 * byte + bit` for a bit. -/
structure VmAddress where
  kind : VmKind
  start : Nat
  deriving DecidableEq, Repr, BEq

/-- A bit number: one ASCII digit from 0 to 7. -/
def parseBitDigit : List Char → Except String Nat
  | [c] => if '0' ≤ c ∧ c ≤ '7' then .ok (digitValue c) else .error "invalid bit"
  | _ => .error "invalid bit"

/-- `V<byte>.<bit>` after the `V`: one to four digits, a dot and a bit. -/
def parseBitAddress (s : List Char) : Except String Nat :=
  match splitFirst '.' s with
  | none => .error "not a bit address"
  | some (byte, bit) =>
    if byte.length ≤ 4 then do
      let n ← parseNumber byte
      let b ← parseBitDigit bit
      pure (8 * n + b)
    else .error "a bit address has at most four byte digits"

/-- A byte or bit address after the `V`: a bit address when it has a dot. -/
def parsePlain (s : List Char) : Except String VmAddress :=
  if '.' ∈ s then do pure { kind := .bit, start := ← parseBitAddress s }
  else do pure { kind := .byte, start := ← parseNumber s }

/-- The address after the `V`. -/
def parseVmBody : List Char → Except String VmAddress
  | c :: rest =>
    if c = 'W' then do pure { kind := .word, start := ← parseNumber rest }
    else if c = 'D' then do pure { kind := .dword, start := ← parseNumber rest }
    else parsePlain (c :: rest)
  | [] => parsePlain []

/-- python-snap7's `parse_address`, on the address as characters. -/
def parseVm : List Char → Except String VmAddress
  | c :: rest => if c = 'V' then parseVmBody rest else .error "Unknown address format"
  | [] => .error "Unknown address format"

/-- The address's text, without leading zeros. -/
def renderVm (a : VmAddress) : List Char :=
  match a.kind with
  | .bit => 'V' :: (digits (a.start / 8) ++ '.' :: [digitChar (a.start % 8)])
  | .byte => 'V' :: digits a.start
  | .word => 'V' :: 'W' :: digits a.start
  | .dword => 'V' :: 'D' :: digits a.start

/-- The DB 1 byte range `Logo.read()` and `Logo.write()` access: the offset and the size.
    A bit is read (and written back) as its whole byte. -/
def VmAddress.access (a : VmAddress) : Nat × Nat :=
  match a.kind with
  | .bit => (a.start / 8, 1)
  | .byte => (a.start, 1)
  | .word => (a.start, 2)
  | .dword => (a.start, 4)

/-- Two's complement of a `bits`-wide unsigned value. -/
def signed (bits : Nat) (value : Nat) : Int :=
  if value < 2 ^ (bits - 1) then value else (value : Int) - 2 ^ bits

/-- `Logo.read()` on the bytes of `a.access`: the bit, the unsigned byte, or the signed
    big-endian word or double word. `none` when the bytes are not as many as `access` asks. -/
def decodeVm (a : VmAddress) (data : List UInt8) : Option Int :=
  match a.kind, data with
  | .bit, [b] => some ((b.toNat / 2 ^ (a.start % 8)) % 2)
  | .byte, [b] => some b.toNat
  | .word, [b0, b1] => some (signed 16 (b0.toNat * 256 + b1.toNat))
  | .dword, [b0, b1, b2, b3] =>
    some (signed 32 (((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat) * 256 + b3.toNat))
  | _, _ => none

/-! ## Round trip -/

theorem digits_length_le : ∀ (k n : Nat), 1 ≤ k → n < 10 ^ k → (digits n).length ≤ k := by
  intro k
  induction k with
  | zero => intro n h; omega
  | succ k ih =>
    intro n _ hn
    rw [digits]
    split
    · simp
    · rename_i h10
      have hk : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · subst h; simp at hn; omega
        · exact h
      have : n / 10 < 10 ^ k := by
        rw [Nat.pow_succ] at hn
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hn)
      simp only [List.length_append, List.length_singleton]
      have := ih (n / 10) hk this
      omega

theorem dot_not_mem_digits (n : Nat) : '.' ∉ digits n :=
  not_mem_digits n '.' (by decide)

theorem parseBitDigit_digitChar (d : Nat) (h : d < 8) : parseBitDigit [digitChar d] = .ok d := by
  match d, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem digits_head (n : Nat) : ∃ c rest, digits n = c :: rest ∧ isAsciiDigit c = true := by
  cases h : digits n with
  | nil => exact absurd h (digits_ne_nil n)
  | cons c rest => exact ⟨c, rest, rfl, digits_digit n c (by rw [h]; simp)⟩

/-- A well-formed address is read back from its text. A bit address needs a byte below
    10000, which `parse_address` reads with at most four digits. -/
theorem parseVm_renderVm (a : VmAddress) (h : a.kind = .bit → a.start < 80000) :
    parseVm (renderVm a) = .ok a := by
  obtain ⟨kind, start⟩ := a
  obtain ⟨c, rest, hd, hc⟩ := digits_head start
  have hcW : c ≠ 'W' := by intro e; subst e; simp [isAsciiDigit] at hc
  have hcD : c ≠ 'D' := by intro e; subst e; simp [isAsciiDigit] at hc
  cases kind with
  | word => simp [renderVm, parseVm, parseVmBody, parseNumber_digits, bind, Except.bind, pure, Except.pure]
  | dword => simp [renderVm, parseVm, parseVmBody, parseNumber_digits, bind, Except.bind, pure, Except.pure]
  | byte =>
    have hdot : '.' ∉ digits start := dot_not_mem_digits start
    simp only [renderVm, parseVm, ite_true]
    rw [hd]
    simp only [parseVmBody, hcW, hcD, ite_false, ← hd]
    simp [parsePlain, hdot, parseNumber_digits, bind, Except.bind, pure, Except.pure]
  | bit =>
    have hlt : start < 80000 := h rfl
    obtain ⟨c', rest', hd', hc'⟩ := digits_head (start / 8)
    have hcW' : c' ≠ 'W' := by intro e; subst e; simp [isAsciiDigit] at hc'
    have hcD' : c' ≠ 'D' := by intro e; subst e; simp [isAsciiDigit] at hc'
    have hlen : (digits (start / 8)).length ≤ 4 := digits_length_le 4 _ (by omega) (by simp; omega)
    have hsplit := splitFirst_append '.' [digitChar (start % 8)] (digits (start / 8))
      (dot_not_mem_digits _)
    have hbit := parseBitDigit_digitChar (start % 8) (Nat.mod_lt _ (by omega))
    have hmem : '.' ∈ digits (start / 8) ++ '.' :: [digitChar (start % 8)] := by simp
    simp only [renderVm, parseVm, ite_true]
    have hbody : parseVmBody (digits (start / 8) ++ '.' :: [digitChar (start % 8)])
        = parsePlain (digits (start / 8) ++ '.' :: [digitChar (start % 8)]) := by
      rw [hd']
      simp only [List.cons_append, parseVmBody, hcW', hcD', ite_false]
    rw [hbody]
    simp only [parsePlain, if_pos hmem, parseBitAddress, hsplit, if_pos hlen]
    simp [parseNumber_digits, hbit, bind, Except.bind, pure, Except.pure]
    omega

theorem renderVm_injective (a b : VmAddress) (ha : a.kind = .bit → a.start < 80000)
    (hb : b.kind = .bit → b.start < 80000) (h : renderVm a = renderVm b) : a = b := by
  have := parseVm_renderVm a ha
  rw [h, parseVm_renderVm b hb] at this
  exact (Except.ok.inj this).symm

theorem parseBitAddress_lt (s : List Char) (n : Nat) (h : parseBitAddress s = .ok n) : n < 80000 := by
  unfold parseBitAddress at h
  split at h
  · cases h
  · rename_i byte bit _
    split at h
    · rename_i hlen
      cases hn : parseNumber byte with
      | error e => simp [hn, bind, Except.bind] at h
      | ok v =>
        cases hb : parseBitDigit bit with
        | error e => simp [hn, hb, bind, Except.bind] at h
        | ok d =>
          simp [hn, hb, bind, Except.bind, pure, Except.pure] at h
          obtain ⟨hne, hall, hv⟩ := (parseNumber_ok_iff byte v).mp hn
          have hv' : v < 10000 := by
            rw [← hv]
            exact digitsValue_lt byte hlen hall
          have hd : d < 8 := parseBitDigit_lt bit d hb
          omega
    · cases h
where
  parseBitDigit_lt (s : List Char) (d : Nat) (h : parseBitDigit s = .ok d) : d < 8 := by
    unfold parseBitDigit at h
    split at h
    · rename_i c
      split at h
      · rename_i hc
        cases h
        have h1 := hc.2
        simp only [digitValue]
        have : c.toNat ≤ '7'.toNat := (Char.le_def).mp h1
        have : ('7' : Char).toNat = 55 := rfl
        have : ('0' : Char).toNat = 48 := rfl
        omega
      · cases h
    · cases h
  digitsValue_lt (s : List Char) (hlen : s.length ≤ 4) (hall : ∀ c ∈ s, isAsciiDigit c = true) :
      digitsValue s < 10000 := by
    have step : ∀ (l : List Char) (acc : Nat), (∀ c ∈ l, isAsciiDigit c = true) →
        l.foldl (fun n c => 10 * n + digitValue c) acc < (acc + 1) * 10 ^ l.length := by
      intro l
      induction l with
      | nil => intro acc _; simp
      | cons c cs ih =>
        intro acc hcs
        have hc := hcs c (by simp)
        have hdig : digitValue c < 10 := by
          simp only [isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq] at hc
          have h1 : '0'.toNat ≤ c.toNat := (Char.le_def).mp hc.1
          have h2 : c.toNat ≤ '9'.toNat := (Char.le_def).mp hc.2
          have : ('9' : Char).toNat = 57 := rfl
          have : ('0' : Char).toNat = 48 := rfl
          simp only [digitValue]; omega
        simp only [List.foldl_cons, List.length_cons]
        have := ih (10 * acc + digitValue c) (fun x hx => hcs x (by simp [hx]))
        calc _ < (10 * acc + digitValue c + 1) * 10 ^ cs.length := this
          _ ≤ (acc + 1) * 10 * 10 ^ cs.length := Nat.mul_le_mul_right _ (by omega)
          _ = (acc + 1) * 10 ^ (cs.length + 1) := by rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 10]
    have := step s 0 hall
    simp only [Nat.zero_add, Nat.one_mul] at this
    have hp : 10 ^ s.length ≤ 10 ^ 4 := Nat.pow_le_pow_right (by omega) hlen
    exact Nat.lt_of_lt_of_le this hp

/-- An accepted address reads 1, 2 or 4 bytes, and a bit address a byte below 10000. -/
theorem parseVm_access_size (s : List Char) (a : VmAddress) (h : parseVm s = .ok a) :
    (a.access.2 = 1 ∨ a.access.2 = 2 ∨ a.access.2 = 4) ∧ (a.kind = .bit → a.access.1 < 10000) := by
  obtain ⟨kind, start⟩ := a
  cases kind with
  | word => simp [VmAddress.access]
  | dword => simp [VmAddress.access]
  | byte => simp [VmAddress.access]
  | bit =>
    refine ⟨by simp [VmAddress.access], fun _ => ?_⟩
    simp only [VmAddress.access]
    have : start < 80000 := by
      have hplain : ∀ t, parsePlain t = .ok ⟨.bit, start⟩ → start < 80000 := by
        intro t ht
        unfold parsePlain at ht
        split at ht
        · cases hb : parseBitAddress t with
          | error e => simp [hb, bind, Except.bind] at ht
          | ok n =>
            simp [hb, bind, Except.bind, pure, Except.pure] at ht
            rw [← ht]
            exact parseBitAddress_lt _ n hb
        · cases hn : parseNumber t <;> simp [hn, bind, Except.bind, pure, Except.pure] at ht
      match s, h with
      | c :: rest, h =>
        simp only [parseVm] at h
        split at h
        · match rest, h with
          | d :: rest', h =>
            simp only [parseVmBody] at h
            split at h
            · cases hn : parseNumber rest' <;> simp [hn, bind, Except.bind, pure, Except.pure] at h
            · split at h
              · cases hn : parseNumber rest' <;> simp [hn, bind, Except.bind, pure, Except.pure] at h
              · exact hplain _ h
          | [], h => exact hplain _ h
        · cases h
      | [], h => cases h
    omega

/-! ## Read values -/

/-- `decodeVm` returns a value exactly when it gets as many bytes as `access` reads. -/
theorem decodeVm_isSome_iff (a : VmAddress) (data : List UInt8) :
    (decodeVm a data).isSome ↔ data.length = a.access.2 := by
  rcases a with ⟨kind, start⟩
  cases kind <;>
    rcases data with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, rest⟩⟩⟩⟩⟩ <;>
    simp [decodeVm, VmAddress.access]

/-- The value a LOGO! read returns lies in its type's range: 0 or 1 for a bit, an unsigned
    byte, and a signed 16- or 32-bit integer for a word or double word. -/
theorem decodeVm_range (a : VmAddress) (data : List UInt8) (v : Int)
    (h : decodeVm a data = some v) :
    match a.kind with
    | .bit => 0 ≤ v ∧ v ≤ 1
    | .byte => 0 ≤ v ∧ v ≤ 255
    | .word => -32768 ≤ v ∧ v ≤ 32767
    | .dword => -2147483648 ≤ v ∧ v ≤ 2147483647 := by
  rcases a with ⟨kind, start⟩
  cases kind <;>
    rcases data with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, rest⟩⟩⟩⟩⟩ <;>
    simp [decodeVm] at h <;> subst h <;> simp only
  · refine ⟨Int.emod_nonneg _ (by decide), ?_⟩
    have := Int.emod_lt_of_pos ((b0.toNat : Int) / 2 ^ (start % 8)) (by decide : (0 : Int) < 2)
    omega
  · have := b0.toNat_lt; omega
  · have := b0.toNat_lt; have := b1.toNat_lt
    unfold signed; split <;> simp_all <;> omega
  · have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
    unfold signed; split <;> simp_all <;> omega

/-! ## Written values -/

/-- `struct.pack(">H", u)` for `u < 65536`. -/
def wordBytes (u : Nat) : List UInt8 := [UInt8.ofNat (u / 256), UInt8.ofNat (u % 256)]

/-- `struct.pack(">L", u)` for `u < 2 ^ 32`. -/
def dwordBytes (u : Nat) : List UInt8 :=
  [UInt8.ofNat (u / 16777216), UInt8.ofNat (u / 65536 % 256), UInt8.ofNat (u / 256 % 256), UInt8.ofNat (u % 256)]

/-- The byte with bit `k` set (`value > 0`) or cleared, as `|=` and `&= ~` leave it. -/
def setBit (n k : Nat) (on : Bool) : Nat :=
  let isSet := n / 2 ^ k % 2 = 1
  if on then (if isSet then n else n + 2 ^ k) else (if isSet then n - 2 ^ k else n)

/-- `Logo.write()`'s bytes for `value`, given the byte a bit write reads first (`current`; the
    other kinds ignore it): that byte with the bit set when `value > 0` and cleared otherwise,
    or `struct.pack` of `>B`, `>h` or `>l`, `none` when `value` is out of its range. -/
def encodeVm (a : VmAddress) (value : Int) (current : UInt8) : Option (List UInt8) :=
  match a.kind with
  | .bit => some [UInt8.ofNat (setBit current.toNat (a.start % 8) (decide (0 < value)))]
  | .byte => if 0 ≤ value ∧ value < 256 then some [UInt8.ofNat value.toNat] else none
  | .word => if -32768 ≤ value ∧ value < 32768 then some (wordBytes (value % 65536).toNat) else none
  | .dword =>
    if -2147483648 ≤ value ∧ value < 2147483648 then some (dwordBytes (value % 4294967296).toNat) else none

/-- A write is exactly the bytes `access` names. -/
theorem encodeVm_size (a : VmAddress) (value : Int) (current : UInt8) (data : List UInt8)
    (h : encodeVm a value current = some data) : data.length = a.access.2 := by
  rcases a with ⟨kind, start⟩
  cases kind <;> simp only [encodeVm] at h <;> (try split at h) <;> simp at h <;> subst h <;>
    simp [VmAddress.access, wordBytes, dwordBytes]

theorem bit_cases (k : Nat) (h : k < 8) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega

theorem setBit_lt (n k : Nat) (on : Bool) (hn : n < 256) (hk : k < 8) : setBit n k on < 256 := by
  unfold setBit
  rcases bit_cases k hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases on <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> split <;> omega

theorem setBit_bit (n k : Nat) (on : Bool) (hn : n < 256) (hk : k < 8) :
    setBit n k on / 2 ^ k % 2 = if on then 1 else 0 := by
  unfold setBit
  rcases bit_cases k hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases on <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> split <;> omega

theorem setBit_other (n k j : Nat) (on : Bool) (hn : n < 256) (hk : k < 8) (hj : j < 8) (hjk : j ≠ k) :
    setBit n k on / 2 ^ j % 2 = n / 2 ^ j % 2 := by
  unfold setBit
  rcases bit_cases k hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases bit_cases j hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (try exact absurd rfl hjk) <;>
    cases on <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> split <;> omega

theorem setBit_same (n k : Nat) : setBit n k (n / 2 ^ k % 2 = 1) = n := by
  unfold setBit
  by_cases h : n / 2 ^ k % 2 = 1 <;> simp [h]

theorem toNat_ofNat_lt (n : Nat) (h : n < 256) : (UInt8.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

theorem signed16 (v : Int) (h1 : -32768 ≤ v) (h2 : v < 32768) : signed 16 (v % 65536).toNat = v := by
  have hnn : 0 ≤ v % 65536 := Int.emod_nonneg _ (by decide)
  have hc : ((v % 65536).toNat : Int) = v % 65536 := Int.toNat_of_nonneg hnn
  have hp : (2 : Nat) ^ (16 - 1) = 32768 := by decide
  have hq : (2 : Int) ^ 16 = 65536 := by decide
  unfold signed
  rw [hp, hq]
  split <;> omega

theorem signed32 (v : Int) (h1 : -2147483648 ≤ v) (h2 : v < 2147483648) :
    signed 32 (v % 4294967296).toNat = v := by
  have hnn : 0 ≤ v % 4294967296 := Int.emod_nonneg _ (by decide)
  have hc : ((v % 4294967296).toNat : Int) = v % 4294967296 := Int.toNat_of_nonneg hnn
  have hp : (2 : Nat) ^ (32 - 1) = 2147483648 := by decide
  have hq : (2 : Int) ^ 32 = 4294967296 := by decide
  unfold signed
  rw [hp, hq]
  split <;> omega

theorem cast_bit (x k : Nat) : (x : Int) / 2 ^ k % 2 = ((x / 2 ^ k % 2 : Nat) : Int) := by
  rw [Int.natCast_emod, Int.natCast_ediv, Int.natCast_pow]; rfl

/-- A value in range reads back as itself; a bit reads back as 1 when the value was positive. -/
theorem decodeVm_encodeVm (a : VmAddress) (value : Int) (current : UInt8) (data : List UInt8)
    (h : encodeVm a value current = some data) :
    decodeVm a data = some (if a.kind = .bit then (if 0 < value then 1 else 0) else value) := by
  rcases a with ⟨kind, start⟩
  have hc := current.toNat_lt
  have hk : start % 8 < 8 := Nat.mod_lt _ (by decide)
  cases kind <;> simp only [encodeVm] at h <;> (try split at h) <;> simp at h <;> subst h
  · have hl := setBit_lt current.toNat (start % 8) (decide (0 < value)) hc hk
    have hb := setBit_bit current.toNat (start % 8) (decide (0 < value)) hc hk
    simp only [decodeVm, toNat_ofNat_lt _ hl, ite_true, cast_bit]
    rw [hb]
    by_cases hv : 0 < value <;> simp [hv]
  · rename_i hr
    simp [decodeVm, toNat_ofNat_lt _ (by omega : value.toNat < 256)]
    omega
  · rename_i hr
    have hnn : 0 ≤ value % 65536 := Int.emod_nonneg _ (by decide)
    have hu : (value % 65536).toNat < 65536 := by omega
    simp only [decodeVm, wordBytes, toNat_ofNat_lt _ (by omega : (value % 65536).toNat / 256 < 256),
      toNat_ofNat_lt _ (by omega : (value % 65536).toNat % 256 < 256)]
    have : (value % 65536).toNat / 256 * 256 + (value % 65536).toNat % 256 = (value % 65536).toNat := by omega
    simp [this, signed16 value hr.1 hr.2]
  · rename_i hr
    have hnn : 0 ≤ value % 4294967296 := Int.emod_nonneg _ (by decide)
    have hu : (value % 4294967296).toNat < 4294967296 := by omega
    simp only [decodeVm, dwordBytes,
      toNat_ofNat_lt _ (by omega : (value % 4294967296).toNat / 16777216 < 256),
      toNat_ofNat_lt _ (by omega : (value % 4294967296).toNat / 65536 % 256 < 256),
      toNat_ofNat_lt _ (by omega : (value % 4294967296).toNat / 256 % 256 < 256),
      toNat_ofNat_lt _ (by omega : (value % 4294967296).toNat % 256 < 256)]
    have : (((value % 4294967296).toNat / 16777216 * 256 + (value % 4294967296).toNat / 65536 % 256) * 256 +
        (value % 4294967296).toNat / 256 % 256) * 256 + (value % 4294967296).toNat % 256 =
        (value % 4294967296).toNat := by omega
    simp [this, signed32 value hr.1 hr.2]

/-- A bit write keeps the other seven bits of its byte. -/
theorem encodeVm_keeps_other_bits (start : Nat) (value : Int) (current : UInt8) (j : Nat) (hj : j < 8)
    (hjk : j ≠ start % 8) :
    ∃ b, encodeVm ⟨.bit, start⟩ value current = some [b] ∧ b.toNat / 2 ^ j % 2 = current.toNat / 2 ^ j % 2 := by
  have hc := current.toNat_lt
  have hk : start % 8 < 8 := Nat.mod_lt _ (by decide)
  refine ⟨_, rfl, ?_⟩
  rw [toNat_ofNat_lt _ (setBit_lt _ _ _ hc hk)]
  exact setBit_other _ _ _ _ hc hk hj hjk

theorem bytes_eq (x : Nat) (b : UInt8) (h : x = b.toNat) : UInt8.ofNat x = b := by
  apply UInt8.toNat.inj; rw [toNat_ofNat_lt _ (by have := b.toNat_lt; omega)]; exact h

/-- Writing back a value just read leaves the bytes as they were: one representation per value. -/
theorem encodeVm_decodeVm (a : VmAddress) (data : List UInt8) (v : Int) (current : UInt8)
    (h : decodeVm a data = some v) (hcur : a.kind = .bit → data = [current]) :
    encodeVm a v current = some data := by
  rcases a with ⟨kind, start⟩
  have hk : start % 8 < 8 := Nat.mod_lt _ (by decide)
  have hrange := decodeVm_range ⟨kind, start⟩ data v h
  cases kind <;>
    rcases data with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, rest⟩⟩⟩⟩⟩ <;>
    simp [decodeVm] at h <;> subst h <;> simp only at hrange
  · simp at hcur; subst hcur
    simp only [encodeVm, cast_bit] at hrange ⊢
    have hd : decide (0 < ((b0.toNat / 2 ^ (start % 8) % 2 : Nat) : Int)) = decide (b0.toNat / 2 ^ (start % 8) % 2 = 1) := by
      have := Nat.mod_lt (b0.toNat / 2 ^ (start % 8)) (by decide : 0 < 2)
      generalize b0.toNat / 2 ^ (start % 8) % 2 = y at this ⊢
      by_cases hb : y = 1 <;> simp [hb] <;> omega
    rw [hd, setBit_same _ _, UInt8.ofNat_toNat]
  · have := b0.toNat_lt
    simp only [encodeVm]
    rw [if_pos (by omega)]
    simp [Int.toNat_natCast]
  · have h0 := b0.toNat_lt; have h1 := b1.toNat_lt
    have hp : (2 : Nat) ^ (16 - 1) = 32768 := by decide
    have hq : (2 : Int) ^ 16 = 65536 := by decide
    have key : (signed 16 (b0.toNat * 256 + b1.toNat) % 65536).toNat = b0.toNat * 256 + b1.toNat := by
      have : signed 16 (b0.toNat * 256 + b1.toNat) % 65536 = ((b0.toNat * 256 + b1.toNat : Nat) : Int) := by
        unfold signed; rw [hp, hq]; split <;> omega
      rw [this, Int.toNat_natCast]
    simp only [encodeVm]
    rw [if_pos ⟨hrange.1, by omega⟩, key]
    simp only [wordBytes, Option.some.injEq, List.cons.injEq, and_true]
    exact ⟨bytes_eq _ _ (by omega), bytes_eq _ _ (by omega)⟩
  · have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
    have hp : (2 : Nat) ^ (32 - 1) = 2147483648 := by decide
    have hq : (2 : Int) ^ 32 = 4294967296 := by decide
    have key : (signed 32 (((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat) * 256 + b3.toNat) % 4294967296).toNat =
        ((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat) * 256 + b3.toNat := by
      have : signed 32 (((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat) * 256 + b3.toNat) % 4294967296 =
          ((((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat) * 256 + b3.toNat : Nat) : Int) := by
        unfold signed; rw [hp, hq]; split <;> omega
      rw [this, Int.toNat_natCast]
    simp only [encodeVm]
    rw [if_pos ⟨hrange.1, by omega⟩, key]
    simp only [dwordBytes, Option.some.injEq, List.cons.injEq, and_true]
    exact ⟨bytes_eq _ _ (by omega), bytes_eq _ _ (by omega), bytes_eq _ _ (by omega), bytes_eq _ _ (by omega)⟩

end LeanS7.Logo
