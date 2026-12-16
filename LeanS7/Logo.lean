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

end LeanS7.Logo
