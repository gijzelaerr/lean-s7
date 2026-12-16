/-!
# Date, time and character values

The date, time and character types python-snap7's `snap7.util` getters and setters read and
write: DATE, TIME_OF_DAY, LTIME_OF_DAY, TIME, LTIME, S5TIME, DATE_AND_TIME (DT), DTL, LDT,
CHAR and WCHAR. Values are kept as plain numbers and fields (days, milliseconds,
nanoseconds), not calendar objects. Ranges follow TIA Portal's documentation where it is
stricter than python-snap7, which the differential test `integration/value_fuzz.py` reports.
Not used by the client.
-/

namespace LeanS7.DateTime

/-- `k` big-endian bytes of `n` (taken modulo 256^k). -/
def beN : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => beN k (n / 256) ++ [UInt8.ofNat (n % 256)]

/-- The unsigned big-endian value of some bytes. -/
def beVal (bytes : List UInt8) : Nat := bytes.foldl (fun acc b => acc * 256 + b.toNat) 0

theorem beN_length (k n : Nat) : (beN k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [beN, ih]

theorem beVal_append_byte (l : List UInt8) (b : UInt8) : beVal (l ++ [b]) = beVal l * 256 + b.toNat := by
  simp [beVal, List.foldl_append]

theorem beVal_beN (k n : Nat) : beVal (beN k n) = n % 256 ^ k := by
  induction k generalizing n with
  | zero => simp [beN, beVal, Nat.mod_one]
  | succ k ih =>
    rw [beN, beVal_append_byte, ih]
    have h : (UInt8.ofNat (n % 256)).toNat = n % 256 := by
      simp
    rw [h, Nat.pow_succ, Nat.mul_comm (256 ^ k) 256, Nat.mod_mul]
    omega

theorem revInd {P : List UInt8 → Prop} (nil : P []) (step : ∀ l b, P l → P (l ++ [b])) :
    ∀ l, P l := by
  intro l
  rw [← List.reverse_reverse l]
  induction l.reverse with
  | nil => simpa using nil
  | cons b r ih => rw [List.reverse_cons]; exact step _ _ ih

theorem beVal_lt (l : List UInt8) : beVal l < 256 ^ l.length := by
  refine revInd (P := fun l => beVal l < 256 ^ l.length) (by simp [beVal]) ?_ l
  intro l b ih
  rw [beVal_append_byte, List.length_append, List.length_singleton, Nat.pow_succ]
  have := b.toNat_lt
  have : (beVal l + 1) * 256 ≤ 256 ^ l.length * 256 := Nat.mul_le_mul_right _ ih
  omega

theorem beN_beVal (l : List UInt8) : beN l.length (beVal l) = l := by
  refine revInd (P := fun l => beN l.length (beVal l) = l) rfl ?_ l
  intro l b ih
  rw [List.length_append, List.length_singleton, beN, beVal_append_byte]
  have hb := b.toNat_lt
  have h1 : (beVal l * 256 + b.toNat) / 256 = beVal l := by omega
  have h2 : (beVal l * 256 + b.toNat) % 256 = b.toNat := by omega
  rw [h1, h2, ih]
  simp

/-- An unsigned value of `k` bytes that `ok` accepts. -/
def decodeUnsigned (k : Nat) (ok : Nat → Bool) (bytes : List UInt8) : Option Nat :=
  if bytes.length = k ∧ ok (beVal bytes) then some (beVal bytes) else none

theorem decodeUnsigned_beN (k : Nat) (ok : Nat → Bool) (n : Nat) (hn : n < 256 ^ k) (hok : ok n) :
    decodeUnsigned k ok (beN k n) = some n := by
  simp [decodeUnsigned, beN_length, beVal_beN, Nat.mod_eq_of_lt hn, hok]

theorem decodeUnsigned_canonical (k : Nat) (ok : Nat → Bool) (bytes : List UInt8) (n : Nat)
    (h : decodeUnsigned k ok bytes = some n) : beN k n = bytes ∧ ok n ∧ n < 256 ^ k := by
  unfold decodeUnsigned at h
  split at h
  · rename_i hc
    obtain ⟨hl, hok⟩ := hc
    cases h
    refine ⟨?_, hok, ?_⟩
    · rw [← hl]; exact beN_beVal bytes
    · rw [← hl]; exact beVal_lt bytes
  · cases h

/-- Two's complement over `k` bytes. -/
def encodeSigned (k : Nat) (v : Int) : List UInt8 := beN k (v % (256 ^ k : Nat)).toNat

def decodeSigned (k : Nat) (bytes : List UInt8) : Option Int :=
  if bytes.length = k then
    let u := beVal bytes
    some (if 2 * u < 256 ^ k then (u : Int) else (u : Int) - (256 ^ k : Nat))
  else none

private theorem signed_aux (M : Nat) (hM : 0 < M) (v : Int) (hlo : -(M : Int) ≤ 2 * v)
    (hhi : 2 * v < (M : Int)) :
    (v % (M : Int)).toNat < M ∧
      (if 2 * (v % (M : Int)).toNat < M then ((v % (M : Int)).toNat : Int)
        else ((v % (M : Int)).toNat : Int) - (M : Int)) = v := by
  have hm : 0 ≤ v % (M : Int) := Int.emod_nonneg _ (by omega)
  have hm2 : v % (M : Int) < (M : Int) := Int.emod_lt_of_pos _ (by omega)
  have ht : ((v % (M : Int)).toNat : Int) = v % (M : Int) := Int.toNat_of_nonneg hm
  rcases Int.lt_or_le v 0 with hv | hv
  · have : v % (M : Int) = v + (M : Int) := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    refine ⟨by omega, ?_⟩
    split <;> omega
  · have : v % (M : Int) = v := Int.emod_eq_of_lt hv (by omega)
    refine ⟨by omega, ?_⟩
    split <;> omega

theorem decodeSigned_encodeSigned (k : Nat) (v : Int) (hlo : -((256 ^ k : Nat) : Int) ≤ 2 * v)
    (hhi : 2 * v < ((256 ^ k : Nat) : Int)) : decodeSigned k (encodeSigned k v) = some v := by
  have hpos : 0 < 256 ^ k := Nat.pow_pos (by decide)
  obtain ⟨h1, h2⟩ := signed_aux (256 ^ k) hpos v hlo hhi
  unfold decodeSigned encodeSigned
  simp only [beN_length, ↓reduceIte]
  rw [beVal_beN, Nat.mod_eq_of_lt h1]
  exact congrArg some h2

private theorem unsigned_aux (M u : Nat) (hu : u < M) :
    ((if 2 * u < M then (u : Int) else (u : Int) - (M : Int)) % (M : Int)).toNat = u ∧
      -(M : Int) ≤ 2 * (if 2 * u < M then (u : Int) else (u : Int) - (M : Int)) ∧
      2 * (if 2 * u < M then (u : Int) else (u : Int) - (M : Int)) < (M : Int) := by
  split
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]; simp; omega
  · have : ((u : Int) - (M : Int)) % (M : Int) = (u : Int) := by
      rw [Int.sub_emod, Int.emod_self, Int.sub_zero, Int.emod_emod_of_dvd _ (Int.dvd_refl _),
        Int.emod_eq_of_lt (by omega) (by omega)]
    rw [this]; simp; omega

theorem decodeSigned_canonical (k : Nat) (bytes : List UInt8) (v : Int)
    (h : decodeSigned k bytes = some v) :
    encodeSigned k v = bytes ∧ -((256 ^ k : Nat) : Int) ≤ 2 * v ∧ 2 * v < ((256 ^ k : Nat) : Int) := by
  unfold decodeSigned at h
  split at h
  · rename_i hl
    cases h
    have hlt := beVal_lt bytes
    rw [hl] at hlt
    obtain ⟨h1, h2, h3⟩ := unsigned_aux (256 ^ k) (beVal bytes) hlt
    refine ⟨?_, h2, h3⟩
    unfold encodeSigned
    rw [h1, ← hl, beN_beVal]
  · cases h


/-! ## BCD bytes -/

def bcd (n : Nat) : UInt8 := UInt8.ofNat (n / 10 * 16 + n % 10)

def unbcd (b : UInt8) : Option Nat :=
  if b.toNat / 16 ≤ 9 ∧ b.toNat % 16 ≤ 9 then some (b.toNat / 16 * 10 + b.toNat % 16) else none

theorem unbcd_bcd : ∀ n, n < 100 → unbcd (bcd n) = some n := by decide

private def unbcdOk (i : Nat) : Bool :=
  match unbcd (UInt8.ofNat i) with
  | some n => bcd n == UInt8.ofNat i && n < 100
  | none => true

set_option maxRecDepth 8000 in
private theorem unbcdOk_all : ∀ i, i < 256 → unbcdOk i = true := by decide

theorem unbcd_canonical (b : UInt8) (n : Nat) (h : unbcd b = some n) : bcd n = b ∧ n < 100 := by
  have := unbcdOk_all b.toNat b.toNat_lt
  simp only [unbcdOk, UInt8.ofNat_toNat, h, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  exact this

/-! ## Calendar -/

def isLeap (year : Nat) : Bool := year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)

def daysInMonth (year month : Nat) : Nat :=
  match month with
  | 2 => if isLeap year then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

def validDate (year month day : Nat) : Bool :=
  1 ≤ month && month ≤ 12 && 1 ≤ day && day ≤ daysInMonth year month

/-! ## DATE_AND_TIME (DT): eight BCD bytes -/

/-- A DATE_AND_TIME value. `weekday` is the low nibble of the last byte (1 = Sunday on a CPU);
    python-snap7 ignores it on reading, so it is kept as sent. -/
structure Dt where
  year : Nat
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Nat
  millisecond : Nat
  weekday : Nat
  deriving DecidableEq, Repr

def Dt.valid (v : Dt) : Bool :=
  1990 ≤ v.year && v.year ≤ 2089 && validDate v.year v.month v.day && v.hour < 24 && v.minute < 60 &&
    v.second < 60 && v.millisecond < 1000 && v.weekday < 16

/-- Two BCD year digits: 90–99 are 1990–1999, 00–89 are 2000–2089. -/
def dtYear (yy : Nat) : Nat := if yy < 90 then 2000 + yy else 1900 + yy

def dtYearDigits (year : Nat) : Nat := if 2000 ≤ year then year - 2000 else year - 1900

def encodeDt (v : Dt) : List UInt8 :=
  [bcd (dtYearDigits v.year), bcd v.month, bcd v.day, bcd v.hour, bcd v.minute, bcd v.second,
    bcd (v.millisecond / 10), UInt8.ofNat (v.millisecond % 10 * 16 + v.weekday)]

def decodeDt : List UInt8 → Option Dt
  | [a, b, c, d, e, f, g, h] =>
    match unbcd a, unbcd b, unbcd c, unbcd d, unbcd e, unbcd f, unbcd g with
    | some yy, some mo, some dd, some hh, some mi, some ss, some ms =>
      let v : Dt := ⟨dtYear yy, mo, dd, hh, mi, ss, ms * 10 + h.toNat / 16, h.toNat % 16⟩
      if h.toNat / 16 ≤ 9 ∧ v.valid then some v else none
    | _, _, _, _, _, _, _ => none
  | _ => none

theorem decodeDt_encodeDt (v : Dt) (hv : v.valid) : decodeDt (encodeDt v) = some v := by
  obtain ⟨year, month, day, hour, minute, second, ms, wd⟩ := v
  simp only [Dt.valid, validDate, Bool.and_eq_true, decide_eq_true_eq] at hv
  have hdm : daysInMonth year month ≤ 31 := by unfold daysInMonth; split <;> (try split) <;> omega
  have hlast : (UInt8.ofNat (ms % 10 * 16 + wd)).toNat = ms % 10 * 16 + wd := by
    simp only [UInt8.toNat_ofNat']; omega
  simp only [encodeDt, decodeDt, dtYearDigits]
  rw [unbcd_bcd _ (by split <;> omega), unbcd_bcd _ (by omega), unbcd_bcd _ (by omega),
    unbcd_bcd _ (by omega), unbcd_bcd _ (by omega), unbcd_bcd _ (by omega), unbcd_bcd _ (by omega)]
  simp only [hlast]
  have h1 : (ms % 10 * 16 + wd) / 16 = ms % 10 := by omega
  have h2 : (ms % 10 * 16 + wd) % 16 = wd := by omega
  have h3 : ms / 10 * 10 + ms % 10 = ms := by omega
  have h4 : dtYear (if 2000 ≤ year then year - 2000 else year - 1900) = year := by
    unfold dtYear; split <;> split <;> omega
  simp only [h1, h2, h3, h4, Dt.valid, validDate, Bool.and_eq_true, decide_eq_true_eq]
  rw [ite_eq_left_iff.mpr (fun hn => absurd (by omega) hn)]

theorem decodeDt_canonical (bytes : List UInt8) (v : Dt) (h : decodeDt bytes = some v) :
    encodeDt v = bytes ∧ v.valid := by
  match bytes, h with
  | [a, b, c, d, e, f, g, x], h =>
    simp only [decodeDt] at h
    split at h
    · rename_i yy mo dd hh mi ss ms ha hb hc hd he hf hg
      split at h
      · rename_i hc'
        cases h
        obtain ⟨ea, la⟩ := unbcd_canonical _ _ ha
        obtain ⟨eb, -⟩ := unbcd_canonical _ _ hb
        obtain ⟨ec, -⟩ := unbcd_canonical _ _ hc
        obtain ⟨ed, -⟩ := unbcd_canonical _ _ hd
        obtain ⟨ee, -⟩ := unbcd_canonical _ _ he
        obtain ⟨ef, -⟩ := unbcd_canonical _ _ hf
        obtain ⟨eg, lg⟩ := unbcd_canonical _ _ hg
        refine ⟨?_, hc'.2⟩
        have hx := x.toNat_lt
        have hy : dtYearDigits (dtYear yy) = yy := by
          unfold dtYearDigits dtYear; split <;> split <;> omega
        have hm1 : (ms * 10 + x.toNat / 16) / 10 = ms := by omega
        have hm2 : (ms * 10 + x.toNat / 16) % 10 * 16 + x.toNat % 16 = x.toNat := by omega
        simp only [encodeDt, hy, hm1, hm2, ea, eb, ec, ed, ee, ef, eg, UInt8.ofNat_toNat]
      · cases h
    · cases h

/-! ## DTL: twelve binary bytes -/

/-- A DTL value as TIA Portal defines it: year, month, day, weekday (1 = Sunday to 7),
    hour, minute, second and nanoseconds. -/
structure Dtl where
  year : Nat
  month : Nat
  day : Nat
  weekday : Nat
  hour : Nat
  minute : Nat
  second : Nat
  nanosecond : Nat
  deriving DecidableEq, Repr

/-- Position within a year, for comparing with the end of DTL's range. -/
def Dtl.key (v : Dtl) : Nat :=
  ((((v.month * 32 + v.day) * 24 + v.hour) * 60 + v.minute) * 60 + v.second) * 1000000000 + v.nanosecond

/-- DTL's range in TIA Portal: DTL#1970-01-01-00:00:00.0 to DTL#2262-04-11-23:47:16.854775807. -/
def Dtl.valid (v : Dtl) : Bool :=
  1970 ≤ v.year && v.year ≤ 2262 && validDate v.year v.month v.day && 1 ≤ v.weekday && v.weekday ≤ 7 &&
    v.hour < 24 && v.minute < 60 && v.second < 60 && v.nanosecond < 1000000000 &&
    (v.year < 2262 || v.key ≤ (Dtl.mk 2262 4 11 0 23 47 16 854775807).key)

def encodeDtl (v : Dtl) : List UInt8 :=
  beN 2 v.year ++ [UInt8.ofNat v.month, UInt8.ofNat v.day, UInt8.ofNat v.weekday, UInt8.ofNat v.hour,
    UInt8.ofNat v.minute, UInt8.ofNat v.second] ++ beN 4 v.nanosecond

def decodeDtl : List UInt8 → Option Dtl
  | [y1, y2, mo, d, wd, h, mi, s, n1, n2, n3, n4] =>
    let v : Dtl := ⟨beVal [y1, y2], mo.toNat, d.toNat, wd.toNat, h.toNat, mi.toNat, s.toNat,
      beVal [n1, n2, n3, n4]⟩
    if v.valid then some v else none
  | _ => none

theorem decodeDtl_encodeDtl (v : Dtl) (hv : v.valid) : decodeDtl (encodeDtl v) = some v := by
  obtain ⟨year, month, day, wd, hour, minute, second, ns⟩ := v
  have hv' := hv
  simp only [Dtl.valid, validDate, Bool.and_eq_true, decide_eq_true_eq] at hv'
  have hdm : daysInMonth year month ≤ 31 := by unfold daysInMonth; split <;> (try split) <;> omega
  have hyl : beVal (beN 2 year) = year := by rw [beVal_beN, Nat.mod_eq_of_lt (by omega)]
  have hnl : beVal (beN 4 ns) = ns := by rw [beVal_beN, Nat.mod_eq_of_lt (by omega)]
  have hy : ∃ y1 y2, beN 2 year = [y1, y2] := ⟨_, _, rfl⟩
  have hn : ∃ a b c d, beN 4 ns = [a, b, c, d] := ⟨_, _, _, _, rfl⟩
  obtain ⟨y1, y2, ey⟩ := hy
  obtain ⟨a, b, c, d, en⟩ := hn
  rw [ey] at hyl
  rw [en] at hnl
  simp only [encodeDtl, ey, en, List.cons_append, List.nil_append, decodeDtl, hyl, hnl, UInt8.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega : month < 2 ^ 8), Nat.mod_eq_of_lt (by omega : day < 2 ^ 8),
    Nat.mod_eq_of_lt (by omega : wd < 2 ^ 8), Nat.mod_eq_of_lt (by omega : hour < 2 ^ 8),
    Nat.mod_eq_of_lt (by omega : minute < 2 ^ 8), Nat.mod_eq_of_lt (by omega : second < 2 ^ 8)]
  simp only [hv, ↓reduceIte]

theorem decodeDtl_canonical (bytes : List UInt8) (v : Dtl) (h : decodeDtl bytes = some v) :
    encodeDtl v = bytes ∧ v.valid := by
  match bytes, h with
  | [y1, y2, mo, d, wd, x, mi, s, n1, n2, n3, n4], h =>
    simp only [decodeDtl] at h
    split at h
    · rename_i hv
      cases h
      refine ⟨?_, hv⟩
      have hy := beN_beVal [y1, y2]
      have hn := beN_beVal [n1, n2, n3, n4]
      simp only [List.length_cons, List.length_nil] at hy hn
      simp only [encodeDtl, hy, hn, UInt8.ofNat_toNat, List.cons_append, List.nil_append]
    · cases h

/-! ## S5TIME: a time base and three BCD digits -/

def s5BaseMs : Nat → Nat
  | 0 => 10
  | 1 => 100
  | 2 => 1000
  | _ => 10000

/-- python-snap7's `get_s5time`: the base is bits 12–13 (bits 14–15 are ignored), the count
    three BCD digits; the value in milliseconds. -/
def decodeS5Time : List UInt8 → Option Nat
  | [hi, lo] =>
    if hi.toNat % 16 ≤ 9 ∧ lo.toNat / 16 ≤ 9 ∧ lo.toNat % 16 ≤ 9 then
      some ((hi.toNat % 16 * 100 + lo.toNat / 16 * 10 + lo.toNat % 16) * s5BaseMs (hi.toNat / 16 % 4))
    else none
  | _ => none

/-- `set_s5time`'s base: the finest one whose count fits in three digits. -/
def s5Base (ms : Nat) : Nat :=
  if ms / 10 ≤ 999 then 0 else if ms / 100 ≤ 999 then 1 else if ms / 1000 ≤ 999 then 2 else 3

def encodeS5Time (ms : Nat) : List UInt8 :=
  let count := ms / s5BaseMs (s5Base ms)
  [UInt8.ofNat (s5Base ms * 16 + count / 100), UInt8.ofNat (count / 10 % 10 * 16 + count % 10)]

/-- Encoding rounds down to the chosen base: what reads back is at most one base unit less
    than the value written, for every value `set_s5time` accepts (0 to 2:46:30). -/
theorem s5Base_cases (ms : Nat) (h : ms ≤ 9990000) :
    (s5Base ms = 0 ∧ ms / 10 ≤ 999) ∨ (s5Base ms = 1 ∧ ms / 100 ≤ 999 ∧ 999 < ms / 10) ∨
      (s5Base ms = 2 ∧ ms / 1000 ≤ 999 ∧ 999 < ms / 100) ∨ (s5Base ms = 3 ∧ ms / 10000 ≤ 999 ∧ 999 < ms / 1000) := by
  unfold s5Base
  split
  · omega
  · split
    · omega
    · split <;> omega

theorem decodeS5Time_pair (b c : Nat) (hb : b < 4) (hc : c ≤ 999) :
    decodeS5Time [UInt8.ofNat (b * 16 + c / 100), UInt8.ofNat (c / 10 % 10 * 16 + c % 10)] =
      some (c * s5BaseMs b) := by
  simp only [decodeS5Time, UInt8.toNat_ofNat']
  have e1 : (b * 16 + c / 100) % 2 ^ 8 / 16 % 4 = b := by omega
  have e2 : (b * 16 + c / 100) % 2 ^ 8 % 16 = c / 100 := by omega
  have e3 : (c / 10 % 10 * 16 + c % 10) % 2 ^ 8 / 16 = c / 10 % 10 := by omega
  have e4 : (c / 10 % 10 * 16 + c % 10) % 2 ^ 8 % 16 = c % 10 := by omega
  rw [e1, e2, e3, e4, ite_eq_left_iff.mpr (fun hn => absurd (by omega) hn)]
  congr 2
  omega

theorem decodeS5Time_encodeS5Time (ms : Nat) (h : ms ≤ 9990000) :
    decodeS5Time (encodeS5Time ms) = some (ms / s5BaseMs (s5Base ms) * s5BaseMs (s5Base ms)) ∧
      ms < ms / s5BaseMs (s5Base ms) * s5BaseMs (s5Base ms) + s5BaseMs (s5Base ms) := by
  unfold encodeS5Time
  rcases s5Base_cases ms h with ⟨hb, hc⟩ | ⟨hb, hc⟩ | ⟨hb, hc⟩ | ⟨hb, hc⟩ <;>
  · rw [hb]
    refine ⟨decodeS5Time_pair _ _ (by decide) (by simp only [s5BaseMs]; omega), ?_⟩
    simp only [s5BaseMs]
    omega

/-- Every value read back is written again exactly, in its finest base. -/
theorem decodeS5Time_reencode (bytes : List UInt8) (ms : Nat) (h : decodeS5Time bytes = some ms) :
    decodeS5Time (encodeS5Time ms) = some ms := by
  match bytes, h with
  | [hi, lo], h =>
    simp only [decodeS5Time] at h
    split at h
    · cases h
      have hhi := hi.toNat_lt
      have hb : hi.toNat / 16 % 4 < 4 := Nat.mod_lt _ (by decide)
      generalize hi.toNat / 16 % 4 = base at hb ⊢
      generalize hc : hi.toNat % 16 * 100 + lo.toNat / 16 * 10 + lo.toNat % 16 = count
      have hcount : count ≤ 999 := by omega
      have hmax : count * s5BaseMs base ≤ 9990000 := by
        match base, hb with
        | 0, _ | 1, _ | 2, _ | 3, _ => simp only [s5BaseMs]; omega
      obtain ⟨he, -⟩ := decodeS5Time_encodeS5Time _ hmax
      rw [he]
      congr 1
      rcases s5Base_cases _ hmax with ⟨hs, hq⟩ | ⟨hs, hq⟩ | ⟨hs, hq⟩ | ⟨hs, hq⟩ <;> rw [hs] <;>
        match base, hb with
        | 0, _ | 1, _ | 2, _ | 3, _ => simp only [s5BaseMs] at hq ⊢; omega
    · cases h

/-! ## Values of one to eight bytes -/

def dateMaxDays : Nat := 65378  -- D#2168-12-31, days after 1990-01-01
def todMaxMs : Nat := 86399999
def ltodMaxNs : Nat := 86399999999999
def ldtMaxNs : Nat := 9223372036854775807  -- LDT#2262-04-11-23:47:16.854775807

/-- DATE: days since 1990-01-01, up to D#2168-12-31. -/
def decodeDate : List UInt8 → Option Nat := decodeUnsigned 2 (· ≤ dateMaxDays)
def encodeDate : Nat → List UInt8 := beN 2
/-- TIME_OF_DAY: milliseconds since midnight. -/
def decodeTod : List UInt8 → Option Nat := decodeUnsigned 4 (· ≤ todMaxMs)
def encodeTod : Nat → List UInt8 := beN 4
/-- LTIME_OF_DAY: nanoseconds since midnight. -/
def decodeLtod : List UInt8 → Option Nat := decodeUnsigned 8 (· ≤ ltodMaxNs)
def encodeLtod : Nat → List UInt8 := beN 8
/-- LDT: nanoseconds since 1970-01-01. -/
def decodeLdt : List UInt8 → Option Nat := decodeUnsigned 8 (· ≤ ldtMaxNs)
def encodeLdt : Nat → List UInt8 := beN 8
/-- CHAR: one byte, read as the code point of the same value. -/
def decodeChar : List UInt8 → Option Nat := decodeUnsigned 1 (fun _ => true)
def encodeChar : Nat → List UInt8 := beN 1
/-- WCHAR: one UTF-16 code unit that is not a surrogate. -/
def decodeWChar : List UInt8 → Option Nat := decodeUnsigned 2 (fun c => c < 0xD800 || 0xDFFF < c)
def encodeWChar : Nat → List UInt8 := beN 2
/-- TIME: signed milliseconds. -/
def decodeTime : List UInt8 → Option Int := decodeSigned 4
def encodeTime : Int → List UInt8 := encodeSigned 4
/-- LTIME: signed nanoseconds. -/
def decodeLTime : List UInt8 → Option Int := decodeSigned 8
def encodeLTime : Int → List UInt8 := encodeSigned 8

theorem decodeDate_encodeDate (d : Nat) (h : d ≤ dateMaxDays) : decodeDate (encodeDate d) = some d :=
  decodeUnsigned_beN 2 _ d (by unfold dateMaxDays at h; omega) (by simpa using h)
theorem decodeDate_canonical (b : List UInt8) (d : Nat) (h : decodeDate b = some d) :
    encodeDate d = b ∧ d ≤ dateMaxDays := by
  obtain ⟨e, ok, -⟩ := decodeUnsigned_canonical _ _ _ _ h; exact ⟨e, by simpa using ok⟩
theorem decodeTod_encodeTod (ms : Nat) (h : ms ≤ todMaxMs) : decodeTod (encodeTod ms) = some ms :=
  decodeUnsigned_beN 4 _ ms (by unfold todMaxMs at h; omega) (by simpa using h)
theorem decodeTod_canonical (b : List UInt8) (ms : Nat) (h : decodeTod b = some ms) :
    encodeTod ms = b ∧ ms ≤ todMaxMs := by
  obtain ⟨e, ok, -⟩ := decodeUnsigned_canonical _ _ _ _ h; exact ⟨e, by simpa using ok⟩
theorem decodeLtod_encodeLtod (ns : Nat) (h : ns ≤ ltodMaxNs) : decodeLtod (encodeLtod ns) = some ns :=
  decodeUnsigned_beN 8 _ ns (by unfold ltodMaxNs at h; omega) (by simpa using h)
theorem decodeLtod_canonical (b : List UInt8) (ns : Nat) (h : decodeLtod b = some ns) :
    encodeLtod ns = b ∧ ns ≤ ltodMaxNs := by
  obtain ⟨e, ok, -⟩ := decodeUnsigned_canonical _ _ _ _ h; exact ⟨e, by simpa using ok⟩
theorem decodeLdt_encodeLdt (ns : Nat) (h : ns ≤ ldtMaxNs) : decodeLdt (encodeLdt ns) = some ns :=
  decodeUnsigned_beN 8 _ ns (by unfold ldtMaxNs at h; omega) (by simpa using h)
theorem decodeLdt_canonical (b : List UInt8) (ns : Nat) (h : decodeLdt b = some ns) :
    encodeLdt ns = b ∧ ns ≤ ldtMaxNs := by
  obtain ⟨e, ok, -⟩ := decodeUnsigned_canonical _ _ _ _ h; exact ⟨e, by simpa using ok⟩
theorem decodeChar_encodeChar (c : Nat) (h : c < 256) : decodeChar (encodeChar c) = some c :=
  decodeUnsigned_beN 1 _ c (by simpa using h) rfl
theorem decodeChar_canonical (b : List UInt8) (c : Nat) (h : decodeChar b = some c) :
    encodeChar c = b ∧ c < 256 := by
  obtain ⟨e, -, lt⟩ := decodeUnsigned_canonical _ _ _ _ h; exact ⟨e, by simpa using lt⟩
theorem decodeWChar_encodeWChar (c : Nat) (h : c < 0x10000) (hs : c < 0xD800 ∨ 0xDFFF < c) :
    decodeWChar (encodeWChar c) = some c :=
  decodeUnsigned_beN 2 _ c (by simpa using h) (by simp; omega)
theorem decodeWChar_canonical (b : List UInt8) (c : Nat) (h : decodeWChar b = some c) :
    encodeWChar c = b ∧ c < 0x10000 ∧ (c < 0xD800 ∨ 0xDFFF < c) := by
  obtain ⟨e, ok, lt⟩ := decodeUnsigned_canonical _ _ _ _ h
  exact ⟨e, by simpa using lt, by simpa using ok⟩
theorem decodeTime_encodeTime (ms : Int) (h1 : -2147483648 ≤ ms) (h2 : ms ≤ 2147483647) :
    decodeTime (encodeTime ms) = some ms :=
  decodeSigned_encodeSigned 4 ms (by simp; omega) (by simp; omega)
theorem decodeTime_canonical (b : List UInt8) (ms : Int) (h : decodeTime b = some ms) :
    encodeTime ms = b ∧ -2147483648 ≤ ms ∧ ms ≤ 2147483647 := by
  obtain ⟨e, l, u⟩ := decodeSigned_canonical _ _ _ h; simp at l u; exact ⟨e, by omega, by omega⟩
theorem decodeLTime_encodeLTime (ns : Int) (h1 : -9223372036854775808 ≤ ns) (h2 : ns ≤ 9223372036854775807) :
    decodeLTime (encodeLTime ns) = some ns :=
  decodeSigned_encodeSigned 8 ns (by simp; omega) (by simp; omega)
theorem decodeLTime_canonical (b : List UInt8) (ns : Int) (h : decodeLTime b = some ns) :
    encodeLTime ns = b ∧ -9223372036854775808 ≤ ns ∧ ns ≤ 9223372036854775807 := by
  obtain ⟨e, l, u⟩ := decodeSigned_canonical _ _ _ h; simp at l u; exact ⟨e, by omega, by omega⟩

end LeanS7.DateTime
