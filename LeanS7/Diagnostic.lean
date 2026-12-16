import LeanS7.Management
import LeanS7.Partner

/-!
# Diagnostic buffer (SZL 0x00A0)

The records of an SZL 0x00A0 reply, as python-snap7's `read_diagnostic_buffer()` decodes
them after gijzelaerr/python-snap7#1041. Siemens documents each 20-byte record as the
event ID (one word), the event information (five words) and the DATE_AND_TIME time stamp
(four words): "SZL-ID W#16#xyA0 - Diagnosepuffer (S7-300, S7-400)", STEP 7 V20
documentation. The time stamp is kept as its eight bytes; its BCD fields are the clock
codec's concern.
-/

namespace LeanS7.Diagnostic

open LeanS7.Partner (be16 val16 be16_val16 val16_lt val16_be16_mod)

/-- One diagnostic buffer entry. -/
structure Entry where
  eventId : Nat
  info : List UInt8
  timestamp : List UInt8
  deriving DecidableEq, Repr

/-- The size of one record on the wire. -/
def recordSize : Nat := 20

/-- An entry that has a record: a 16-bit event ID, ten bytes of information and an
    eight-byte time stamp. -/
def Entry.WellFormed (e : Entry) : Prop :=
  e.eventId < 65536 ∧ e.info.length = 10 ∧ e.timestamp.length = 8

def encodeEntry (e : Entry) : List UInt8 := be16 e.eventId ++ e.info ++ e.timestamp

def encodeEntries : List Entry → List UInt8
  | [] => []
  | e :: es => encodeEntry e ++ encodeEntries es

/-- The records, 20 bytes each; `none` when the bytes are not a whole number of records. -/
def decodeEntries : List UInt8 → Option (List Entry)
  | [] => some []
  | b0 :: b1 :: i0 :: i1 :: i2 :: i3 :: i4 :: i5 :: i6 :: i7 :: i8 :: i9 ::
      t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: t6 :: t7 :: rest =>
    (decodeEntries rest).map fun es =>
      { eventId := val16 b0 b1, info := [i0, i1, i2, i3, i4, i5, i6, i7, i8, i9],
        timestamp := [t0, t1, t2, t3, t4, t5, t6, t7] } :: es
  | _ => none

theorem encodeEntry_length (e : Entry) (h : e.WellFormed) :
    (encodeEntry e).length = recordSize := by
  rcases h with ⟨_, hi, ht⟩
  simp [encodeEntry, be16, hi, ht, recordSize]

theorem encodeEntries_length (es : List Entry) (h : ∀ e ∈ es, e.WellFormed) :
    (encodeEntries es).length = recordSize * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [encodeEntries, List.length_append, List.length_cons]
    rw [encodeEntry_length e (h e (by simp)), ih (fun x hx => h x (by simp [hx]))]
    simp [recordSize]; omega

/-- Every well-formed list of entries reads back from its records. -/
theorem decodeEntries_encodeEntries (es : List Entry) (h : ∀ e ∈ es, e.WellFormed) :
    decodeEntries (encodeEntries es) = some es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨eventId, info, timestamp⟩
    rcases h ⟨eventId, info, timestamp⟩ (by simp) with ⟨hid, hi, ht⟩
    have hrest := ih (fun x hx => h x (by simp [hx]))
    match info, timestamp, hi, ht with
    | [i0, i1, i2, i3, i4, i5, i6, i7, i8, i9], [t0, t1, t2, t3, t4, t5, t6, t7], _, _ =>
      simp only [encodeEntries, encodeEntry, be16, List.cons_append, List.nil_append]
      rw [decodeEntries, hrest]
      simp only [Option.map_some, val16_be16_mod, Nat.mod_eq_of_lt hid]

/-- Every accepted record list is exactly the encoding of the entries it returns, and
    each entry is well-formed: the decoder is strict and canonical. -/
theorem decodeEntries_canonical (data : List UInt8) (es : List Entry)
    (h : decodeEntries data = some es) :
    encodeEntries es = data ∧ ∀ e ∈ es, e.WellFormed := by
  induction data using decodeEntries.induct generalizing es with
  | case1 => simp [decodeEntries] at h; subst h; simp [encodeEntries]
  | case2 b0 b1 i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 t0 t1 t2 t3 t4 t5 t6 t7 rest ih =>
    rw [decodeEntries] at h
    cases hr : decodeEntries rest with
    | none => rw [hr] at h; cases h
    | some tail =>
      rw [hr] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨henc, hwf⟩ := ih tail hr
      refine ⟨?_, ?_⟩
      · simp [encodeEntries, encodeEntry, be16_val16, henc]
      · intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | he
        · exact ⟨val16_lt b0 b1, rfl, rfl⟩
        · exact hwf e he
  | case3 data hnil hcons =>
    cases data with
    | nil => exact absurd rfl hnil
    | cons => simp [decodeEntries] at h

/-- python-snap7's `diagnostic_buffer_records` and `_parse_diagnostic_buffer` on a
    decoded SZL: an `xyA0` partial list of 20-byte records. Unlike python-snap7, which
    ignores bytes after the announced records, the SZL decoder has already required the
    exact extent (`validateSzlData`). -/
def parseDiagnosticBuffer (szl : S7.Szl) : Except DecodeError (List Entry) := do
  S7.validateSzlData szl
  if szl.id.toNat % 256 != 0xA0 then
    throw (.invalidField 0 s!"expected an SZL xyA0 diagnostic buffer, got {szl.id}")
  if szl.recordLength.toNat != recordSize then
    throw (.invalidField 0 s!"diagnostic buffer records are 20 bytes, got {szl.recordLength}")
  match decodeEntries szl.data.toList with
  | some es => pure es
  | none => throw (.invalidField 4 "diagnostic buffer data is not a whole number of records")

/-- An accepted diagnostic buffer holds exactly its announced number of 20-byte records,
    and its data is exactly the encoding of the entries returned. -/
theorem parseDiagnosticBuffer_spec (szl : S7.Szl) (es : List Entry)
    (h : parseDiagnosticBuffer szl = .ok es) :
    szl.recordLength.toNat = recordSize ∧ es.length = szl.recordCount.toNat ∧
      encodeEntries es = szl.data.toList ∧ ∀ e ∈ es, e.WellFormed := by
  unfold parseDiagnosticBuffer at h
  cases hv : S7.validateSzlData szl with
  | error e => rw [hv] at h; cases h
  | ok u =>
    have hext := S7.validateSzlData_extent szl (by cases u; exact hv)
    rw [hv] at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i _ hlen
        cases hd : decodeEntries szl.data.toList with
        | none => rw [hd] at h; cases h
        | some found =>
          rw [hd] at h
          cases h
          obtain ⟨henc, hwf⟩ := decodeEntries_canonical _ _ hd
          have hrec : szl.recordLength.toNat = recordSize := by simpa using hlen
          refine ⟨hrec, ?_, henc, hwf⟩
          have hl := encodeEntries_length es hwf
          rw [henc, byteArray_toList_data, Array.length_toList, ByteArray.size_data, hext, hrec] at hl
          simp [recordSize] at hl ⊢
          exact (Nat.eq_of_mul_eq_mul_left (by decide) hl).symm

end LeanS7.Diagnostic
