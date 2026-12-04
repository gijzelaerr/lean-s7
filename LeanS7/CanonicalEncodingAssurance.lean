import LeanS7.CanonicalResponseAssurance
import LeanS7.Protocol
import LeanS7.Value
import LeanS7.Management
import LeanS7.Advanced
import LeanS7.UserDataDecoderAssurance

/-! Canonical encoding: for every byte string a decoder accepts, re-encoding the
decoded value gives back exactly the same bytes, so no two different inputs decode
to the same value.

The per-layer canonical-form theorems (`TPKT.decode_canonical`,
`COTP.decodeData_canonical`, `S7.decodeJob_canonical`, ... and the module
`CanonicalResponseAssurance`) state what re-encoding an accepted input gives. Several
decoders deliberately ignore some input bytes, so for them re-encoding gives the
input with those bytes normalised. This module adds:

* exact characterisations of the *canonical subset* of each lenient header decoder:
  re-encoding reproduces the input if and only if a stated predicate on the ignored
  bytes holds (`..._iff`), and the injectivity that follows (`..._injective`);
* injectivity corollaries of the strict decoders (COTP data, connection confirm,
  disconnect request and TLV parameters);
* field-level canonicity of the integer value codecs (`Value.get…_canonical`);
* exact characterisations of further response decoders (`decodeEndUpload`,
  `decodeRequestDownloadAck`, `decodeUploadFragment`, `decodeSzlFirst`,
  `decodeSzl`, `decodePlcControl`);
* the PDU type of the `validateResponse` context decoders (`…_ackData`) and the
  injectivity of those whose result determines the sections (`decodeDbWrite_injective`
  and others);
* concrete witnesses (`…_not_injective`) of two distinct accepted inputs that decode
  to the same value, one for each decoder that accepts non-canonical input.

The decoders stay lenient where real controllers may send the non-canonical forms.
The one exception, the PDU type of error-free job responses, was tightened to
ACK_DATA because every real source examined sends exactly that
(`reports/response-pdu-type-2026-12-04.md`). -/

namespace LeanS7

/-! ## Byte-level helpers -/

/-- Replacing a prefix of an input reproduces the input exactly when the prefix
    already held the replacement. -/
theorem ByteArray.append_extract_eq_iff (data pre : ByteArray) (k : Nat)
    (hk : pre.size = k) (hle : k ≤ data.size) :
    pre ++ data.extract k data.size = data ↔ data.extract 0 k = pre := by
  constructor
  · intro h
    have := congrArg (fun b => b.extract 0 k) h
    rw [← this]
    exact ByteArray.extract_append_eq_left hk.symm
  · intro h
    rw [← h, ByteArray.extract_append_extract_of_le data (Nat.zero_le _) hle,
      ByteArray.extract_zero_size]

/-- The big-endian double word of two words is their concatenation. -/
theorem uint32BE_ofWords (high low : UInt16) :
    uint32BE (UInt32.ofNat (high.toNat * 65536 + low.toNat)) = uint16BE high ++ uint16BE low := by
  have hh := high.toNat_lt
  have hl := low.toNat_lt
  apply ByteArray.ext
  simp only [uint32BE, uint16BE, ByteArray.data_append, UInt32.toNat_ofNat']
  simp only [List.append_toArray, List.cons_append, List.nil_append, Array.mk.injEq,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
    simp only [UInt8.toNat_ofNat'] <;> omega

/-- The big-endian quad word of two double words is their concatenation. -/
theorem uint64BE_ofDoubleWords (high low : UInt32) :
    uint64BE (UInt64.ofNat (high.toNat * 4294967296 + low.toNat)) =
      uint32BE high ++ uint32BE low := by
  have hh := high.toNat_lt
  have hl := low.toNat_lt
  apply ByteArray.ext
  simp only [uint64BE, uint32BE, ByteArray.data_append, UInt64.toNat_ofNat']
  simp only [List.append_toArray, List.cons_append, List.nil_append, Array.mk.injEq,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
    simp only [UInt8.toNat_ofNat'] <;> omega

/-- A successful big-endian word read covers exactly the two input bytes that encode it. -/
theorem Cursor.readUInt16BE_bytes (cursor next : Cursor) (value : UInt16)
    (h : cursor.readUInt16BE = .ok (value, next)) :
    cursor.offset + 2 ≤ cursor.data.size ∧
      cursor.data.extract cursor.offset (cursor.offset + 2) = uint16BE value ∧
      next = { cursor with offset := cursor.offset + 2 } := by
  obtain ⟨hl, hv, hn⟩ := Cursor.readUInt16BE_value _ _ _ h
  exact ⟨hl, by rw [hv, ByteArray.extract_two_uint16BE _ _ hl], hn⟩

/-- A successful big-endian double-word read covers exactly the four input bytes
    that encode it. -/
theorem Cursor.readUInt32BE_bytes (cursor next : Cursor) (value : UInt32)
    (h : cursor.readUInt32BE = .ok (value, next)) :
    cursor.offset + 4 ≤ cursor.data.size ∧
      cursor.data.extract cursor.offset (cursor.offset + 4) = uint32BE value ∧
      next = { cursor with offset := cursor.offset + 4 } := by
  simp only [Cursor.readUInt32BE, bind, Except.bind, pure, Except.pure] at h
  split at h
  · contradiction
  rename_i x₁ r₁ e₁
  split at h
  · contradiction
  rename_i x₂ r₂ e₂
  injection h with h
  injection h with hv hn
  obtain ⟨l₁, d₁, n₁⟩ := Cursor.readUInt16BE_bytes _ _ _ e₁
  rw [n₁] at e₂
  obtain ⟨l₂, d₂, n₂⟩ := Cursor.readUInt16BE_bytes _ _ _ e₂
  simp only at l₂ d₂ n₂
  refine ⟨by omega, ?_, by rw [← hn, n₂]⟩
  rw [← hv, uint32BE_ofWords, ← d₁, ← d₂,
    ByteArray.extract_append_extract_of_le _ (by omega) (by omega)]

/-- A successful big-endian quad-word read covers exactly the eight input bytes
    that encode it. -/
theorem Cursor.readUInt64BE_bytes (cursor next : Cursor) (value : UInt64)
    (h : cursor.readUInt64BE = .ok (value, next)) :
    cursor.offset + 8 ≤ cursor.data.size ∧
      cursor.data.extract cursor.offset (cursor.offset + 8) = uint64BE value ∧
      next = { cursor with offset := cursor.offset + 8 } := by
  simp only [Cursor.readUInt64BE, bind, Except.bind, pure, Except.pure] at h
  split at h
  · contradiction
  rename_i x₁ r₁ e₁
  split at h
  · contradiction
  rename_i x₂ r₂ e₂
  injection h with h
  injection h with hv hn
  obtain ⟨l₁, d₁, n₁⟩ := Cursor.readUInt32BE_bytes _ _ _ e₁
  rw [n₁] at e₂
  obtain ⟨l₂, d₂, n₂⟩ := Cursor.readUInt32BE_bytes _ _ _ e₂
  simp only at l₂ d₂ n₂
  refine ⟨by omega, ?_, by rw [← hn, n₂]⟩
  rw [← hv, uint64BE_ofDoubleWords, ← d₁, ← d₂,
    ByteArray.extract_append_extract_of_le _ (by omega) (by omega)]

/-- Splicing two replacement ranges into an input reproduces it exactly when the
    ranges already held the replacements. -/
theorem ByteArray.splice_eq_iff (data first second : ByteArray)
    (hfirst : first.size = 2) (hsecond : second.size = 4) (hle : 11 ≤ data.size) :
    first ++ data.extract 2 7 ++ second ++ data.extract 11 data.size = data ↔
      data.extract 0 2 = first ∧ data.extract 7 11 = second := by
  have hmid : (data.extract 2 7).size = 5 := by rw [ByteArray.size_extract]; omega
  constructor
  · intro h
    simp only [ByteArray.append_assoc] at h
    constructor
    · have := congrArg (fun b => b.extract 0 2) h
      rw [← this]
      exact ByteArray.extract_append_eq_left hfirst.symm
    · have := congrArg (fun b => b.extract 7 11) h
      rw [← this]
      have h1 := ByteArray.extract_append_size_add (a := first)
        (b := data.extract 2 7 ++ (second ++ data.extract 11 data.size)) (i := 5) (j := 9)
      rw [hfirst] at h1
      rw [h1]
      have h2 := ByteArray.extract_append_size_add (a := data.extract 2 7)
        (b := second ++ data.extract 11 data.size) (i := 0) (j := 4)
      rw [hmid] at h2
      rw [h2]
      exact ByteArray.extract_append_eq_left hsecond.symm
  · rintro ⟨h1, h2⟩
    rw [← h1, ← h2, ByteArray.extract_append_extract_of_le data (by omega) (by omega),
      ByteArray.extract_append_extract_of_le data (by omega) (by omega),
      ByteArray.extract_append_extract_of_le data (by omega) (by omega),
      ByteArray.extract_zero_size]

/-! ## Value codecs

The integer getters read a fixed-width big-endian field inside a larger buffer. Each
is canonical: the field bytes are exactly the `put…` encoding of the decoded value,
so two buffers that decode to the same value agree on the whole field. -/

namespace Value

private theorem get_ok {α : Type} (read : Except DecodeError (α × Cursor)) (v : α)
    (h : (do let (value, _) ← Except.mapError Error.decode read; return value :
      Except Error α) = .ok v) :
    ∃ next, read = .ok (v, next) := by
  cases read with
  | error e => simp [Except.mapError, bind, Except.bind] at h
  | ok r =>
    simp only [Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    exact ⟨r.2, by rw [← h]⟩

/-- Canonical encoding of an unsigned byte field. -/
theorem getUInt8_canonical (data : ByteArray) (offset : Nat) (value : UInt8)
    (h : getUInt8 data offset = .ok value) :
    offset + 1 ≤ data.size ∧ data.extract offset (offset + 1) = putUInt8 value := by
  obtain ⟨next, hr⟩ := get_ok _ _ h
  obtain ⟨hlt, hv, _⟩ := Cursor.readUInt8_value _ _ _ hr
  have hlt' : offset < data.size := hlt
  have hv' : data[offset] = value := hv
  exact ⟨hlt', by rw [ByteArray.extract_one _ _ hlt', hv']; rfl⟩

/-- Canonical encoding of a big-endian word field. -/
theorem getUInt16_canonical (data : ByteArray) (offset : Nat) (value : UInt16)
    (h : getUInt16 data offset = .ok value) :
    offset + 2 ≤ data.size ∧ data.extract offset (offset + 2) = putUInt16 value := by
  obtain ⟨next, hr⟩ := get_ok _ _ h
  obtain ⟨hl, hb, _⟩ := Cursor.readUInt16BE_bytes _ _ _ hr
  exact ⟨hl, hb⟩

/-- Canonical encoding of a big-endian double-word field. -/
theorem getUInt32_canonical (data : ByteArray) (offset : Nat) (value : UInt32)
    (h : getUInt32 data offset = .ok value) :
    offset + 4 ≤ data.size ∧ data.extract offset (offset + 4) = putUInt32 value := by
  obtain ⟨next, hr⟩ := get_ok _ _ h
  obtain ⟨hl, hb, _⟩ := Cursor.readUInt32BE_bytes _ _ _ hr
  exact ⟨hl, hb⟩

/-- Canonical encoding of a big-endian quad-word field. -/
theorem getUInt64_canonical (data : ByteArray) (offset : Nat) (value : UInt64)
    (h : getUInt64 data offset = .ok value) :
    offset + 8 ≤ data.size ∧ data.extract offset (offset + 8) = putUInt64 value := by
  obtain ⟨next, hr⟩ := get_ok _ _ h
  obtain ⟨hl, hb, _⟩ := Cursor.readUInt64BE_bytes _ _ _ hr
  exact ⟨hl, hb⟩

/-- Canonical encoding of a signed byte field (SINT). -/
theorem getInt8_canonical (data : ByteArray) (offset : Nat) (value : Int8)
    (h : getInt8 data offset = .ok value) :
    offset + 1 ≤ data.size ∧ data.extract offset (offset + 1) = putInt8 value := by
  unfold getInt8 at h
  cases hu : getUInt8 data offset with
  | error e => rw [hu] at h; contradiction
  | ok u =>
    rw [hu] at h
    injection h with h
    subst h
    exact getUInt8_canonical _ _ _ hu

/-- Canonical encoding of a signed word field (INT). -/
theorem getInt16_canonical (data : ByteArray) (offset : Nat) (value : Int16)
    (h : getInt16 data offset = .ok value) :
    offset + 2 ≤ data.size ∧ data.extract offset (offset + 2) = putInt16 value := by
  unfold getInt16 at h
  cases hu : getUInt16 data offset with
  | error e => rw [hu] at h; contradiction
  | ok u =>
    rw [hu] at h
    injection h with h
    subst h
    exact getUInt16_canonical _ _ _ hu

/-- Canonical encoding of a signed double-word field (DINT). -/
theorem getInt32_canonical (data : ByteArray) (offset : Nat) (value : Int32)
    (h : getInt32 data offset = .ok value) :
    offset + 4 ≤ data.size ∧ data.extract offset (offset + 4) = putInt32 value := by
  unfold getInt32 at h
  cases hu : getUInt32 data offset with
  | error e => rw [hu] at h; contradiction
  | ok u =>
    rw [hu] at h
    injection h with h
    subst h
    exact getUInt32_canonical _ _ _ hu

/-- Canonical encoding of a signed quad-word field (LINT). -/
theorem getInt64_canonical (data : ByteArray) (offset : Nat) (value : Int64)
    (h : getInt64 data offset = .ok value) :
    offset + 8 ≤ data.size ∧ data.extract offset (offset + 8) = putInt64 value := by
  unfold getInt64 at h
  cases hu : getUInt64 data offset with
  | error e => rw [hu] at h; contradiction
  | ok u =>
    rw [hu] at h
    injection h with h
    subst h
    exact getUInt64_canonical _ _ _ hu

/-- REAL at the bit level: the field is the big-endian encoding of the bits the
    decoded float was built from. Whether `putReal` reproduces those bits depends on
    `Float32.toBits (Float32.ofBits b) = b`, which core Lean leaves opaque, so
    canonicity of `putReal` itself (for NaN payloads in particular) is not claimed. -/
theorem getReal_canonical_bits (data : ByteArray) (offset : Nat) (value : Float32)
    (h : getReal data offset = .ok value) :
    ∃ bits : UInt32, value = Float32.ofBits bits ∧ offset + 4 ≤ data.size ∧
      data.extract offset (offset + 4) = putUInt32 bits := by
  unfold getReal at h
  cases hu : getUInt32 data offset with
  | error e => rw [hu] at h; contradiction
  | ok u =>
    rw [hu] at h
    injection h with h
    exact ⟨u, h.symm, getUInt32_canonical _ _ _ hu⟩

/-- LREAL at the bit level; see `getReal_canonical_bits`. -/
theorem getLReal_canonical_bits (data : ByteArray) (offset : Nat) (value : Float)
    (h : getLReal data offset = .ok value) :
    ∃ bits : UInt64, value = Float.ofBits bits ∧ offset + 8 ≤ data.size ∧
      data.extract offset (offset + 8) = putUInt64 bits := by
  unfold getLReal at h
  cases hu : getUInt64 data offset with
  | error e => rw [hu] at h; contradiction
  | ok u =>
    rw [hu] at h
    injection h with h
    exact ⟨u, h.symm, getUInt64_canonical _ _ _ hu⟩

/-- Canonical subset of STRING: re-encoding with the capacity from the header
    reproduces the whole field exactly when the unused capacity holds zeros. -/
theorem decodeString_canonical_iff (data : ByteArray) (offset : Nat) (value : String)
    (h : decodeString data offset = .ok value) :
    ∃ maximum current : Nat, current ≤ maximum ∧ offset + 2 + maximum ≤ data.size ∧
      (encodeString maximum value = .ok (data.extract offset (offset + 2 + maximum)) ↔
        data.extract (offset + 2 + current) (offset + 2 + maximum) =
          ByteArray.mk (Array.replicate (maximum - current) 0)) := by
  obtain ⟨maximum, current, hle, hfits, henc⟩ := decodeString_canonical data offset value h
  refine ⟨maximum, current, hle, hfits, ?_⟩
  rw [henc, Except.ok.injEq, show data.extract offset (offset + 2 + maximum) =
      data.extract offset (offset + 2 + current) ++
        data.extract (offset + 2 + current) (offset + 2 + maximum) from
    (ByteArray.extract_append_extract_of_le data (by omega) (by omega)).symm,
    ByteArray.append_right_inj]
  exact eq_comm

/-- Canonical subset of WSTRING: re-encoding with the capacity from the header
    reproduces the whole field exactly when the unused capacity holds zeros. -/
theorem decodeWString_canonical_iff (data : ByteArray) (offset : Nat) (value : String)
    (h : decodeWString data offset = .ok value) :
    ∃ maximum current : Nat, current ≤ maximum ∧ offset + 4 + 2 * maximum ≤ data.size ∧
      (encodeWString maximum value = .ok (data.extract offset (offset + 4 + 2 * maximum)) ↔
        data.extract (offset + 4 + 2 * current) (offset + 4 + 2 * maximum) =
          ByteArray.mk (Array.replicate ((maximum - current) * 2) 0)) := by
  obtain ⟨maximum, current, hle, hfits, henc⟩ := decodeWString_canonical data offset value h
  refine ⟨maximum, current, hle, hfits, ?_⟩
  rw [henc, Except.ok.injEq, show data.extract offset (offset + 4 + 2 * maximum) =
      data.extract offset (offset + 4 + 2 * current) ++
        data.extract (offset + 4 + 2 * current) (offset + 4 + 2 * maximum) from
    (ByteArray.extract_append_extract_of_le data (by omega) (by omega)).symm,
    ByteArray.append_right_inj]
  exact eq_comm

end Value

/-! ## Canonical subsets of the lenient header decoders

Each lenient decoder ignores a fixed set of bytes. Re-encoding an accepted input
reproduces it exactly when those bytes already hold what the encoder writes; the
predicate names the bytes. The decoders check the other bytes in the predicate (the
TPKT version, the S7 protocol ID and PDU type), so for accepted inputs only the
reserved bytes are a real condition. -/

namespace TPKT

/-- An accepted frame is canonical exactly when its first two bytes are the version
    and a zero reserved byte. -/
theorem decode_canonical_iff (data : ByteArray) (frame : Frame) (h : decode data = .ok frame) :
    encode frame = .ok data ↔ data.extract 0 2 = bytes #[version, 0] := by
  obtain ⟨_, _, hmin, _⟩ := decode_layout data frame h
  rw [decode_canonical data frame h, Except.ok.injEq]
  exact ByteArray.append_extract_eq_iff data _ 2 rfl (by simp only [minFrameSize] at hmin; omega)

/-- Two canonical frames that decode to the same value are the same bytes. -/
theorem decode_injective (a b : ByteArray) (frame : Frame)
    (ha : decode a = .ok frame) (hb : decode b = .ok frame)
    (ca : a.extract 0 2 = bytes #[version, 0]) (cb : b.extract 0 2 = bytes #[version, 0]) :
    a = b := by
  have ea := (decode_canonical_iff a frame ha).mpr ca
  rw [(decode_canonical_iff b frame hb).mpr cb] at ea
  injection ea with e
  exact e.symm

end TPKT

namespace S7

/-- An accepted job is canonical exactly when its first four bytes are the protocol
    ID, the job type and a zero reserved word. -/
theorem decodeJob_canonical_iff (pdu : ByteArray) (job : Job) (h : decodeJob pdu = .ok job) :
    encodeJob job = .ok pdu ↔ pdu.extract 0 4 = bytes #[protocolId, jobType, 0, 0] := by
  have hc := decodeJob_canonical pdu job h
  have hs := encodedJob_size _ _ hc
  simp only [ByteArray.size_append, bytes_size, List.size_toArray, List.length_cons,
    List.length_nil, ByteArray.size_extract, jobHeaderSize] at hs
  rw [hc, Except.ok.injEq]
  exact ByteArray.append_extract_eq_iff pdu _ 4 rfl (by omega)

/-- Two canonical jobs that decode to the same value are the same bytes. -/
theorem decodeJob_injective (a b : ByteArray) (job : Job)
    (ha : decodeJob a = .ok job) (hb : decodeJob b = .ok job)
    (ca : a.extract 0 4 = bytes #[protocolId, jobType, 0, 0])
    (cb : b.extract 0 4 = bytes #[protocolId, jobType, 0, 0]) : a = b := by
  have ea := (decodeJob_canonical_iff a job ha).mpr ca
  rw [(decodeJob_canonical_iff b job hb).mpr cb] at ea
  injection ea with e
  exact e.symm

/-- An accepted ACK or ACK_DATA response is canonical exactly when its first four
    bytes are the protocol ID, its PDU type and a zero reserved word. -/
theorem decodeResponse_canonical_iff (pdu : ByteArray) (response : Response)
    (h : decodeResponse pdu = .ok response) :
    encodeResponse response = .ok pdu ↔
      pdu.extract 0 4 = bytes #[protocolId, response.pduType, 0, 0] := by
  have hc := decodeResponse_canonical pdu response h
  have hs := encodedResponse_size _ _ hc
  simp only [ByteArray.size_append, bytes_size, List.size_toArray, List.length_cons,
    List.length_nil, ByteArray.size_extract, responseHeaderSize] at hs
  rw [hc, Except.ok.injEq]
  exact ByteArray.append_extract_eq_iff pdu _ 4 rfl (by omega)

/-- Two canonical responses that decode to the same value are the same bytes. -/
theorem decodeResponse_injective (a b : ByteArray) (response : Response)
    (ha : decodeResponse a = .ok response) (hb : decodeResponse b = .ok response)
    (ca : a.extract 0 4 = bytes #[protocolId, response.pduType, 0, 0])
    (cb : b.extract 0 4 = bytes #[protocolId, response.pduType, 0, 0]) : a = b := by
  have ea := (decodeResponse_canonical_iff a response ha).mpr ca
  rw [(decodeResponse_canonical_iff b response hb).mpr cb] at ea
  injection ea with e
  exact e.symm

/-- An accepted USER_DATA response is canonical exactly when its reserved word
    (offsets 2–3) is zero. -/
theorem decodeUserDataResponse_canonical_iff (expectedReference : UInt16)
    (expectedGroup expectedSubfunction : UInt8) (pdu : ByteArray) (response : UserDataResponse)
    (h : decodeUserDataResponse expectedReference expectedGroup expectedSubfunction pdu =
      .ok response) :
    encodeUserDataResponse response = pdu ↔ pdu.extract 2 4 = bytes #[0, 0] := by
  have hc := decodeUserDataResponse_canonical _ _ _ pdu response h
  have hs := congrArg ByteArray.size hc
  simp only [encodeUserDataResponse, ByteArray.size_append, bytes_size, List.size_toArray,
    List.length_cons, List.length_nil, uint16BE_size, ByteArray.size_extract] at hs
  rw [hc, ByteArray.append_extract_eq_iff pdu _ 4 (by
      rw [ByteArray.size_append, ByteArray.size_extract]; simp; omega) (by omega),
    ← ByteArray.extract_append_extract_of_le pdu (j := 2) (by omega) (by omega),
    ByteArray.append_right_inj]

/-- An accepted clock payload is canonical exactly when its first two bytes are the
    `00 19` that `encodePlcDateTime` writes. -/
theorem decodePlcDateTime_canonical_iff (payload : ByteArray) (value : PlcDateTime)
    (h : decodePlcDateTime payload = .ok value) :
    encodePlcDateTime value = .ok payload ↔ payload.extract 0 2 = bytes #[0, 0x19] := by
  have hc := decodePlcDateTime_canonical payload value h
  have hsize : payload.size = 10 := by
    simp only [decodePlcDateTime] at h
    split at h
    · contradiction
    · rename_i hs; simpa using hs
  rw [hc, Except.ok.injEq, show (10 : Nat) = payload.size from hsize.symm]
  exact ByteArray.append_extract_eq_iff payload _ 2 rfl (by omega)

/-- An accepted setup-communication acknowledgement carries the canonical
    `SetupCommunication.parameters` of the decoded result exactly when its
    parameter byte 1 is zero. The data section is never read, so it is
    unconstrained either way. -/
theorem decodeSetupCommunication_canonical_iff (reference : UInt16) (response : Response)
    (result : SetupCommunication)
    (h : decodeSetupCommunication reference response = .ok result) :
    result.parameters = response.parameters ↔
      response.parameters.extract 0 2 = bytes #[setupCommunicationFunction, 0] := by
  obtain ⟨_, _, _, hsize, _, hparams⟩ := decodeSetupCommunication_canonical _ _ _ h
  rw [← hparams, show (8 : Nat) = response.parameters.size from hsize.symm]
  exact ByteArray.append_extract_eq_iff _ _ 2 rfl (by omega)

end S7

namespace Protocol

/-- An accepted complete job packet is canonical exactly when bytes 0–1 are the
    TPKT version and a zero reserved byte, and bytes 7–10 are the S7 protocol ID,
    the job type and a zero reserved word. -/
theorem decodeJob_canonical_iff (packet : ByteArray) (job : S7.Job)
    (h : decodeJob packet = .ok job) :
    encodeJob job = .ok packet ↔
      packet.extract 0 2 = bytes #[TPKT.version, 0] ∧
        packet.extract 7 11 = bytes #[S7.protocolId, S7.jobType, 0, 0] := by
  have hc := decodeJob_canonical packet job h
  have hlen : 11 ≤ packet.size := by
    simp only [decodeJob, bind, Except.bind] at h
    repeat' (split at h)
    all_goals first
      | (exfalso; simp [throw, throwThe, MonadExceptOf.throw] at ‹throw _ = _›; done)
      | (simp at h; done)
      | skip
    rename_i xf frame ef xc cotp ec heot
    obtain ⟨hpay, _, hmin, _⟩ := TPKT.decode_layout _ _ ef
    have hcotp := COTP.decodeData_canonical _ _ ec
    have hs7 := S7.encodedJob_size _ _ (S7.decodeJob_canonical _ _ h)
    have h1 := congrArg ByteArray.size hcotp
    have h2 := congrArg ByteArray.size hpay
    simp only [ByteArray.size_append, bytes_size, List.size_toArray, List.length_cons,
      List.length_nil, ByteArray.size_extract, S7.jobHeaderSize, COTP.encodeData,
      TPKT.headerSize] at hs7 h1 h2
    omega
  rw [hc, Except.ok.injEq]
  exact ByteArray.splice_eq_iff packet _ _ rfl rfl hlen

/-- An accepted complete response packet is canonical exactly when bytes 0–1 are
    the TPKT version and a zero reserved byte, and bytes 7–10 are the S7 protocol
    ID, the response's PDU type and a zero reserved word. -/
theorem decodeResponse_canonical_iff (packet : ByteArray) (response : S7.Response)
    (h : decodeResponse packet = .ok response) :
    encodeResponse response = .ok packet ↔
      packet.extract 0 2 = bytes #[TPKT.version, 0] ∧
        packet.extract 7 11 = bytes #[S7.protocolId, response.pduType, 0, 0] := by
  have hc := decodeResponse_canonical packet response h
  have hlen : 11 ≤ packet.size := by
    simp only [decodeResponse, bind, Except.bind] at h
    repeat' (split at h)
    all_goals first
      | (exfalso; simp [throw, throwThe, MonadExceptOf.throw] at ‹throw _ = _›; done)
      | (simp at h; done)
      | skip
    rename_i xf frame ef xc cotp ec heot
    obtain ⟨hpay, _, hmin, _⟩ := TPKT.decode_layout _ _ ef
    have hcotp := COTP.decodeData_canonical _ _ ec
    have hs7 := S7.encodedResponse_size _ _ (S7.decodeResponse_canonical _ _ h)
    have h1 := congrArg ByteArray.size hcotp
    have h2 := congrArg ByteArray.size hpay
    simp only [ByteArray.size_append, bytes_size, List.size_toArray, List.length_cons,
      List.length_nil, ByteArray.size_extract, S7.responseHeaderSize, COTP.encodeData,
      TPKT.headerSize] at hs7 h1 h2
    omega
  rw [hc, Except.ok.injEq]
  exact ByteArray.splice_eq_iff packet _ _ rfl rfl hlen

end Protocol

/-! ## Injectivity of the strict COTP decoders

These decoders ignore no input byte, so the per-decoder canonical-form theorems
already give exact re-encoding; injectivity follows directly. -/

namespace COTP

theorem decodeData_injective (a b : ByteArray) (pdu : Data)
    (ha : decodeData a = .ok pdu) (hb : decodeData b = .ok pdu) : a = b := by
  rw [← decodeData_canonical a pdu ha, ← decodeData_canonical b pdu hb]

theorem decodeConnectionConfirm_injective (a b : ByteArray) (confirmation : ConnectionConfirm)
    (ha : decodeConnectionConfirm a = .ok confirmation)
    (hb : decodeConnectionConfirm b = .ok confirmation) : a = b := by
  rw [← decodeConnectionConfirm_canonical a _ ha, ← decodeConnectionConfirm_canonical b _ hb]

theorem decodeDisconnectRequest_injective (a b : ByteArray) (request : DisconnectRequest)
    (ha : decodeDisconnectRequest a = .ok request)
    (hb : decodeDisconnectRequest b = .ok request) : a = b := by
  rw [← decodeDisconnectRequest_canonical a _ ha, ← decodeDisconnectRequest_canonical b _ hb]

theorem decodeParameters_injective (a b : ByteArray) (parameters : List Parameter)
    (ha : decodeParameters a = .ok parameters) (hb : decodeParameters b = .ok parameters) :
    a = b := by
  rw [← decodeParameters_canonical a _ ha, ← decodeParameters_canonical b _ hb]

end COTP

/-! ## Further response decoders

Like `CanonicalResponseAssurance`, these theorems pin the exact parameter and data
bytes of an accepted `Response` as a function of the decoded value and the request
context. -/

namespace S7

private theorem eq_bytes_one' (data : ByteArray) (h : data.size = 1) :
    data = bytes #[data[0]'(by omega)] := by
  conv => lhs; rw [← ByteArray.extract_zero_size (b := data), h]
  exact ByteArray.extract_one data 0 (by omega)

private theorem eq_bytes_two' (data : ByteArray) (h : data.size = 2) :
    data = bytes #[data[0]'(by omega), data[1]'(by omega)] := by
  conv => lhs; rw [← ByteArray.extract_zero_size (b := data), h]
  exact ByteArray.extract_two data 0 (by omega)

private theorem eq_empty_of_size (data : ByteArray) (h : data.size = 0) :
    data = ByteArray.empty := by
  conv => lhs; rw [← ByteArray.extract_zero_size (b := data), h]
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  exact Array.ext (by simp) (by intro i h1 _; simp at h1)

/-- Canonical form of an end-upload acknowledgement: the parameter section is the
    function code alone and the data section is empty. Every section byte is
    determined; as for every `validateResponse` decoder, the PDU type is ACK_DATA
    (`decodeEndUpload_ackData`). -/
theorem decodeEndUpload_canonical (reference : UInt16) (response : Response)
    (h : decodeEndUpload reference response = .ok ()) :
    response.reference = reference ∧ response.errorClass = 0 ∧ response.errorCode = 0 ∧
      response.parameters = bytes #[endUploadFunction] ∧ response.data = ByteArray.empty := by
  simp only [decodeEndUpload, bind, Except.bind, pure, Except.pure] at h
  repeat' (split at h)
  all_goals first
    | (exfalso; simp [throw, throwThe, MonadExceptOf.throw] at ‹throw _ = _›; done)
    | (simp at h; done)
    | skip
  rename_i xv vv ev hcond
  obtain ⟨href, hclass, hcode, hp0, hfun⟩ := validateResponse_exact _ _ _ ev
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_or,
    Decidable.not_not, ByteArray.isEmpty, beq_eq_false_iff_ne] at hcond
  refine ⟨href, hclass, hcode, ?_, eq_empty_of_size _ hcond.2⟩
  rw [eq_bytes_one' _ hcond.1]
  simp only [hfun]

/-- Canonical form of a request-download acknowledgement: the parameter section is
    the function code alone and the data section is empty. Every section byte is
    determined, and the PDU type is ACK_DATA (`decodeRequestDownloadAck_ackData`). -/
theorem decodeRequestDownloadAck_canonical (reference : UInt16) (response : Response)
    (h : decodeRequestDownloadAck reference response = .ok ()) :
    response.reference = reference ∧ response.errorClass = 0 ∧ response.errorCode = 0 ∧
      response.parameters = bytes #[requestDownloadFunction] ∧
        response.data = ByteArray.empty := by
  simp only [decodeRequestDownloadAck, bind, Except.bind, pure, Except.pure] at h
  repeat' (split at h)
  all_goals first
    | (exfalso; simp [throw, throwThe, MonadExceptOf.throw] at ‹throw _ = _›; done)
    | (simp at h; done)
    | skip
  rename_i xv vv ev hcond
  obtain ⟨href, hclass, hcode, hp0, hfun⟩ := validateResponse_exact _ _ _ ev
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_or,
    Decidable.not_not, ByteArray.isEmpty, beq_eq_false_iff_ne] at hcond
  refine ⟨href, hclass, hcode, ?_, eq_empty_of_size _ hcond.2⟩
  rw [eq_bytes_one' _ hcond.1]
  simp only [hfun]

/-- Accepted form of a PLC control (stop, hot or cold start) acknowledgement: the
    parameter section is the function code, optionally followed by one byte that
    is not read, and the data section is empty. The optional byte makes this
    decoder non-canonical (`decodePlcControl_not_injective`). -/
theorem decodePlcControl_canonical (reference : UInt16) (function : UInt8) (response : Response)
    (h : decodePlcControl reference function response = .ok ()) :
    response.reference = reference ∧ response.errorClass = 0 ∧ response.errorCode = 0 ∧
      (response.parameters = bytes #[function] ∨
        ∃ extra : UInt8, response.parameters = bytes #[function, extra]) ∧
      response.data = ByteArray.empty := by
  simp only [decodePlcControl, bind, Except.bind, pure, Except.pure] at h
  repeat' (split at h)
  all_goals first
    | (exfalso; simp [throw, throwThe, MonadExceptOf.throw] at ‹throw _ = _›; done)
    | (simp at h; done)
    | skip
  rename_i xv vv ev hsize hempty
  obtain ⟨href, hclass, hcode, hp0, hfun⟩ := validateAcknowledgement_exact _ _ _ ev
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, Decidable.not_not] at hsize
  simp only [Bool.not_eq_true', ByteArray.isEmpty, beq_eq_false_iff_ne, ne_eq,
    Decidable.not_not] at hempty
  refine ⟨href, hclass, hcode, ?_, eq_empty_of_size _ hempty⟩
  by_cases h1 : response.parameters.size = 1
  · left
    rw [eq_bytes_one' _ h1]
    simp only [hfun]
  · right
    have h2 := hsize h1
    refine ⟨response.parameters[1]'(by omega), (eq_bytes_two' _ h2).trans ?_⟩
    simp only [hfun]

/-- Canonical form of the first SZL fragment: its USER_DATA payload is exactly the
    SZL ID, the SZL index and the returned remainder. -/
theorem decodeSzlFirst_canonical (response : UserDataResponse) (id index : UInt16)
    (payload : ByteArray) (h : decodeSzlFirst response = .ok (id, index, payload)) :
    response.payload = uint16BE id ++ uint16BE index ++ payload := by
  simp only [decodeSzlFirst, bind, Except.bind, pure, Except.pure] at h
  repeat' (split at h)
  all_goals first
    | (exfalso; simp [throw, throwThe, MonadExceptOf.throw] at ‹throw _ = _›; done)
    | (simp at h; done)
    | skip
  rename_i xa va ea xb vb eb xc vc ec xd vd ed
  obtain ⟨la, da, na⟩ := Cursor.readUInt16BE_bytes _ _ _ ea
  rw [na] at eb
  obtain ⟨lb, db, nb⟩ := Cursor.readUInt16BE_bytes _ _ _ eb
  rw [nb] at ec
  obtain ⟨pc, nc⟩ := Cursor.readBytes_value _ _ _ _ ec
  rw [nc] at ed
  have hfin := Cursor.finish_ok _ (by cases vd; exact ed)
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  simp only [Cursor.remaining] at la lb da db pc hfin
  rw [← da, ← db, pc, ByteArray.extract_append_extract_of_le _ (by omega) (by omega),
    ByteArray.extract_append_extract_of_le _ (by omega) (by omega),
    show 0 + 2 + 2 + (response.payload.size - (0 + 2 + 2)) = response.payload.size by omega,
    ByteArray.extract_zero_size]

/-- Canonical form of an assembled SZL: the payload is exactly the record length,
    the record count and the record data, whose size they determine. -/
theorem decodeSzl_canonical (id index : UInt16) (payload : ByteArray) (szl : Szl)
    (h : decodeSzl id index payload = .ok szl) :
    szl.id = id ∧ szl.index = index ∧
      szl.data.size = szl.recordLength.toNat * szl.recordCount.toNat ∧
      payload = uint16BE szl.recordLength ++ uint16BE szl.recordCount ++ szl.data := by
  simp only [decodeSzl, bind, Except.bind, pure, Except.pure] at h
  repeat' (split at h)
  all_goals first
    | (exfalso; simp [throw, throwThe, MonadExceptOf.throw] at ‹throw _ = _›; done)
    | (simp at h; done)
    | skip
  rename_i xa va ea xb vb eb xc vc ec xd vd ed hsize
  obtain ⟨la, da, na⟩ := Cursor.readUInt16BE_bytes _ _ _ ea
  rw [na] at eb
  obtain ⟨lb, db, nb⟩ := Cursor.readUInt16BE_bytes _ _ _ eb
  rw [nb] at ec
  obtain ⟨pc, nc⟩ := Cursor.readBytes_value _ _ _ _ ec
  rw [nc] at ed
  have hfin := Cursor.finish_ok _ (by cases vd; exact ed)
  injection h with h
  subst h
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hsize
  simp only [Cursor.remaining] at la lb da db pc hfin
  refine ⟨rfl, rfl, hsize, ?_⟩
  simp only
  rw [← da, ← db, pc, ByteArray.extract_append_extract_of_le _ (by omega) (by omega),
    ByteArray.extract_append_extract_of_le _ (by omega) (by omega),
    show 0 + 2 + 2 + (payload.size - (0 + 2 + 2)) = payload.size by omega,
    ByteArray.extract_zero_size]

set_option maxRecDepth 4096 in
/-- Canonical form of an upload fragment: the parameter section is the function code
    and the continuation flag (0 on the last fragment, 1 otherwise), and the data
    section is the fragment length, the `00 fb` marker and the fragment bytes. Every
    section byte is determined, and the PDU type is ACK_DATA
    (`decodeUploadFragment_ackData`). -/
theorem decodeUploadFragment_canonical (reference : UInt16) (response : Response)
    (fragment : UploadFragment)
    (h : decodeUploadFragment reference response = .ok fragment) :
    response.reference = reference ∧ response.errorClass = 0 ∧ response.errorCode = 0 ∧
      response.parameters = bytes #[uploadFunction, if fragment.isLast then 0 else 1] ∧
      response.data = uint16BE (UInt16.ofNat fragment.data.size) ++ bytes #[0, 0xfb] ++
        fragment.data := by
  simp only [decodeUploadFragment, bind, Except.bind, pure, Except.pure] at h
  repeat' (split at h)
  all_goals first
    | (exfalso; simp [throw, throwThe, MonadExceptOf.throw] at ‹throw _ = _›; done)
    | (simp at h; done)
    | skip
  rename_i xv vv ev hpsize xe ve ee hflag xl vl el xm vm em hmarker hlen xd vd ed xf vf ef
  obtain ⟨href, hclass, hcode, hp0, hfun⟩ := validateResponse_exact _ _ _ ev
  obtain ⟨le, de, _⟩ := Cursor.readUInt8_value _ _ _ ee
  obtain ⟨ll, dl, nl⟩ := Cursor.readUInt16BE_bytes _ _ _ el
  rw [nl] at em
  obtain ⟨lm, dm, nm⟩ := Cursor.readUInt16BE_bytes _ _ _ em
  rw [nm] at ed
  obtain ⟨pd, nd⟩ := Cursor.readBytes_value _ _ _ _ ed
  rw [nd] at ef
  have hfin := Cursor.finish_ok _ (by cases vf; exact ef)
  injection h with h
  subst h
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hpsize hmarker hlen
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, Decidable.not_not] at hflag
  simp only at le de ll dl lm dm pd hfin ⊢
  have hdsize : vd.fst.size = vl.fst.toNat := by
    rw [pd, ByteArray.size_extract]; omega
  refine ⟨href, hclass, hcode, ?_, ?_⟩
  · rw [eq_bytes_two' _ hpsize]
    simp only [hfun, de]
    by_cases h0 : ve.fst = 0
    · simp [h0]
    · have h1 := hflag h0
      simp [h1]
  · rw [hdsize, UInt16.ofNat_toNat, ← dl,
      show bytes #[0, 0xfb] = uint16BE vm.fst by rw [hmarker]; rfl, ← dm, pd,
      ByteArray.extract_append_extract_of_le _ (by omega) (by omega),
      ByteArray.extract_append_extract_of_le _ (by omega) (by omega),
      show 0 + 2 + 2 + vl.fst.toNat = response.data.size by omega,
      ByteArray.extract_zero_size]

/-! ### PDU type of context-decoded responses

`validateResponse` accepts only ACK_DATA once the error status is clear, so every
context decoder built on it fixes the PDU type. PLC control (`decodePlcControl`) uses
the lenient `validateAcknowledgement` instead and accepts both types
(`S7.decodePlcControl_accepts_ack`). Together with the canonical forms
above, a decoder whose result determines the sections is then injective on
responses with a zero reserved word. -/

/-- Lift `validateResponse_ackData` to a decoder that validates first. -/
private theorem ackData_of_validated {α : Type} (response : Response) (reference : UInt16)
    (function : UInt8) (rest : Except DecodeError α) (value : α)
    (h : (validateResponse response reference function >>= fun _ => rest) = .ok value) :
    response.pduType = ackDataType := by
  cases hv : validateResponse response reference function with
  | error e => simp [hv, bind, Except.bind] at h
  | ok u => cases u; exact validateResponse_ackData _ _ _ hv

theorem decodeDbWrite_ackData (reference : UInt16) (response : Response)
    (h : decodeDbWrite reference response = .ok ()) : response.pduType = ackDataType :=
  ackData_of_validated _ _ _ _ _ h

theorem decodeAreaRead_ackData (reference : UInt16) (area : Area) (expectedSize : Nat)
    (response : Response) (payload : ByteArray)
    (h : decodeAreaRead reference area expectedSize response = .ok payload) :
    response.pduType = ackDataType :=
  ackData_of_validated _ _ _ _ _ h

theorem decodeDbRead_ackData (reference : UInt16) (response : Response) (payload : ByteArray)
    (h : decodeDbRead reference response = .ok payload) : response.pduType = ackDataType :=
  ackData_of_validated _ _ _ _ _ h

theorem decodeSetupCommunication_ackData (reference : UInt16) (response : Response)
    (result : SetupCommunication) (h : decodeSetupCommunication reference response = .ok result) :
    response.pduType = ackDataType :=
  ackData_of_validated _ _ _ _ _ h

theorem decodeStartUpload_ackData (reference : UInt16) (response : Response)
    (result : StartUploadResponse) (h : decodeStartUpload reference response = .ok result) :
    response.pduType = ackDataType :=
  ackData_of_validated _ _ _ _ _ h

theorem decodeUploadFragment_ackData (reference : UInt16) (response : Response)
    (fragment : UploadFragment) (h : decodeUploadFragment reference response = .ok fragment) :
    response.pduType = ackDataType :=
  ackData_of_validated _ _ _ _ _ h

theorem decodeEndUpload_ackData (reference : UInt16) (response : Response)
    (h : decodeEndUpload reference response = .ok ()) : response.pduType = ackDataType :=
  ackData_of_validated _ _ _ _ _ h

theorem decodeRequestDownloadAck_ackData (reference : UInt16) (response : Response)
    (h : decodeRequestDownloadAck reference response = .ok ()) :
    response.pduType = ackDataType :=
  ackData_of_validated _ _ _ _ _ h

/-- Two accepted ACK_DATA PDUs with a zero reserved word whose decoded fields other
    than the PDU type agree are the same bytes. -/
theorem decodeResponse_ackData_injective (a b : ByteArray) (ra rb : Response)
    (ha : decodeResponse a = .ok ra) (hb : decodeResponse b = .ok rb)
    (ta : ra.pduType = ackDataType) (tb : rb.pduType = ackDataType)
    (href : ra.reference = rb.reference) (hclass : ra.errorClass = rb.errorClass)
    (hcode : ra.errorCode = rb.errorCode) (hparams : ra.parameters = rb.parameters)
    (hdata : ra.data = rb.data)
    (ca : a.extract 2 4 = bytes #[0, 0]) (cb : b.extract 2 4 = bytes #[0, 0]) : a = b := by
  have hr : ra = rb := by
    cases ra; cases rb
    simp only at ta tb href hclass hcode hparams hdata
    rw [ta, tb, href, hclass, hcode, hparams, hdata]
  subst hr
  have header (x : ByteArray) (hx : decodeResponse x = .ok ra)
      (cx : x.extract 2 4 = bytes #[0, 0]) :
      x.extract 0 4 = bytes #[protocolId, ra.pduType, 0, 0] := by
    have hsize := congrArg ByteArray.size cx
    simp only [ByteArray.size_extract, bytes_size, List.size_toArray, List.length_cons,
      List.length_nil] at hsize
    rw [← ByteArray.extract_append_extract_of_le x (show 0 ≤ 2 by omega) (show 2 ≤ 4 by omega),
      decodeResponse_header x ra hx, cx]
    rfl
  exact decodeResponse_injective a b ra ha hb (header a ha ca) (header b hb cb)

/-- A DB-write acknowledgement is unique: two accepted PDUs for the same reference
    with a zero reserved word are the same bytes. -/
theorem decodeDbWrite_injective (reference : UInt16) (a b : ByteArray) (ra rb : Response)
    (ha : decodeResponse a = .ok ra) (hb : decodeResponse b = .ok rb)
    (da : decodeDbWrite reference ra = .ok ()) (db : decodeDbWrite reference rb = .ok ())
    (ca : a.extract 2 4 = bytes #[0, 0]) (cb : b.extract 2 4 = bytes #[0, 0]) : a = b := by
  obtain ⟨r1, c1, e1, p1, d1⟩ := decodeDbWrite_canonical _ _ da
  obtain ⟨r2, c2, e2, p2, d2⟩ := decodeDbWrite_canonical _ _ db
  exact decodeResponse_ackData_injective a b ra rb ha hb (decodeDbWrite_ackData _ _ da)
    (decodeDbWrite_ackData _ _ db) (r1.trans r2.symm) (c1.trans c2.symm) (e1.trans e2.symm)
    (p1.trans p2.symm) (d1.trans d2.symm) ca cb

/-- A DB read response is determined by the reference and the returned payload. -/
theorem decodeDbRead_injective (reference : UInt16) (payload : ByteArray) (a b : ByteArray)
    (ra rb : Response) (ha : decodeResponse a = .ok ra) (hb : decodeResponse b = .ok rb)
    (da : decodeDbRead reference ra = .ok payload) (db : decodeDbRead reference rb = .ok payload)
    (ca : a.extract 2 4 = bytes #[0, 0]) (cb : b.extract 2 4 = bytes #[0, 0]) : a = b := by
  obtain ⟨r1, c1, e1, p1, d1⟩ := decodeDbRead_canonical _ _ _ da
  obtain ⟨r2, c2, e2, p2, d2⟩ := decodeDbRead_canonical _ _ _ db
  exact decodeResponse_ackData_injective a b ra rb ha hb (decodeDbRead_ackData _ _ _ da)
    (decodeDbRead_ackData _ _ _ db) (r1.trans r2.symm) (c1.trans c2.symm) (e1.trans e2.symm)
    (p1.trans p2.symm) (d1.trans d2.symm) ca cb

/-- A multi-item write acknowledgement is determined by the reference, the item
    count and the per-item results. -/
theorem decodeAreaWriteMany_injective (reference : UInt16) (expectedCount : Nat)
    (results : Array WriteItemResult) (a b : ByteArray) (ra rb : Response)
    (ha : decodeResponse a = .ok ra) (hb : decodeResponse b = .ok rb)
    (da : decodeAreaWriteMany reference expectedCount ra = .ok results)
    (db : decodeAreaWriteMany reference expectedCount rb = .ok results)
    (ca : a.extract 2 4 = bytes #[0, 0]) (cb : b.extract 2 4 = bytes #[0, 0]) : a = b := by
  obtain ⟨r1, c1, e1, p1, d1⟩ := decodeAreaWriteMany_canonical _ _ _ _ da
  obtain ⟨r2, c2, e2, p2, d2⟩ := decodeAreaWriteMany_canonical _ _ _ _ db
  exact decodeResponse_ackData_injective a b ra rb ha hb (decodeAreaWriteMany_ackData _ _ _ _ da)
    (decodeAreaWriteMany_ackData _ _ _ _ db) (r1.trans r2.symm) (c1.trans c2.symm)
    (e1.trans e2.symm) (p1.trans p2.symm) (d1.trans d2.symm) ca cb

/-- An end-upload acknowledgement is unique for its reference. -/
theorem decodeEndUpload_injective (reference : UInt16) (a b : ByteArray) (ra rb : Response)
    (ha : decodeResponse a = .ok ra) (hb : decodeResponse b = .ok rb)
    (da : decodeEndUpload reference ra = .ok ()) (db : decodeEndUpload reference rb = .ok ())
    (ca : a.extract 2 4 = bytes #[0, 0]) (cb : b.extract 2 4 = bytes #[0, 0]) : a = b := by
  obtain ⟨r1, c1, e1, p1, d1⟩ := decodeEndUpload_canonical _ _ da
  obtain ⟨r2, c2, e2, p2, d2⟩ := decodeEndUpload_canonical _ _ db
  exact decodeResponse_ackData_injective a b ra rb ha hb (decodeEndUpload_ackData _ _ da)
    (decodeEndUpload_ackData _ _ db) (r1.trans r2.symm) (c1.trans c2.symm) (e1.trans e2.symm)
    (p1.trans p2.symm) (d1.trans d2.symm) ca cb

/-- A request-download acknowledgement is unique for its reference. -/
theorem decodeRequestDownloadAck_injective (reference : UInt16) (a b : ByteArray)
    (ra rb : Response) (ha : decodeResponse a = .ok ra) (hb : decodeResponse b = .ok rb)
    (da : decodeRequestDownloadAck reference ra = .ok ())
    (db : decodeRequestDownloadAck reference rb = .ok ())
    (ca : a.extract 2 4 = bytes #[0, 0]) (cb : b.extract 2 4 = bytes #[0, 0]) : a = b := by
  obtain ⟨r1, c1, e1, p1, d1⟩ := decodeRequestDownloadAck_canonical _ _ da
  obtain ⟨r2, c2, e2, p2, d2⟩ := decodeRequestDownloadAck_canonical _ _ db
  exact decodeResponse_ackData_injective a b ra rb ha hb (decodeRequestDownloadAck_ackData _ _ da)
    (decodeRequestDownloadAck_ackData _ _ db) (r1.trans r2.symm) (c1.trans c2.symm)
    (e1.trans e2.symm) (p1.trans p2.symm) (d1.trans d2.symm) ca cb

/-- An upload fragment response is determined by the reference and the decoded
    fragment. -/
theorem decodeUploadFragment_injective (reference : UInt16) (fragment : UploadFragment)
    (a b : ByteArray) (ra rb : Response)
    (ha : decodeResponse a = .ok ra) (hb : decodeResponse b = .ok rb)
    (da : decodeUploadFragment reference ra = .ok fragment)
    (db : decodeUploadFragment reference rb = .ok fragment)
    (ca : a.extract 2 4 = bytes #[0, 0]) (cb : b.extract 2 4 = bytes #[0, 0]) : a = b := by
  obtain ⟨r1, c1, e1, p1, d1⟩ := decodeUploadFragment_canonical _ _ _ da
  obtain ⟨r2, c2, e2, p2, d2⟩ := decodeUploadFragment_canonical _ _ _ db
  exact decodeResponse_ackData_injective a b ra rb ha hb (decodeUploadFragment_ackData _ _ _ da)
    (decodeUploadFragment_ackData _ _ _ db) (r1.trans r2.symm) (c1.trans c2.symm)
    (e1.trans e2.symm) (p1.trans p2.symm) (d1.trans d2.symm) ca cb

end S7

/-! ## Witnesses of non-canonical input

Each theorem below exhibits two distinct inputs that a decoder accepts and decodes
to the same value. They are findings, not defects to fix here: the decoders stay
lenient because real controllers may send these forms. Each is checked by kernel
evaluation (`decide +kernel`); `r.toOption = some v` states that `r = .ok v`.
Context decoders are fed through `Protocol.decodeResponse`, so those witnesses are
pairs of complete packets.

Kernel evaluation needs decidable equality on the decoded values, so this section
derives `DecidableEq` for the result types it compares. -/

deriving instance DecidableEq for TPKT.Frame, S7.Job, S7.Response, S7.SetupCommunication,
  S7.StartUploadResponse, S7.UserDataResponse, S7.PlcDateTime, S7.BlockCounts, S7.BlockInfo,
  S7.CpuState, S7.ForceEntry, S7.ReadItemResult

namespace Witness

/-- A complete TPKT/COTP data packet around an S7 PDU. -/
def frame (pdu : Array UInt8) : ByteArray :=
  bytes (#[3, 0, 0, UInt8.ofNat (7 + pdu.size), 2, 0xf0, 0x80] ++ pdu)

/-- An S7 ACK_DATA (or, with `pduType := 2`, ACK) PDU with reference 7, a zero
    reserved word and a clear error class and code. -/
def response (parameters data : Array UInt8) (pduType : UInt8 := 3) : Array UInt8 :=
  #[0x32, pduType, 0, 0, 0, 7, 0, UInt8.ofNat parameters.size, 0, UInt8.ofNat data.size, 0, 0] ++
    parameters ++ data

/-- Decode a complete response packet, then apply a context decoder. -/
def through {α : Type} (decoder : S7.Response → Except DecodeError α) (packet : ByteArray) :
    Option α :=
  (Protocol.decodeResponse packet >>= decoder).toOption

end Witness

open Witness

/-- TPKT ignores its reserved byte (offset 1). -/
theorem TPKT.decode_not_injective :
    (TPKT.decode (bytes #[3, 0, 0, 7, 1, 2, 3])).toOption = some { payload := bytes #[1, 2, 3] } ∧
      (TPKT.decode (bytes #[3, 0xff, 0, 7, 1, 2, 3])).toOption =
        some { payload := bytes #[1, 2, 3] } ∧
      bytes #[3, 0, 0, 7, 1, 2, 3] ≠ bytes #[3, 0xff, 0, 7, 1, 2, 3] := by
  decide +kernel

/-- An S7 job ignores its reserved word (offsets 2–3). -/
theorem S7.decodeJob_not_injective :
    (S7.decodeJob (bytes #[0x32, 1, 0, 0, 0, 7, 0, 1, 0, 0, 0xf0])).toOption =
        some { reference := 7, parameters := bytes #[0xf0] } ∧
      (S7.decodeJob (bytes #[0x32, 1, 0xab, 0xcd, 0, 7, 0, 1, 0, 0, 0xf0])).toOption =
        some { reference := 7, parameters := bytes #[0xf0] } ∧
      bytes #[0x32, 1, 0, 0, 0, 7, 0, 1, 0, 0, 0xf0] ≠
        bytes #[0x32, 1, 0xab, 0xcd, 0, 7, 0, 1, 0, 0, 0xf0] := by
  decide +kernel

/-- An S7 response ignores its reserved word (offsets 2–3). -/
theorem S7.decodeResponse_not_injective :
    (S7.decodeResponse (bytes #[0x32, 3, 0, 0, 0, 7, 0, 2, 0, 1, 0, 0, 5, 1, 0xff])).toOption =
        some { pduType := 3, reference := 7, parameters := bytes #[5, 1],
               data := bytes #[0xff], errorClass := 0, errorCode := 0 } ∧
      (S7.decodeResponse
          (bytes #[0x32, 3, 0x12, 0x34, 0, 7, 0, 2, 0, 1, 0, 0, 5, 1, 0xff])).toOption =
        some { pduType := 3, reference := 7, parameters := bytes #[5, 1],
               data := bytes #[0xff], errorClass := 0, errorCode := 0 } ∧
      bytes #[0x32, 3, 0, 0, 0, 7, 0, 2, 0, 1, 0, 0, 5, 1, 0xff] ≠
        bytes #[0x32, 3, 0x12, 0x34, 0, 7, 0, 2, 0, 1, 0, 0, 5, 1, 0xff] := by
  decide +kernel

/-- A complete job packet ignores the TPKT reserved byte and the S7 reserved word. -/
theorem Protocol.decodeJob_not_injective :
    (Protocol.decodeJob (frame #[0x32, 1, 0, 0, 0, 7, 0, 1, 0, 0, 0xf0])).toOption =
        some { reference := 7, parameters := bytes #[0xf0] } ∧
      (Protocol.decodeJob (bytes #[3, 0x55, 0, 18, 2, 0xf0, 0x80,
          0x32, 1, 0xab, 0xcd, 0, 7, 0, 1, 0, 0, 0xf0])).toOption =
        some { reference := 7, parameters := bytes #[0xf0] } ∧
      frame #[0x32, 1, 0, 0, 0, 7, 0, 1, 0, 0, 0xf0] ≠
        bytes #[3, 0x55, 0, 18, 2, 0xf0, 0x80, 0x32, 1, 0xab, 0xcd, 0, 7, 0, 1, 0, 0, 0xf0] := by
  decide +kernel

/-- No longer a witness: the `validateResponse` context decoders accept only
    ACK_DATA (type 3) once the error status is clear, so the same DB write
    acknowledgement sent as a plain ACK (type 2) is rejected, while a plain-ACK
    refusal still reports the PLC error (`S7.decodeDbWrite_ack_refusal`). The general
    statements are `S7.validateResponse_ackData` and `S7.decodeDbWrite_injective`. -/
theorem S7.decodeDbWrite_rejects_ack :
    through (S7.decodeDbWrite 7) (frame (response #[5, 1] #[0xff] (pduType := 2))) = none ∧
      through (S7.decodeDbWrite 7) (frame (response #[5, 1] #[0xff] (pduType := 3))) =
        some () := by
  decide +kernel

/-- PLC control is the exception: it validates with `validateAcknowledgement`, so an
    error-free stop acknowledgement is accepted as a plain ACK and as ACK_DATA. The
    command has already run when the reply arrives, and the real evidence (two
    ACK_DATA replies) is too thin to report a failure for the other type. -/
theorem S7.decodePlcControl_accepts_ack :
    through (S7.decodePlcControl 7 S7.stopFunction) (frame (response #[0x29] #[] (pduType := 2))) =
        some () ∧
      through (S7.decodePlcControl 7 S7.stopFunction)
        (frame (response #[0x29] #[] (pduType := 3))) = some () := by
  decide +kernel

/-- A plain-ACK refusal without parameters (as real controllers send it) is still
    rejected as a PLC error, not as a wrong PDU type. -/
theorem S7.decodeDbWrite_ack_refusal :
    (Protocol.decodeResponse (bytes #[3, 0, 0, 19, 2, 0xf0, 0x80,
        0x32, 2, 0, 0, 0, 7, 0, 0, 0, 0, 0xd2, 0x0c]) >>= S7.decodeDbWrite 7) matches
      .error (.remoteFailure 10 _) := by
  decide +kernel

/-- Setup communication reads neither parameter byte 1 nor the data section. -/
theorem S7.decodeSetupCommunication_not_injective :
    through (S7.decodeSetupCommunication 7)
        (frame (response #[0xf0, 0, 0, 1, 0, 1, 1, 0xe0] #[])) = some {} ∧
      through (S7.decodeSetupCommunication 7)
        (frame (response #[0xf0, 0xff, 0, 1, 0, 1, 1, 0xe0] #[0xde, 0xad])) = some {} ∧
      frame (response #[0xf0, 0, 0, 1, 0, 1, 1, 0xe0] #[]) ≠
        frame (response #[0xf0, 0xff, 0, 1, 0, 1, 1, 0xe0] #[0xde, 0xad]) := by
  decide +kernel

/-- A counter read accepts the octet transport size with a byte length and the byte
    transport size with a bit length. -/
theorem S7.decodeAreaRead_counter_not_injective :
    through (S7.decodeAreaRead 7 .counters 2)
        (frame (response #[4, 1] #[0xff, 0x09, 0, 2, 0, 5])) = some (bytes #[0, 5]) ∧
      through (S7.decodeAreaRead 7 .counters 2)
        (frame (response #[4, 1] #[0xff, 0x04, 0, 16, 0, 5])) = some (bytes #[0, 5]) ∧
      frame (response #[4, 1] #[0xff, 0x09, 0, 2, 0, 5]) ≠
        frame (response #[4, 1] #[0xff, 0x04, 0, 16, 0, 5]) := by
  decide +kernel

/-- A multi-item read does not read the fill byte after an odd-length item. -/
theorem S7.decodeAreaReadMany_padding_not_injective :
    through (S7.decodeAreaReadMany 7
        #[{ area := .dataBlocks, dbNumber := 1, start := 0, count := 1 },
          { area := .dataBlocks, dbNumber := 1, start := 1, count := 1 }])
        (frame (response #[4, 2] #[0xff, 4, 0, 8, 0xaa, 0x00, 0xff, 4, 0, 8, 0xbb])) =
        some #[.success (bytes #[0xaa]), .success (bytes #[0xbb])] ∧
      through (S7.decodeAreaReadMany 7
        #[{ area := .dataBlocks, dbNumber := 1, start := 0, count := 1 },
          { area := .dataBlocks, dbNumber := 1, start := 1, count := 1 }])
        (frame (response #[4, 2] #[0xff, 4, 0, 8, 0xaa, 0x55, 0xff, 4, 0, 8, 0xbb])) =
        some #[.success (bytes #[0xaa]), .success (bytes #[0xbb])] ∧
      frame (response #[4, 2] #[0xff, 4, 0, 8, 0xaa, 0x00, 0xff, 4, 0, 8, 0xbb]) ≠
        frame (response #[4, 2] #[0xff, 4, 0, 8, 0xaa, 0x55, 0xff, 4, 0, 8, 0xbb]) := by
  decide +kernel

/-- A failed item in a multi-item read fixes only its return code: its transport
    size is read but not interpreted. -/
theorem S7.decodeAreaReadMany_failure_not_injective :
    through (S7.decodeAreaReadMany 7
        #[{ area := .dataBlocks, dbNumber := 1, start := 0, count := 1 }])
        (frame (response #[4, 1] #[0x0a, 0, 0, 0])) = some #[.failure 0x0a] ∧
      through (S7.decodeAreaReadMany 7
        #[{ area := .dataBlocks, dbNumber := 1, start := 0, count := 1 }])
        (frame (response #[4, 1] #[0x0a, 4, 0, 0])) = some #[.failure 0x0a] ∧
      frame (response #[4, 1] #[0x0a, 0, 0, 0]) ≠ frame (response #[4, 1] #[0x0a, 4, 0, 0]) := by
  decide +kernel

/-- A start-upload acknowledgement in its eight-byte form does not read parameter
    bytes 1–6. -/
theorem S7.decodeStartUpload_not_injective :
    through (S7.decodeStartUpload 7) (frame (response #[0x1d, 0, 0, 0, 0, 0, 0, 9] #[])) =
        some { uploadId := 9, loadSize := none } ∧
      through (S7.decodeStartUpload 7) (frame (response #[0x1d, 1, 2, 3, 4, 5, 6, 9] #[])) =
        some { uploadId := 9, loadSize := none } ∧
      frame (response #[0x1d, 0, 0, 0, 0, 0, 0, 9] #[]) ≠
        frame (response #[0x1d, 1, 2, 3, 4, 5, 6, 9] #[]) := by
  decide +kernel

/-- A PLC control acknowledgement may carry one extra parameter byte, which is not
    read. -/
theorem S7.decodePlcControl_not_injective :
    through (S7.decodePlcControl 7 S7.stopFunction) (frame (response #[0x29] #[])) = some () ∧
      through (S7.decodePlcControl 7 S7.stopFunction) (frame (response #[0x29, 7] #[])) =
        some () ∧
      frame (response #[0x29] #[]) ≠ frame (response #[0x29, 7] #[]) := by
  decide +kernel

/-- A USER_DATA response ignores its reserved word (offsets 2–3). -/
theorem S7.decodeUserDataResponse_not_injective :
    (S7.decodeUserDataResponse 7 S7.szlGroup S7.readSzlSubfunction
        (bytes #[0x32, 7, 0, 0, 0, 7, 0, 12, 0, 6, 0, 1, 0x12, 8, 0x12, 0x84, 1, 0, 0, 0, 0, 0,
          0xff, 9, 0, 2, 0xaa, 0xbb])).toOption =
      some { reference := 7, group := 4, subfunction := 1, sequence := 0,
             dataUnitReference := 0, hasMoreData := false, error := 0, returnCode := 0xff,
             transportSize := 9, payload := bytes #[0xaa, 0xbb] } ∧
    (S7.decodeUserDataResponse 7 S7.szlGroup S7.readSzlSubfunction
        (bytes #[0x32, 7, 0x12, 0x34, 0, 7, 0, 12, 0, 6, 0, 1, 0x12, 8, 0x12, 0x84, 1, 0, 0, 0,
          0, 0, 0xff, 9, 0, 2, 0xaa, 0xbb])).toOption =
      some { reference := 7, group := 4, subfunction := 1, sequence := 0,
             dataUnitReference := 0, hasMoreData := false, error := 0, returnCode := 0xff,
             transportSize := 9, payload := bytes #[0xaa, 0xbb] } ∧
    bytes #[0x32, 7, 0, 0, 0, 7, 0, 12, 0, 6, 0, 1, 0x12, 8, 0x12, 0x84, 1, 0, 0, 0, 0, 0,
        0xff, 9, 0, 2, 0xaa, 0xbb] ≠
      bytes #[0x32, 7, 0x12, 0x34, 0, 7, 0, 12, 0, 6, 0, 1, 0x12, 8, 0x12, 0x84, 1, 0, 0, 0, 0,
        0, 0xff, 9, 0, 2, 0xaa, 0xbb] := by
  decide +kernel

/-- A clock payload's bytes 0–1 are not read. -/
theorem S7.decodePlcDateTime_not_injective :
    (S7.decodePlcDateTime
        (bytes #[0, 0x19, 0x24, 0x12, 0x04, 0x10, 0x30, 0x00, 0x00, 0x05])).toOption =
      some { year := 2024, month := 12, day := 4, hour := 10, minute := 30, second := 0,
             millisecond := 0, weekday := 5 } ∧
    (S7.decodePlcDateTime
        (bytes #[0xab, 0xcd, 0x24, 0x12, 0x04, 0x10, 0x30, 0x00, 0x00, 0x05])).toOption =
      some { year := 2024, month := 12, day := 4, hour := 10, minute := 30, second := 0,
             millisecond := 0, weekday := 5 } ∧
    bytes #[0, 0x19, 0x24, 0x12, 0x04, 0x10, 0x30, 0x00, 0x00, 0x05] ≠
      bytes #[0xab, 0xcd, 0x24, 0x12, 0x04, 0x10, 0x30, 0x00, 0x00, 0x05] := by
  decide +kernel

/-- The correlation prefix reader returns only the reference: the PDU type, the
    reserved word and everything after offset 6 are unread. -/
theorem S7.decodePduReference_not_injective :
    (S7.decodePduReference (bytes #[0x32, 1, 0, 0, 0, 7])).toOption = some 7 ∧
      (S7.decodePduReference (bytes #[0x32, 3, 9, 9, 0, 7, 0xff])).toOption = some 7 ∧
      bytes #[0x32, 1, 0, 0, 0, 7] ≠ bytes #[0x32, 3, 9, 9, 0, 7, 0xff] := by
  decide +kernel

/-- The block-count reply accepts its seven entries in any order. -/
theorem S7.decodeBlockCounts_not_injective :
    (S7.decodeBlockCounts (bytes #[0x30, 0x38, 0, 1, 0x30, 0x41, 0, 2, 0x30, 0x42, 0, 0,
        0x30, 0x43, 0, 0, 0x30, 0x44, 0, 0, 0x30, 0x45, 0, 0, 0x30, 0x46, 0, 0])).toOption =
      some { organizationBlocks := 1, dataBlocks := 2 } ∧
    (S7.decodeBlockCounts (bytes #[0x30, 0x41, 0, 2, 0x30, 0x38, 0, 1, 0x30, 0x42, 0, 0,
        0x30, 0x43, 0, 0, 0x30, 0x44, 0, 0, 0x30, 0x45, 0, 0, 0x30, 0x46, 0, 0])).toOption =
      some { organizationBlocks := 1, dataBlocks := 2 } ∧
    bytes #[0x30, 0x38, 0, 1, 0x30, 0x41, 0, 2, 0x30, 0x42, 0, 0,
        0x30, 0x43, 0, 0, 0x30, 0x44, 0, 0, 0x30, 0x45, 0, 0, 0x30, 0x46, 0, 0] ≠
      bytes #[0x30, 0x41, 0, 2, 0x30, 0x38, 0, 1, 0x30, 0x42, 0, 0,
        0x30, 0x43, 0, 0, 0x30, 0x44, 0, 0, 0x30, 0x45, 0, 0, 0x30, 0x46, 0, 0] := by
  decide +kernel

/-- Block information leaves byte 0 (among others) unread, and its name fields
    drop trailing NUL and space padding alike. -/
theorem S7.decodeBlockInfo_not_injective :
    (S7.decodeBlockInfo (ByteArray.mk (Array.replicate 78 0))).toOption =
      (S7.decodeBlockInfo (ByteArray.mk (#[1] ++ Array.replicate 77 0))).toOption ∧
    (S7.decodeBlockInfo (ByteArray.mk (Array.replicate 78 0))).toOption =
      (S7.decodeBlockInfo
        (ByteArray.mk (Array.replicate 42 0 ++ Array.replicate 8 0x20 ++
          Array.replicate 28 0))).toOption ∧
    (S7.decodeBlockInfo (ByteArray.mk (Array.replicate 78 0))).toOption.isSome ∧
    ByteArray.mk (Array.replicate 78 0) ≠ ByteArray.mk (#[1] ++ Array.replicate 77 0) ∧
    ByteArray.mk (Array.replicate 78 0) ≠
      ByteArray.mk (Array.replicate 42 0 ++ Array.replicate 8 0x20 ++ Array.replicate 28 0) := by
  decide +kernel

/-- The CPU-state parser maps every status byte other than 0x04 and 0x08 to
    `unknown`. -/
theorem S7.parseCpuState_not_injective :
    (S7.parseCpuState { id := 0x0424, index := 0, recordLength := 4, recordCount := 1,
                        data := bytes #[0, 0, 0, 1] }).toOption = some .unknown ∧
      (S7.parseCpuState { id := 0x0424, index := 0, recordLength := 4, recordCount := 1,
                          data := bytes #[0, 0, 0, 2] }).toOption = some .unknown ∧
      bytes #[0, 0, 0, 1] ≠ bytes #[0, 0, 0, 2] := by
  decide +kernel

/-- A force-table entry's value byte is read only up to zero/non-zero, and its last
    word is not read. -/
theorem S7.decodeForceTable_not_injective :
    (S7.decodeForceTable { id := 0x0025, index := 0, recordLength := 8, recordCount := 1,
                           data := bytes #[0, 0x84, 0, 0, 3, 1, 0, 0] }).toOption =
      some #[{ areaCode := 0x84, byteOffset := 0, bit := 3, value := true }] ∧
      (S7.decodeForceTable { id := 0x0025, index := 0, recordLength := 8, recordCount := 1,
                             data := bytes #[0, 0x84, 0, 0, 3, 2, 0xff, 0xff] }).toOption =
      some #[{ areaCode := 0x84, byteOffset := 0, bit := 3, value := true }] ∧
      bytes #[0, 0x84, 0, 0, 3, 1, 0, 0] ≠ bytes #[0, 0x84, 0, 0, 3, 2, 0xff, 0xff] := by
  decide +kernel

/-- STRING does not read its unused capacity. -/
theorem Value.decodeString_not_injective :
    (Value.decodeString (bytes #[2, 1, 0x41, 0])).toOption = some "A" ∧
      (Value.decodeString (bytes #[2, 1, 0x41, 0x7f])).toOption = some "A" ∧
      bytes #[2, 1, 0x41, 0] ≠ bytes #[2, 1, 0x41, 0x7f] := by
  decide +kernel

/-- WSTRING does not read its unused capacity. -/
theorem Value.decodeWString_not_injective :
    (Value.decodeWString (bytes #[0, 2, 0, 1, 0, 0x41, 0, 0])).toOption = some "A" ∧
      (Value.decodeWString (bytes #[0, 2, 0, 1, 0, 0x41, 0x12, 0x34])).toOption = some "A" ∧
      bytes #[0, 2, 0, 1, 0, 0x41, 0, 0] ≠ bytes #[0, 2, 0, 1, 0, 0x41, 0x12, 0x34] := by
  decide +kernel

/-- A bit read ignores the other seven bits of its byte. -/
theorem Value.getBit_not_injective :
    (Value.getBit (bytes #[0x01]) 0 0).toOption = some true ∧
      (Value.getBit (bytes #[0xff]) 0 0).toOption = some true ∧
      bytes #[0x01] ≠ bytes #[0xff] := by
  decide +kernel

/-- A counter word's bits 12–15 are not part of the value. -/
theorem Value.counterValue_not_injective :
    Value.counterValue 0x0111 = some 111 ∧ Value.counterValue 0x1111 = some 111 := by
  decide +kernel

/-- A timer word denotes its duration ambiguously: 100 × 10 ms and 10 × 100 ms are
    both 1000 ms, and bits 14–15 are not read. -/
theorem Value.timerMilliseconds_not_injective :
    Value.timerMilliseconds 0x0100 = some 1000 ∧ Value.timerMilliseconds 0x1010 = some 1000 ∧
      Value.timerMilliseconds 0x4100 = some 1000 := by
  decide +kernel

/-- The connection-confirm decoder is strict (`COTP.decodeConnectionConfirm_injective`),
    but the negotiated TPDU size is looked up with ISO 8073 last-duplicate semantics
    (`findLastParameter`), so distinct confirmations negotiate the same size: a
    single size parameter, the same after a called-TSAP parameter, and a duplicate
    whose last occurrence wins. -/
theorem COTP.negotiatedTpduSizeExponent_not_injective :
    (COTP.decodeConnectionConfirm (bytes #[9, 0xd0, 0, 1, 0, 2, 0, 0xc0, 1, 9]) >>=
        COTP.negotiatedTpduSizeExponent {}).toOption = some 9 ∧
      (COTP.decodeConnectionConfirm
          (bytes #[13, 0xd0, 0, 1, 0, 2, 0, 0xc2, 2, 1, 2, 0xc0, 1, 9]) >>=
        COTP.negotiatedTpduSizeExponent {}).toOption = some 9 ∧
      (COTP.decodeConnectionConfirm
          (bytes #[12, 0xd0, 0, 1, 0, 2, 0, 0xc0, 1, 10, 0xc0, 1, 9]) >>=
        COTP.negotiatedTpduSizeExponent {}).toOption = some 9 ∧
      bytes #[9, 0xd0, 0, 1, 0, 2, 0, 0xc0, 1, 9] ≠
        bytes #[13, 0xd0, 0, 1, 0, 2, 0, 0xc2, 2, 1, 2, 0xc0, 1, 9] ∧
      bytes #[9, 0xd0, 0, 1, 0, 2, 0, 0xc0, 1, 9] ≠
        bytes #[12, 0xd0, 0, 1, 0, 2, 0, 0xc0, 1, 10, 0xc0, 1, 9] := by
  decide +kernel

end LeanS7
