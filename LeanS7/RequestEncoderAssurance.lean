import LeanS7.Management
import LeanS7.Advanced

/-! Request encoders: every request the client sends decodes back, through the strict
job decoder (`decodeJob`) or USER_DATA request decoder (`decodeUserDataRequest`), to the
reference and the exact parameter and data sections the encoder was given, so the bytes
on the wire carry exactly those sections. The sections themselves are the layouts
python-snap7 sends; the conformance corpus and the native-client request comparisons
pin them byte for byte. -/

namespace LeanS7.S7

private theorem bytes_size (values : Array UInt8) : (bytes values).size = values.size := rfl

private theorem setPduType (a b c d x : UInt8) (rest : ByteArray) :
    (bytes #[a, b, c, d] ++ rest).set! 1 x = bytes #[a, x, c, d] ++ rest := by
  apply ByteArray.ext
  simp [bytes, ByteArray.set!, ByteArray.data_append]

private theorem getPduType (a b c d : UInt8) (rest : ByteArray) :
    (bytes #[a, b, c, d] ++ rest).get! 1 = b := by
  simp [bytes, ByteArray.get!, ByteArray.data_append, getElem!_def, Array.getElem?_append_left]

/-- A USER_DATA request decodes back to its reference and sections. -/
theorem decodeUserDataRequest_encodeUserDataHeader (reference : UInt16)
    (parameters data packet : ByteArray)
    (hparameters : parameters.size ≤ maxSectionSize)
    (hdata : data.size ≤ maxSectionSize)
    (hencode : encodeUserDataHeader reference parameters data = .ok packet) :
    decodeUserDataRequest packet = .ok (Job.mk reference parameters data) := by
  rw [encodeUserDataHeader, ite_eq_right (Nat.not_lt.mpr hparameters),
    ite_eq_right (Nat.not_lt.mpr hdata)] at hencode
  injection hencode with hpacket
  subst packet
  have hjob : encodeJob (Job.mk reference parameters data) =
      .ok (bytes #[protocolId, jobType, 0, 0] ++ uint16BE reference ++
        uint16BE (UInt16.ofNat parameters.size) ++ uint16BE (UInt16.ofNat data.size) ++
        parameters ++ data) := by
    rw [encodeJob, ite_eq_right (Nat.not_lt.mpr hparameters),
      ite_eq_right (Nat.not_lt.mpr hdata)]
    rfl
  have hdecode := decodeJob_encodeJob _ _ hparameters hdata hjob
  have hsize : ¬ (bytes #[protocolId, userDataType, 0, 0] ++ uint16BE reference ++
      uint16BE (UInt16.ofNat parameters.size) ++ uint16BE (UInt16.ofNat data.size) ++
      parameters ++ data).size < 2 := by
    simp [bytes]; omega
  simp only [ByteArray.append_assoc] at hdecode hsize ⊢
  rw [decodeUserDataRequest, ite_eq_right hsize, getPduType, setPduType]
  simpa using hdecode

/-- A job request with no data section decodes back to its reference and parameters,
    and is exactly the ten-byte header plus the parameters. -/
theorem decodeJob_of_encodeJob (reference : UInt16) (parameters packet : ByteArray)
    (hparameters : parameters.size ≤ maxSectionSize)
    (hencode : encodeJob (Job.mk reference parameters ByteArray.empty) = .ok packet) :
    decodeJob packet = .ok (Job.mk reference parameters ByteArray.empty) ∧
      packet.size = jobHeaderSize + parameters.size := by
  refine ⟨decodeJob_encodeJob _ _ hparameters (by simp [maxSectionSize]) hencode, ?_⟩
  simpa using encodedJob_size _ _ hencode

/-- The USER_DATA counterpart of `decodeJob_of_encodeJob`. -/
theorem decodeUserDataRequest_of_encode (reference : UInt16) (parameters data packet : ByteArray)
    (hparameters : parameters.size ≤ maxSectionSize) (hdata : data.size ≤ maxSectionSize)
    (hencode : encodeUserDataHeader reference parameters data = .ok packet) :
    decodeUserDataRequest packet = .ok (Job.mk reference parameters data) ∧
      packet.size = jobHeaderSize + parameters.size + data.size :=
  ⟨decodeUserDataRequest_encodeUserDataHeader _ _ _ _ hparameters hdata hencode,
    encodedUserDataHeader_size _ _ _ _ hencode⟩

theorem decimal5_ok (value : Nat) (digits : ByteArray) (h : decimal5 value = .ok digits) :
    digits.size = 5 ∧ value ≤ 99999 := by
  unfold decimal5 at h
  split at h
  · contradiction
  · injection h with h; subst h; exact ⟨rfl, by omega⟩

theorem decimal6_ok (value : Nat) (digits : ByteArray) (h : decimal6 value = .ok digits) :
    digits.size = 6 ∧ value ≤ 999999 := by
  unfold decimal6 at h
  split at h
  · contradiction
  · injection h with h; subst h; exact ⟨rfl, by omega⟩

/-! ### CPU control, compress and RAM-to-ROM (jobs without a block number) -/

theorem encodePlcStop_spec (reference : UInt16) (packet : ByteArray)
    (h : encodePlcStop reference = .ok packet) :
    decodeJob packet = .ok (Job.mk reference
      (bytes #[stopFunction, 0, 0, 0, 0, 0, 9] ++ "P_PROGRAM".toUTF8) ByteArray.empty) ∧
      packet.size = 26 := by
  have := decodeJob_of_encodeJob _ _ _ (by simp [maxSectionSize]; decide) h
  exact ⟨this.1, by rw [this.2]; decide⟩

theorem encodePlcHotStart_spec (reference : UInt16) (packet : ByteArray)
    (h : encodePlcHotStart reference = .ok packet) :
    decodeJob packet = .ok (Job.mk reference
      (bytes #[startFunction, 0, 0, 0, 0, 0, 0, 0xfd, 0, 0, 9] ++ "P_PROGRAM".toUTF8)
      ByteArray.empty) ∧ packet.size = 30 := by
  have := decodeJob_of_encodeJob _ _ _ (by simp [maxSectionSize]; decide) h
  exact ⟨this.1, by rw [this.2]; decide⟩

theorem encodePlcColdStart_spec (reference : UInt16) (packet : ByteArray)
    (h : encodePlcColdStart reference = .ok packet) :
    decodeJob packet = .ok (Job.mk reference
      (bytes #[startFunction, 0, 0, 0, 0, 0, 0, 0xfd, 0, 2, 0x43, 0x20, 9] ++
        "P_PROGRAM".toUTF8) ByteArray.empty) ∧ packet.size = 32 := by
  have := decodeJob_of_encodeJob _ _ _ (by simp [maxSectionSize]; decide) h
  exact ⟨this.1, by rw [this.2]; decide⟩

theorem encodeCompress_spec (reference : UInt16) (packet : ByteArray)
    (h : encodeCompress reference = .ok packet) :
    decodeJob packet = .ok (Job.mk reference
      (bytes #[startFunction, 0, 0, 0, 0, 0, 0, 0xfd, 0, 0, 5] ++ "_GARB".toUTF8)
      ByteArray.empty) ∧ packet.size = 26 := by
  have := decodeJob_of_encodeJob _ _ _ (by simp [maxSectionSize]; decide) h
  exact ⟨this.1, by rw [this.2]; decide⟩

theorem encodeCopyRamToRom_spec (reference : UInt16) (packet : ByteArray)
    (h : encodeCopyRamToRom reference = .ok packet) :
    decodeJob packet = .ok (Job.mk reference
      (bytes #[startFunction, 0, 0, 0, 0, 0, 0, 0xfd, 0, 2, 0x45, 0x50, 5] ++ "_MODU".toUTF8)
      ByteArray.empty) ∧ packet.size = 28 := by
  have := decodeJob_of_encodeJob _ _ _ (by simp [maxSectionSize]; decide) h
  exact ⟨this.1, by rw [this.2]; decide⟩

/-! ### Upload -/

theorem encodeUpload_spec (reference : UInt16) (uploadId : UInt8) (packet : ByteArray)
    (h : encodeUpload reference uploadId = .ok packet) :
    decodeJob packet = .ok (Job.mk reference
      (bytes #[uploadFunction, 0, 0, 0, 0, 0, 0, uploadId]) ByteArray.empty) ∧
      packet.size = 18 := by
  have := decodeJob_of_encodeJob _ _ _ (by simp [maxSectionSize]) h
  exact ⟨this.1, by rw [this.2]; rfl⟩

theorem encodeEndUpload_spec (reference : UInt16) (uploadId : UInt8) (packet : ByteArray)
    (h : encodeEndUpload reference uploadId = .ok packet) :
    decodeJob packet = .ok (Job.mk reference
      (bytes #[endUploadFunction, 0, 0, 0, 0, 0, 0, uploadId]) ByteArray.empty) ∧
      packet.size = 18 := by
  have := decodeJob_of_encodeJob _ _ _ (by simp [maxSectionSize]) h
  exact ⟨this.1, by rw [this.2]; rfl⟩

/-! ### Block services carrying a five-digit block number -/

theorem encodeStartUpload_spec (reference : UInt16) (blockType : BlockType) (number : Nat)
    (packet : ByteArray) (h : encodeStartUpload reference blockType number = .ok packet) :
    ∃ digits, decimal5 number = .ok digits ∧ digits.size = 5 ∧ number ≤ 99999 ∧
      decodeJob packet = .ok (Job.mk reference
        (bytes #[startUploadFunction, 0, 0, 0, 0, 0, 0, 0, 9, 0x5f, 0x30, blockType.code] ++
          digits ++ bytes #[0x41]) ByteArray.empty) ∧ packet.size = 28 := by
  unfold encodeStartUpload at h
  cases hd : decimal5 number with
  | error e => rw [hd] at h; cases h
  | ok digits =>
    rw [hd] at h
    have hsize := decimal5_ok _ _ hd
    have := decodeJob_of_encodeJob _ _ _
      (by simp [maxSectionSize, hsize.1]) h
    refine ⟨digits, rfl, hsize.1, hsize.2, this.1, ?_⟩
    rw [this.2]; simp [hsize.1, jobHeaderSize]

theorem encodeDeleteBlock_spec (reference : UInt16) (blockType : BlockType) (number : Nat)
    (packet : ByteArray) (h : encodeDeleteBlock reference blockType number = .ok packet) :
    ∃ digits, decimal5 number = .ok digits ∧ digits.size = 5 ∧ number ≤ 99999 ∧
      decodeJob packet = .ok (Job.mk reference
        (bytes #[startFunction, 0, 0, 0, 0, 0, 0, 0xfd, 0, 10, 1, 0, 0x30, blockType.code] ++
          digits ++ bytes #[0x42, 5] ++ "_DELE".toUTF8) ByteArray.empty) ∧
      packet.size = 36 := by
  unfold encodeDeleteBlock at h
  cases hd : decimal5 number with
  | error e => rw [hd] at h; cases h
  | ok digits =>
    rw [hd] at h
    have hsize := decimal5_ok _ _ hd
    have := decodeJob_of_encodeJob _ _ _
      (by simp [maxSectionSize, hsize.1]; decide) h
    refine ⟨digits, rfl, hsize.1, hsize.2, this.1, ?_⟩
    rw [this.2]; simp [hsize.1, jobHeaderSize]; decide

theorem encodeInsertBlock_spec (reference : UInt16) (blockType : BlockType) (number : Nat)
    (packet : ByteArray) (h : encodeInsertBlock reference blockType number = .ok packet) :
    ∃ digits, decimal5 number = .ok digits ∧ digits.size = 5 ∧ number ≤ 99999 ∧
      decodeJob packet = .ok (Job.mk reference
        (bytes #[startFunction, 0, 0, 0, 0, 0, 0, 0xfd, 0, 10, 1, 0, 0x30, blockType.code] ++
          digits ++ bytes #[0x50, 5] ++ "_INSE".toUTF8) ByteArray.empty) ∧
      packet.size = 36 := by
  unfold encodeInsertBlock at h
  cases hd : decimal5 number with
  | error e => rw [hd] at h; cases h
  | ok digits =>
    rw [hd] at h
    have hsize := decimal5_ok _ _ hd
    have := decodeJob_of_encodeJob _ _ _
      (by simp [maxSectionSize, hsize.1]; decide) h
    refine ⟨digits, rfl, hsize.1, hsize.2, this.1, ?_⟩
    rw [this.2]; simp [hsize.1, jobHeaderSize]; decide

theorem encodeRequestDownload_spec (reference : UInt16) (blockType : BlockType)
    (number loadSize mc7Size : Nat) (packet : ByteArray)
    (h : encodeRequestDownload reference blockType number loadSize mc7Size = .ok packet) :
    ∃ digits loadDigits mc7Digits,
      decimal5 number = .ok digits ∧ decimal6 loadSize = .ok loadDigits ∧
      decimal6 mc7Size = .ok mc7Digits ∧
      number ≤ 99999 ∧ loadSize ≤ 999999 ∧ mc7Size ≤ 999999 ∧
      decodeJob packet = .ok (Job.mk reference
        (bytes #[requestDownloadFunction, 0, 1, 0, 0, 0, 0, 0, 9, 0x5f, 0x30, blockType.code] ++
          digits ++ bytes #[0x50, 0x0d, 0x31] ++ loadDigits ++ mc7Digits) ByteArray.empty) ∧
      packet.size = 42 := by
  unfold encodeRequestDownload at h
  cases hd : decimal5 number with
  | error e => rw [hd] at h; cases h
  | ok digits =>
    cases hl : decimal6 loadSize with
    | error e => rw [hd, hl] at h; cases h
    | ok loadDigits =>
      cases hm : decimal6 mc7Size with
      | error e => rw [hd, hl, hm] at h; cases h
      | ok mc7Digits =>
        rw [hd, hl, hm] at h
        have h5 := decimal5_ok _ _ hd
        have hl6 := decimal6_ok _ _ hl
        have hm6 := decimal6_ok _ _ hm
        have := decodeJob_of_encodeJob _ _ _
          (by simp [maxSectionSize, h5.1, hl6.1, hm6.1]) h
        refine ⟨digits, loadDigits, mc7Digits, rfl, rfl, rfl, h5.2, hl6.2, hm6.2, this.1, ?_⟩
        rw [this.2]; simp [h5.1, hl6.1, hm6.1, jobHeaderSize]

/-! ### USER_DATA requests -/

theorem encodeReadSzl_spec (reference id index : UInt16) (packet : ByteArray)
    (h : encodeReadSzl reference id index = .ok packet) :
    decodeUserDataRequest packet = .ok (Job.mk reference
      (userDataParameters szlGroup readSzlSubfunction 0 false)
      (bytes #[0xff, octetTransportSize] ++ uint16BE 4 ++ uint16BE id ++ uint16BE index)) ∧
      packet.size = 26 := by
  have := decodeUserDataRequest_of_encode _ _ _ _
    (by simp [userDataParameters, maxSectionSize])
    (by simp [maxSectionSize]) h
  exact ⟨this.1, by rw [this.2]; simp [userDataParameters, jobHeaderSize]⟩

theorem encodeReadSzlContinuation_spec (reference : UInt16) (sequence : UInt8) (packet : ByteArray)
    (h : encodeReadSzlContinuation reference sequence = .ok packet) :
    decodeUserDataRequest packet = .ok (Job.mk reference
      (userDataParameters szlGroup readSzlSubfunction sequence true) (bytes #[0x0a, 0, 0, 0])) ∧
      packet.size = 26 := by
  have := decodeUserDataRequest_of_encode _ _ _ _
    (by simp [userDataParameters, maxSectionSize])
    (by simp [maxSectionSize]) h
  exact ⟨this.1, by rw [this.2]; simp [userDataParameters, jobHeaderSize]⟩

theorem encodeUserDataContinuation_spec (reference : UInt16) (group subfunction sequence : UInt8)
    (packet : ByteArray)
    (h : encodeUserDataContinuation reference group subfunction sequence = .ok packet) :
    decodeUserDataRequest packet = .ok (Job.mk reference
      (userDataParameters group subfunction sequence true) (bytes #[0x0a, 0, 0, 0])) ∧
      packet.size = 26 := by
  have := decodeUserDataRequest_of_encode _ _ _ _
    (by simp [userDataParameters, maxSectionSize])
    (by simp [maxSectionSize]) h
  exact ⟨this.1, by rw [this.2]; simp [userDataParameters, jobHeaderSize]⟩

theorem encodeReadClock_spec (reference : UInt16) (packet : ByteArray)
    (h : encodeReadClock reference = .ok packet) :
    decodeUserDataRequest packet = .ok (Job.mk reference
      (userDataParameters clockGroup readClockSubfunction 0 false) (bytes #[0x0a, 0, 0, 0])) ∧
      packet.size = 22 := by
  have := decodeUserDataRequest_of_encode _ _ _ _
    (by simp [userDataParameters, maxSectionSize])
    (by simp [maxSectionSize]) h
  exact ⟨this.1, by rw [this.2]; simp [userDataParameters, jobHeaderSize]⟩

theorem encodeSetClock_spec (reference : UInt16) (payload packet : ByteArray)
    (h : encodeSetClock reference payload = .ok packet) :
    payload.size = 10 ∧
    decodeUserDataRequest packet = .ok (Job.mk reference
      (userDataParameters clockGroup setClockSubfunction 0 false)
      (bytes #[0xff, octetTransportSize] ++ uint16BE 10 ++ payload)) ∧
      packet.size = 32 := by
  unfold encodeSetClock at h
  by_cases hp : payload.size = 10
  · rw [ite_eq_right (by simp [hp])] at h
    have := decodeUserDataRequest_of_encode _ _ _ _
      (by simp [userDataParameters, maxSectionSize])
      (by simp [maxSectionSize, hp]) h
    exact ⟨hp, this.1, by rw [this.2]; simp [userDataParameters, jobHeaderSize, hp]⟩
  · rw [ite_eq_left (by simp [hp])] at h; cases h

theorem encodeSetPassword_spec (reference : UInt16) (encodedPassword packet : ByteArray)
    (h : encodeSetPassword reference encodedPassword = .ok packet) :
    encodedPassword.size = 8 ∧
    decodeUserDataRequest packet = .ok (Job.mk reference
      (userDataParameters securityGroup enterPasswordSubfunction 0 false)
      (bytes #[0xff, octetTransportSize] ++ uint16BE 8 ++ encodedPassword)) ∧
      packet.size = 30 := by
  unfold encodeSetPassword at h
  by_cases hp : encodedPassword.size = 8
  · rw [ite_eq_right (by simp [hp])] at h
    have := decodeUserDataRequest_of_encode _ _ _ _
      (by simp [userDataParameters, maxSectionSize])
      (by simp [maxSectionSize, hp]) h
    exact ⟨hp, this.1, by rw [this.2]; simp [userDataParameters, jobHeaderSize, hp]⟩
  · rw [ite_eq_left (by simp [hp])] at h; cases h

theorem encodeClearPassword_spec (reference : UInt16) (packet : ByteArray)
    (h : encodeClearPassword reference = .ok packet) :
    decodeUserDataRequest packet = .ok (Job.mk reference
      (userDataParameters securityGroup clearPasswordSubfunction 0 false)
      (bytes #[0x0a, 0, 0, 0])) ∧ packet.size = 22 := by
  have := decodeUserDataRequest_of_encode _ _ _ _
    (by simp [userDataParameters, maxSectionSize])
    (by simp [maxSectionSize]) h
  exact ⟨this.1, by rw [this.2]; simp [userDataParameters, jobHeaderSize]⟩

theorem encodeListBlocks_spec (reference : UInt16) (packet : ByteArray)
    (h : encodeListBlocks reference = .ok packet) :
    decodeUserDataRequest packet = .ok (Job.mk reference
      (userDataParameters blocksInfoGroup listBlocksSubfunction 0 false)
      (bytes #[0x0a, 0, 0, 0])) ∧ packet.size = 22 := by
  have := decodeUserDataRequest_of_encode _ _ _ _
    (by simp [userDataParameters, maxSectionSize])
    (by simp [maxSectionSize]) h
  exact ⟨this.1, by rw [this.2]; simp [userDataParameters, jobHeaderSize]⟩

theorem encodeListBlocksOfType_spec (reference : UInt16) (blockType : BlockType) (packet : ByteArray)
    (h : encodeListBlocksOfType reference blockType = .ok packet) :
    decodeUserDataRequest packet = .ok (Job.mk reference
      (userDataParameters blocksInfoGroup listBlocksOfTypeSubfunction 0 false)
      (bytes #[0xff, octetTransportSize, 0, 2, 0x30, blockType.code])) ∧ packet.size = 24 := by
  have := decodeUserDataRequest_of_encode _ _ _ _
    (by simp [userDataParameters, maxSectionSize])
    (by simp [maxSectionSize]) h
  exact ⟨this.1, by rw [this.2]; simp [userDataParameters, jobHeaderSize]⟩

theorem encodeGetBlockInfo_spec (reference : UInt16) (blockType : BlockType) (number : Nat)
    (packet : ByteArray) (h : encodeGetBlockInfo reference blockType number = .ok packet) :
    ∃ digits, decimal5 number = .ok digits ∧ digits.size = 5 ∧ number ≤ 99999 ∧
      decodeUserDataRequest packet = .ok (Job.mk reference
        (userDataParameters blocksInfoGroup blockInfoSubfunction 0 false)
        (bytes #[0xff, octetTransportSize, 0, 8, 0x30, blockType.code] ++ digits ++
          bytes #[0x41])) ∧ packet.size = 30 := by
  unfold encodeGetBlockInfo at h
  cases hd : decimal5 number with
  | error e => rw [hd] at h; cases h
  | ok digits =>
    rw [hd] at h
    have hsize := decimal5_ok _ _ hd
    have h' : encodeUserDataHeader reference
        (userDataParameters blocksInfoGroup blockInfoSubfunction 0 false)
        (bytes #[0xff, octetTransportSize, 0, 8, 0x30, blockType.code] ++ digits ++
          bytes #[0x41]) = .ok packet := h
    have := decodeUserDataRequest_of_encode _ _ _ _
      (by simp [userDataParameters, maxSectionSize])
      (by simp [maxSectionSize, hsize.1]) h'
    refine ⟨digits, rfl, hsize.1, hsize.2, this.1, ?_⟩
    rw [this.2]; simp [userDataParameters, jobHeaderSize, hsize.1]

/-! ### Data-block shorthands and the download end acknowledgement -/

theorem encodeDbRead_eq (reference : UInt16) (range : DbRange) :
    encodeDbRead reference range = encodeAreaRead reference
      { area := .dataBlocks
        dbNumber := range.dbNumber
        start := range.start
        count := range.size } := rfl

theorem encodeDbWrite_eq (reference : UInt16) (dbNumber : UInt16) (start : Nat)
    (payload : ByteArray) :
    encodeDbWrite reference dbNumber start payload = encodeAreaWrite reference
      { area := .dataBlocks, dbNumber, start, count := payload.size } payload := rfl

theorem encodeDownloadEndedResponse_spec (reference : UInt16) (packet : ByteArray)
    (h : encodeDownloadEndedResponse reference = .ok packet) :
    decodeResponse packet = .ok (Response.mk ackDataType reference
      (bytes #[downloadEndedFunction]) ByteArray.empty 0 0) :=
  decodeResponse_encodeAckData _ _ _ _ (by simp [maxSectionSize])
    (by simp [maxSectionSize]) h

end LeanS7.S7
