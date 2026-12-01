import LeanS7.Binary

namespace LeanS7.Value

inductive Error where
  | decode (error : DecodeError)
  | invalidBitIndex (index : Nat)
  | invalidMaximumLength (maximum limit : Nat)
  | valueTooLong (actual maximum : Nat)
  | invalidCharacter (codePoint : Nat)
  | invalidStringHeader (current maximum : Nat)
  | invalidUtf16 (offset : Nat) (message : String)
  deriving Repr, BEq

def maxStringLength : Nat := 254
def maxWStringLength : Nat := 16382

private def fromDecode (result : Except DecodeError α) : Except Error α :=
  result.mapError Error.decode

private def cursorAt (data : ByteArray) (offset : Nat) : Cursor :=
  { data, offset }

def getUInt8 (data : ByteArray) (offset : Nat := 0) : Except Error UInt8 := do
  let (value, _) ← fromDecode <| (cursorAt data offset).readUInt8
  return value

def getUInt16 (data : ByteArray) (offset : Nat := 0) : Except Error UInt16 := do
  let (value, _) ← fromDecode <| (cursorAt data offset).readUInt16BE
  return value

def getUInt32 (data : ByteArray) (offset : Nat := 0) : Except Error UInt32 := do
  let (value, _) ← fromDecode <| (cursorAt data offset).readUInt32BE
  return value

def getUInt64 (data : ByteArray) (offset : Nat := 0) : Except Error UInt64 := do
  let (value, _) ← fromDecode <| (cursorAt data offset).readUInt64BE
  return value

def getInt8 (data : ByteArray) (offset : Nat := 0) : Except Error Int8 :=
  UInt8.toInt8 <$> getUInt8 data offset

def getInt16 (data : ByteArray) (offset : Nat := 0) : Except Error Int16 :=
  UInt16.toInt16 <$> getUInt16 data offset

def getInt32 (data : ByteArray) (offset : Nat := 0) : Except Error Int32 :=
  UInt32.toInt32 <$> getUInt32 data offset

def getInt64 (data : ByteArray) (offset : Nat := 0) : Except Error Int64 :=
  UInt64.toInt64 <$> getUInt64 data offset

def getReal (data : ByteArray) (offset : Nat := 0) : Except Error Float32 :=
  Float32.ofBits <$> getUInt32 data offset

def getLReal (data : ByteArray) (offset : Nat := 0) : Except Error Float :=
  Float.ofBits <$> getUInt64 data offset

def getBit (data : ByteArray) (byteOffset bitIndex : Nat) : Except Error Bool := do
  if bitIndex >= 8 then
    throw (.invalidBitIndex bitIndex)
  let value ← getUInt8 data byteOffset
  let mask := UInt8.shiftLeft 1 (UInt8.ofNat bitIndex)
  return UInt8.land value mask != 0

def setBit (value : UInt8) (bitIndex : Nat) (enabled : Bool) : Except Error UInt8 := do
  if bitIndex >= 8 then
    throw (.invalidBitIndex bitIndex)
  let mask := UInt8.shiftLeft 1 (UInt8.ofNat bitIndex)
  return if enabled then UInt8.lor value mask else UInt8.land value mask.complement

def putUInt8 (value : UInt8) : ByteArray := bytes #[value]
def putUInt16 (value : UInt16) : ByteArray := uint16BE value
def putUInt32 (value : UInt32) : ByteArray := uint32BE value
def putUInt64 (value : UInt64) : ByteArray := uint64BE value
def putInt8 (value : Int8) : ByteArray := putUInt8 value.toUInt8
def putInt16 (value : Int16) : ByteArray := putUInt16 value.toUInt16
def putInt32 (value : Int32) : ByteArray := putUInt32 value.toUInt32
def putInt64 (value : Int64) : ByteArray := putUInt64 value.toUInt64
def putReal (value : Float32) : ByteArray := putUInt32 value.toBits
def putLReal (value : Float) : ByteArray := putUInt64 value.toBits

@[simp] theorem putUInt8_size (value : UInt8) : (putUInt8 value).size = 1 := by
  simp [putUInt8]

@[simp] theorem putUInt16_size (value : UInt16) : (putUInt16 value).size = 2 := by
  simp [putUInt16]

@[simp] theorem putUInt32_size (value : UInt32) : (putUInt32 value).size = 4 := by
  simp [putUInt32]

@[simp] theorem putUInt64_size (value : UInt64) : (putUInt64 value).size = 8 := by
  simp [putUInt64]

/-- Encoding and then reading an unsigned byte returns the original value. -/
theorem getUInt8_putUInt8 (value : UInt8) :
    getUInt8 (putUInt8 value) = .ok value := by
  have hread : Cursor.readUInt8 { data := putUInt8 value } =
      .ok (value, { data := putUInt8 value, offset := 1 }) := by
    rw [Cursor.readUInt8_of_lt _ (by simp [putUInt8])]
    congr 2 <;> simp [putUInt8, bytes]
  rw [getUInt8]
  change (do
    let result ← fromDecode (Cursor.readUInt8 { data := putUInt8 value })
    pure result.fst) = .ok value
  rw [hread]
  rfl

/-- Encoding and then reading an unsigned word returns the original value. -/
theorem getUInt16_putUInt16 (value : UInt16) :
    getUInt16 (putUInt16 value) = .ok value := by
  rw [getUInt16]
  change (do
    let result ← fromDecode (Cursor.readUInt16BE { data := uint16BE value })
    pure result.fst) = .ok value
  rw [readUInt16BE_uint16BE]
  rfl

/-- Encoding and then reading an unsigned double word returns the original
    value. -/
theorem getUInt32_putUInt32 (value : UInt32) :
    getUInt32 (putUInt32 value) = .ok value := by
  rw [getUInt32]
  change (do
    let result ← fromDecode (Cursor.readUInt32BE { data := uint32BE value })
    pure result.fst) = .ok value
  rw [readUInt32BE_uint32BE]
  rfl

/-- Encoding and then reading an unsigned quad word returns the original
    value. -/
theorem getUInt64_putUInt64 (value : UInt64) :
    getUInt64 (putUInt64 value) = .ok value := by
  rw [getUInt64]
  change (do
    let result ← fromDecode (Cursor.readUInt64BE { data := uint64BE value })
    pure result.fst) = .ok value
  rw [readUInt64BE_uint64BE]
  rfl

/-- Encoding and then reading a signed byte preserves its two's-complement
    value. -/
theorem getInt8_putInt8 (value : Int8) :
    getInt8 (putInt8 value) = .ok value := by
  rw [getInt8, putInt8, getUInt8_putUInt8]
  change Except.ok value.toUInt8.toInt8 = Except.ok value
  rw [Int8.toInt8_toUInt8]

/-- Encoding and then reading a signed word preserves its two's-complement
    value. -/
theorem getInt16_putInt16 (value : Int16) :
    getInt16 (putInt16 value) = .ok value := by
  rw [getInt16, putInt16, getUInt16_putUInt16]
  change Except.ok value.toUInt16.toInt16 = Except.ok value
  rw [Int16.toInt16_toUInt16]

/-- Encoding and then reading a signed double word preserves its
    two's-complement value. -/
theorem getInt32_putInt32 (value : Int32) :
    getInt32 (putInt32 value) = .ok value := by
  rw [getInt32, putInt32, getUInt32_putUInt32]
  change Except.ok value.toUInt32.toInt32 = Except.ok value
  rw [Int32.toInt32_toUInt32]

/-- Encoding and then reading a signed quad word preserves its two's-complement
    value. -/
theorem getInt64_putInt64 (value : Int64) :
    getInt64 (putInt64 value) = .ok value := by
  rw [getInt64, putInt64, getUInt64_putUInt64]
  change Except.ok value.toUInt64.toInt64 = Except.ok value
  rw [Int64.toInt64_toUInt64]

private def zeros (count : Nat) : ByteArray :=
  ByteArray.mk (Array.replicate count 0)

private def encodeLatin1 : List Char → Except Error (List UInt8)
  | [] => pure []
  | character :: rest => do
      let codePoint := character.toNat
      if codePoint > 0xff then
        throw (.invalidCharacter codePoint)
      return UInt8.ofNat codePoint :: (← encodeLatin1 rest)

def encodeString (maximum : Nat) (value : String) : Except Error ByteArray := do
  if maximum > maxStringLength then
    throw (.invalidMaximumLength maximum maxStringLength)
  let encoded := List.toByteArray (← encodeLatin1 value.toList)
  if encoded.size > maximum then
    throw (.valueTooLong encoded.size maximum)
  return bytes #[UInt8.ofNat maximum, UInt8.ofNat encoded.size] ++ encoded ++
    zeros (maximum - encoded.size)

def decodeString (data : ByteArray) (offset : Nat := 0) : Except Error String := do
  let cursor := cursorAt data offset
  let (maximum, cursor) ← fromDecode cursor.readUInt8
  let (current, cursor) ← fromDecode cursor.readUInt8
  if maximum.toNat > maxStringLength then
    throw (.invalidMaximumLength maximum.toNat maxStringLength)
  if current > maximum then
    throw (.invalidStringHeader current.toNat maximum.toNat)
  let (content, _) ← fromDecode <| cursor.readBytes maximum.toNat
  return String.ofList <| (content.extract 0 current.toNat).toList.map fun byte => Char.ofNat byte.toNat

private def encodeUtf16Char (character : Char) : List UInt16 :=
  let codePoint := character.toNat
  if codePoint < 0x10000 then
    [UInt16.ofNat codePoint]
  else
    let scalar := codePoint - 0x10000
    [UInt16.ofNat (0xd800 + scalar / 0x400), UInt16.ofNat (0xdc00 + scalar % 0x400)]

private def encodeUtf16 : List Char → List UInt16
  | [] => []
  | character :: rest => encodeUtf16Char character ++ encodeUtf16 rest

private def encodeUtf16Units : List UInt16 → ByteArray
  | [] => ByteArray.empty
  | unit :: rest => uint16BE unit ++ encodeUtf16Units rest

private def decodeUtf16Units : List UInt16 → Nat → Except Error (List Char)
  | [], _ => pure []
  | unit :: rest, offset =>
      let value := unit.toNat
      if value >= 0xd800 && value <= 0xdbff then
        match rest with
        | low :: tail => do
            let lowValue := low.toNat
            if lowValue < 0xdc00 || lowValue > 0xdfff then
              throw (.invalidUtf16 offset "high surrogate is not followed by a low surrogate")
            let codePoint := 0x10000 + (value - 0xd800) * 0x400 + (lowValue - 0xdc00)
            return Char.ofNat codePoint :: (← decodeUtf16Units tail (offset + 2))
        | [] => throw (.invalidUtf16 offset "trailing high surrogate")
      else if value >= 0xdc00 && value <= 0xdfff then
        throw (.invalidUtf16 offset "unpaired low surrogate")
      else
        return Char.ofNat value :: (← decodeUtf16Units rest (offset + 1))

private def readUtf16Units : Nat → Cursor → Except Error (List UInt16)
  | 0, _ => pure []
  | count + 1, cursor => do
      let (unit, cursor) ← fromDecode cursor.readUInt16BE
      return unit :: (← readUtf16Units count cursor)

def encodeWString (maximum : Nat) (value : String) : Except Error ByteArray := do
  if maximum > maxWStringLength then
    throw (.invalidMaximumLength maximum maxWStringLength)
  let units := encodeUtf16 value.toList
  if units.length > maximum then
    throw (.valueTooLong units.length maximum)
  return uint16BE (UInt16.ofNat maximum) ++ uint16BE (UInt16.ofNat units.length) ++
    encodeUtf16Units units ++ zeros ((maximum - units.length) * 2)

def decodeWString (data : ByteArray) (offset : Nat := 0) : Except Error String := do
  let cursor := cursorAt data offset
  let (maximum, cursor) ← fromDecode cursor.readUInt16BE
  let (current, cursor) ← fromDecode cursor.readUInt16BE
  if maximum.toNat > maxWStringLength then
    throw (.invalidMaximumLength maximum.toNat maxWStringLength)
  if current > maximum then
    throw (.invalidStringHeader current.toNat maximum.toNat)
  let units ← readUtf16Units current.toNat cursor
  let _ ← fromDecode <| cursor.readBytes (maximum.toNat * 2)
  return String.ofList (← decodeUtf16Units units 0)

/-- Successful STRING encoding reserves its entire declared capacity. -/
theorem encodeString_size (maximum : Nat) (value : String) (encoded : ByteArray)
    (h : encodeString maximum value = .ok encoded) : encoded.size = maximum + 2 := by
  unfold encodeString at h
  split at h
  · contradiction
  · cases he : encodeLatin1 value.toList with
    | error error => simp [he, bind, Except.bind] at h
    | ok characters =>
      simp only [he, bind, Except.bind, pure, Except.pure] at h
      split at h
      · contradiction
      · cases h
        simp only [ByteArray.size_append, bytes_size]
        change 2 + characters.toByteArray.size +
          (zeros (maximum - characters.toByteArray.size)).size = maximum + 2
        have hz (n : Nat) : (zeros n).size = n := by simp [zeros, ByteArray.size]
        rw [hz]
        omega

private theorem encodeUtf16Units_size (units : List UInt16) :
    (encodeUtf16Units units).size = units.length * 2 := by
  induction units with
  | nil => rfl
  | cons unit rest ih => simp [encodeUtf16Units, ih]; omega

/-- WSTRING reserves two bytes per declared UTF-16 code unit, including padding. -/
theorem encodeWString_size (maximum : Nat) (value : String) (encoded : ByteArray)
    (h : encodeWString maximum value = .ok encoded) : encoded.size = maximum * 2 + 4 := by
  unfold encodeWString at h
  split at h
  · contradiction
  · dsimp at h
    split at h
    · contradiction
    · simp only [pure, Except.pure] at h
      cases h
      simp only [ByteArray.size_append, uint16BE_size, encodeUtf16Units_size]
      have hz (n : Nat) : (zeros n).size = n := by simp [zeros, ByteArray.size]
      rw [hz]
      omega

theorem encodeString_capacity_bound (maximum : Nat) (value : String) (encoded : ByteArray)
    (h : encodeString maximum value = .ok encoded) : maximum ≤ maxStringLength := by
  unfold encodeString at h
  split at h
  · contradiction
  · omega

theorem encodeWString_capacity_bound (maximum : Nat) (value : String) (encoded : ByteArray)
    (h : encodeWString maximum value = .ok encoded) : maximum ≤ maxWStringLength := by
  unfold encodeWString at h
  split at h
  · contradiction
  · omega

/-- Empty STRING values ignore unused reserved bytes but still require their
    declared capacity to be present. -/
theorem decodeString_empty_surrounded (pre storage suffix : ByteArray) (maximum : UInt8)
    (hmax : maximum.toNat ≤ maxStringLength) (hstorage : maximum.toNat ≤ storage.size) :
    decodeString (pre ++ (putUInt8 maximum ++ (putUInt8 0 ++ (storage ++ suffix))))
      pre.size = .ok "" := by
  unfold decodeString
  simp only [cursorAt, putUInt8]
  rw [Cursor.readUInt8_append_byte]
  simp only [fromDecode, Except.mapError, bind, Except.bind]
  have hsecond := Cursor.readUInt8_append_byte (pre ++ bytes #[maximum]) (storage ++ suffix) 0
  simp only [ByteArray.size_append, bytes_size] at hsecond
  change Cursor.readUInt8 {
    data := (pre ++ bytes #[maximum]) ++ (bytes #[0] ++ (storage ++ suffix))
    offset := pre.size + 1 } = _ at hsecond
  rw [ByteArray.append_assoc] at hsecond
  rw [hsecond]
  have hcapacity : ¬ maxStringLength < maximum.toNat := by omega
  have havailable : maximum.toNat ≤
      pre.size + (1 + (1 + (storage.size + suffix.size))) - (pre.size + 1 + 1) := by omega
  simp [hcapacity, Cursor.readBytes, Cursor.remaining, havailable,
    pure, Except.pure, String.ofList_nil]

/-- The entire active STRING content is interpreted independently of bytes
    outside its declared storage, for arbitrary (including nonempty) content. -/
theorem decodeString_surrounded_content (pre content suffix : ByteArray) (maximum current : UInt8)
    (hmax : maximum.toNat ≤ maxStringLength) (hcurrent : current ≤ maximum)
    (hsize : content.size = maximum.toNat) :
    decodeString (pre ++ (putUInt8 maximum ++ (putUInt8 current ++ (content ++ suffix))))
      pre.size = .ok (String.ofList <|
        (content.extract 0 current.toNat).toList.map fun byte => Char.ofNat byte.toNat) := by
  unfold decodeString
  simp only [cursorAt, putUInt8]
  rw [Cursor.readUInt8_append_byte]
  simp only [fromDecode, Except.mapError, bind, Except.bind]
  have hsecond := Cursor.readUInt8_append_byte (pre ++ bytes #[maximum]) (content ++ suffix) current
  simp only [ByteArray.size_append, bytes_size] at hsecond
  change Cursor.readUInt8 {
    data := (pre ++ bytes #[maximum]) ++ (bytes #[current] ++ (content ++ suffix))
    offset := pre.size + 1 } = _ at hsecond
  rw [ByteArray.append_assoc] at hsecond
  rw [hsecond]
  have hcapacity : ¬ maximum.toNat > maxStringLength := by omega
  have hactive : ¬ current > maximum := by
    simp only [UInt8.le_iff_toNat_le] at hcurrent
    simp only [UInt8.lt_iff_toNat_lt]
    omega
  have hsingle : (#[maximum] : Array UInt8).size = 1 := rfl
  simp only [hsingle]
  simp only [hcapacity, hactive, ite_false]
  have hread := Cursor.readBytes_append ((pre ++ bytes #[maximum]) ++ bytes #[current]) content suffix
  simp only [ByteArray.size_append, bytes_size] at hread
  change Cursor.readBytes {
    data := ((pre ++ bytes #[maximum]) ++ bytes #[current]) ++ (content ++ suffix)
    offset := pre.size + 1 + 1 } content.size = _ at hread
  simp only [ByteArray.append_assoc] at hread
  rw [hsize] at hread
  rw [hread]
  rfl

/-- An empty WSTRING decodes independently of arbitrary unused storage and
    surrounding DB bytes. The capacity is in UTF-16 units, not characters. -/
theorem decodeWString_empty_surrounded (pre storage suffix : ByteArray) (maximum : UInt16)
    (hmax : maximum.toNat ≤ maxWStringLength) (hstorage : maximum.toNat * 2 ≤ storage.size) :
    decodeWString (pre ++ (uint16BE maximum ++ (uint16BE 0 ++ (storage ++ suffix))))
      pre.size = .ok "" := by
  unfold decodeWString
  simp only [cursorAt]
  rw [Cursor.readUInt16BE_append_uint16BE]
  simp only [fromDecode, Except.mapError, bind, Except.bind]
  have hsecond := Cursor.readUInt16BE_append_uint16BE (pre ++ uint16BE maximum)
    (storage ++ suffix) 0
  simp only [ByteArray.size_append, uint16BE_size] at hsecond
  rw [ByteArray.append_assoc] at hsecond
  rw [hsecond]
  have hcapacity : ¬ maxWStringLength < maximum.toNat := by omega
  have havailable : maximum.toNat * 2 ≤
      pre.size + (2 + (2 + (storage.size + suffix.size))) - (pre.size + 2 + 2) := by omega
  simp [hcapacity, readUtf16Units, Cursor.readBytes, Cursor.remaining, havailable,
    decodeUtf16Units, pure, Except.pure, String.ofList_nil]

/-- Actual empty STRING encoder/decoder composition, at arbitrary DB offsets. -/
theorem decodeString_encodeString_empty_surrounded (pre suffix : ByteArray) (maximum : Nat)
    (hmax : maximum ≤ maxStringLength) :
    (encodeString maximum "" >>= fun encoded =>
      decodeString (pre ++ (encoded ++ suffix)) pre.size) = .ok "" := by
  have hcapacity : ¬ maximum > maxStringLength := by omega
  have hencoded : encodeString maximum "" =
      .ok (putUInt8 (UInt8.ofNat maximum) ++ (putUInt8 0 ++ zeros maximum)) := by
    simp [encodeString, hcapacity, encodeLatin1, bind, Except.bind, pure, Except.pure]
    rfl
  rw [hencoded]
  simp only [bind, Except.bind]
  rw [ByteArray.append_assoc, ByteArray.append_assoc]
  apply decodeString_empty_surrounded
  · simp only [UInt8.toNat_ofNat']
    unfold maxStringLength at *
    omega
  · simp [zeros, ByteArray.size, UInt8.toNat_ofNat']
    omega

/-- Empty WSTRING round trips for every legal code-unit capacity. -/
theorem decodeWString_encodeWString_empty_surrounded (pre suffix : ByteArray) (maximum : Nat)
    (hmax : maximum ≤ maxWStringLength) :
    (encodeWString maximum "" >>= fun encoded =>
      decodeWString (pre ++ (encoded ++ suffix)) pre.size) = .ok "" := by
  have hcapacity : ¬ maximum > maxWStringLength := by omega
  have hencoded : encodeWString maximum "" =
      .ok (uint16BE (UInt16.ofNat maximum) ++ (uint16BE 0 ++ zeros (maximum * 2))) := by
    simp [encodeWString, hcapacity, encodeUtf16, encodeUtf16Units,
      pure, Except.pure, ByteArray.append_assoc]
  rw [hencoded]
  simp only [bind, Except.bind]
  rw [ByteArray.append_assoc, ByteArray.append_assoc]
  apply decodeWString_empty_surrounded
  · simp only [UInt16.toNat_ofNat']
    unfold maxWStringLength at *
    omega
  · simp [zeros, ByteArray.size, UInt16.toNat_ofNat']
    omega

private theorem encodeLatin1_valid (characters : List Char)
    (hvalid : ∀ character ∈ characters, character.toNat ≤ 255) :
    encodeLatin1 characters = .ok (characters.map (fun character => UInt8.ofNat character.toNat)) := by
  induction characters with
  | nil => rfl
  | cons character rest ih =>
    have hcharacter := hvalid character (by simp)
    have hrest : ∀ character ∈ rest, character.toNat ≤ 255 := by
      intro character h
      exact hvalid character (by simp [h])
    simp [encodeLatin1, show ¬ character.toNat > 255 by omega, ih hrest,
      bind, Except.bind, pure, Except.pure]

private theorem latin1_characters (characters : List Char)
    (hvalid : ∀ character ∈ characters, character.toNat ≤ 255) :
    (characters.map (fun character => UInt8.ofNat character.toNat)).map
      (fun byte => Char.ofNat byte.toNat) = characters := by
  rw [List.map_map]
  calc
    _ = characters.map id := by
      apply List.map_congr_left
      intro character h
      have hc := hvalid character h
      simp only [Function.comp_apply, UInt8.toNat_ofNat']
      rw [Nat.mod_eq_of_lt (by omega), Char.ofNat_toNat]
      rfl
    _ = characters := List.map_id _

/-- Every supported Latin-1 STRING, including nonempty values, round trips at
    arbitrary DB offsets and legal reserved capacities. -/
theorem decodeString_encodeString_surrounded (pre suffix : ByteArray) (maximum : Nat)
    (value : String) (hmax : maximum ≤ maxStringLength)
    (hfits : value.toList.length ≤ maximum)
    (hvalid : ∀ character ∈ value.toList, character.toNat ≤ 255) :
    (encodeString maximum value >>= fun encoded =>
      decodeString (pre ++ (encoded ++ suffix)) pre.size) = .ok value := by
  let content := (value.toList.map (fun character => UInt8.ofNat character.toNat)).toByteArray
  have hcontent : content.size = value.toList.length := by simp [content]
  have hcapacity : ¬ maximum > maxStringLength := by omega
  have hlength : ¬ content.size > maximum := by omega
  have hencoded : encodeString maximum value = .ok
      (putUInt8 (UInt8.ofNat maximum) ++ (putUInt8 (UInt8.ofNat content.size) ++
        (content ++ zeros (maximum - content.size)))) := by
    simp only [encodeString, hcapacity, ite_false, encodeLatin1_valid _ hvalid,
      bind, Except.bind]
    change (if content.size > maximum then _ else _) = _
    rw [ite_eq_right hlength]
    simp only [pure, Except.pure, putUInt8, bytes]
    congr 1
  have hm : (UInt8.ofNat maximum).toNat = maximum := by
    simp only [UInt8.toNat_ofNat']
    apply Nat.mod_eq_of_lt
    unfold maxStringLength at hmax
    omega
  have hc : (UInt8.ofNat content.size).toNat = content.size := by
    simp only [UInt8.toNat_ofNat']
    apply Nat.mod_eq_of_lt
    unfold maxStringLength at hmax
    omega
  rw [hencoded]
  simp only [bind, Except.bind]
  simp only [ByteArray.append_assoc]
  rw [← ByteArray.append_assoc (a := content)]
  rw [decodeString_surrounded_content pre (content ++ zeros (maximum - content.size)) suffix
    (UInt8.ofNat maximum) (UInt8.ofNat content.size) (by simpa [hm] using hmax)
    (by simp only [UInt8.le_iff_toNat_le, hm, hc]; omega)
    (by have hz : (zeros (maximum - content.size)).size = maximum - content.size := by
          simp only [zeros, ByteArray.size, Array.size_replicate]
        rw [ByteArray.size_append, hz, hm]
        omega)]
  rw [hc, ByteArray.extract_append_eq_left rfl]
  change Except.ok (String.ofList (content.toList.map (fun byte => Char.ofNat byte.toNat))) = _
  have hl : content.toList = value.toList.map (fun character => UInt8.ofNat character.toNat) := by
    rw [byteArray_toList_data]
    exact List.toList_data_toByteArray
  rw [hl, latin1_characters _ hvalid, String.ofList_toList]

/-- Every byte names a valid character: code points 0–255 are below the surrogates. -/
private theorem toNat_ofNat_byte (byte : UInt8) : (Char.ofNat byte.toNat).toNat = byte.toNat := by
  have hb := byte.toNat_lt
  have hvalid : byte.toNat.isValidChar := Or.inl (by omega)
  simp only [Char.ofNat, hvalid, dite_true, Char.ofNatAux, Char.toNat]
  rfl

private theorem fromDecode_ok {result : Except DecodeError α} {value : α} :
    fromDecode result = .ok value ↔ result = .ok value := by
  cases result <;> simp [fromDecode, Except.mapError]

/-- Latin-1 encoding inverts the byte-to-character mapping of `decodeString`. -/
private theorem encodeLatin1_bytes (content : List UInt8) :
    encodeLatin1 (content.map fun byte => Char.ofNat byte.toNat) = .ok content := by
  induction content with
  | nil => rfl
  | cons byte rest ih =>
    have hc := toNat_ofNat_byte byte
    have hb := byte.toNat_lt
    simp only [List.map_cons, encodeLatin1, hc, show ¬ byte.toNat > 255 by omega, ite_false, ih,
      bind, Except.bind, pure, Except.pure, UInt8.ofNat_toNat]

private theorem toList_toByteArray (data : ByteArray) : data.toList.toByteArray = data := by
  apply ByteArray.ext
  rw [List.data_toByteArray, byteArray_toList_data, Array.toArray_toList]

/-- Canonical decoding of a STRING: re-encoding a decoded value with the capacity
    from its header reproduces the header and the active characters exactly. The
    unused capacity after them is the only input the decoder ignores; the encoder
    writes zeros there. -/
theorem decodeString_canonical (data : ByteArray) (offset : Nat) (value : String)
    (h : decodeString data offset = .ok value) :
    ∃ maximum current : Nat, current ≤ maximum ∧ offset + 2 + maximum ≤ data.size ∧
      encodeString maximum value = .ok (data.extract offset (offset + 2 + current) ++
        ByteArray.mk (Array.replicate (maximum - current) 0)) := by
  unfold decodeString at h
  simp only [cursorAt, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at h
  repeat' (first | contradiction | split at h)
  all_goals first
    | (simp [fromDecode, Except.mapError] at ‹fromDecode _ = Except.ok _›; done)
    | skip
  rename_i x0 v0 e0 x1 v1 e1 hmax hcur x2 v2 e2
  rw [fromDecode_ok] at e0 e1 e2
  obtain ⟨l0, d0, n0⟩ := Cursor.readUInt8_value _ _ _ e0
  rw [n0] at e1
  obtain ⟨l1, d1, n1⟩ := Cursor.readUInt8_value _ _ _ e1
  rw [n1] at e2
  have s2 := Cursor.readBytes_size _ _ _ _ e2
  obtain ⟨p2, _⟩ := Cursor.readBytes_value _ _ _ _ e2
  simp only at l0 l1 d0 d1 p2
  have hext := s2
  rw [p2, ByteArray.size_extract] at hext
  simp only [UInt8.lt_iff_toNat_lt, Nat.not_lt] at hcur
  injection h with h
  subst h
  have hcontent : (v2.fst.extract 0 v1.fst.toNat) = data.extract (offset + 2) (offset + 2 + v1.fst.toNat) := by
    rw [p2, ByteArray.extract_extract]
    congr 1 <;> omega
  refine ⟨v0.fst.toNat, v1.fst.toNat, hcur, by omega, ?_⟩
  unfold encodeString
  rw [ite_eq_right hmax]
  simp only [String.toList_ofList, encodeLatin1_bytes, bind, Except.bind, pure, Except.pure,
    toList_toByteArray, hcontent]
  have hsize : (data.extract (offset + 2) (offset + 2 + v1.fst.toNat)).size = v1.fst.toNat := by
    rw [ByteArray.size_extract]; omega
  rw [hsize, ite_eq_right (by omega), UInt8.ofNat_toNat, UInt8.ofNat_toNat, ← d0, ← d1,
    show bytes #[data[offset], data[offset + 1]] = data.extract offset (offset + 2) from
      (ByteArray.extract_two data offset (by omega)).symm,
    ByteArray.extract_append_extract_of_le _ (by omega) (by omega)]
  rfl

private theorem decodeUtf16Units_encodeUtf16 (characters : List Char) (offset : Nat) :
    decodeUtf16Units (encodeUtf16 characters) offset = .ok characters := by
  induction characters generalizing offset with
  | nil => rfl
  | cons character rest ih =>
    have hvalid := character.valid
    simp only [UInt32.isValidChar, Char.toNat_val] at hvalid
    simp only [encodeUtf16, encodeUtf16Char]
    split
    · rename_i hsmall
      have hm : (UInt16.ofNat character.toNat).toNat = character.toNat := by
        rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hsmall]
      have hhigh : ¬ (character.toNat ≥ 0xd800 ∧ character.toNat ≤ 0xdbff) := by omega
      have hlow : ¬ (character.toNat ≥ 0xdc00 ∧ character.toNat ≤ 0xdfff) := by omega
      simp only [List.singleton_append]
      rw [decodeUtf16Units.eq_def]
      simp only [hm]
      simp [hhigh, hlow, ih, Char.ofNat_toNat,
        bind, Except.bind, pure, Except.pure]
    · rename_i hlarge
      have hupper : character.toNat < 0x110000 := by omega
      have hhi : (UInt16.ofNat (0xd800 + (character.toNat - 0x10000) / 0x400)).toNat =
          0xd800 + (character.toNat - 0x10000) / 0x400 := by
        rw [UInt16.toNat_ofNat']
        apply Nat.mod_eq_of_lt
        omega
      have hlo : (UInt16.ofNat (0xdc00 + (character.toNat - 0x10000) % 0x400)).toNat =
          0xdc00 + (character.toNat - 0x10000) % 0x400 := by
        rw [UInt16.toNat_ofNat']
        apply Nat.mod_eq_of_lt
        omega
      have hhigh : 0xd800 ≤ 0xd800 + (character.toNat - 0x10000) / 0x400 ∧
          0xd800 + (character.toNat - 0x10000) / 0x400 ≤ 0xdbff := by omega
      have hlow : ¬ (0xdc00 + (character.toNat - 0x10000) % 0x400 < 0xdc00 ∨
          0xdc00 + (character.toNat - 0x10000) % 0x400 > 0xdfff) := by omega
      have hpoint : 0x10000 + (character.toNat - 0x10000) / 0x400 * 0x400 +
          (character.toNat - 0x10000) % 0x400 = character.toNat := by omega
      simp only [List.cons_append, List.nil_append]
      rw [decodeUtf16Units]
      simp only [hhi, hlo]
      simp [hhigh, hlow, hpoint, ih, Char.ofNat_toNat,
        bind, Except.bind, pure, Except.pure]

private theorem toNat_ofNat_valid (n : Nat) (h : n.isValidChar) : (Char.ofNat n).toNat = n := by
  simp only [Char.ofNat, h, dite_true, Char.ofNatAux, Char.toNat]
  rfl

/-- UTF-16 encoding inverts `decodeUtf16Units`: the decoder accepts only well-formed
    units, and every accepted unit sequence is the encoding of what it decodes to. -/
private theorem encodeUtf16_decodeUtf16Units (units : List UInt16) (offset : Nat)
    (characters : List Char) (h : decodeUtf16Units units offset = .ok characters) :
    encodeUtf16 characters = units := by
  induction units, offset using decodeUtf16Units.induct generalizing characters
  case case1 =>
    simp only [decodeUtf16Units, pure, Except.pure, Except.ok.injEq] at h
    subst h
    rfl
  case case2 | case4 =>
    rw [decodeUtf16Units.eq_def] at h
    simp_all +zetaDelta [throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  case case5 =>
    rename_i unit rest offset value hhigh hlow
    rw [decodeUtf16Units.eq_def] at h
    simp only [value] at hhigh hlow
    simp only [hhigh, hlow, Bool.false_eq_true, ite_false, ite_true, throw, throwThe,
      MonadExceptOf.throw, reduceCtorEq] at h
  case case3 =>
    rename_i unit offset value hhigh low tail lowValue hlow ih
    rw [decodeUtf16Units.eq_def] at h
    simp only [value, lowValue] at hhigh hlow
    simp only [hhigh, ite_true, hlow, ite_false, bind, Except.bind, pure, Except.pure,
      Bool.false_eq_true] at h
    split at h
    · contradiction
    · rename_i rest hrest
      simp only [Except.ok.injEq] at h
      subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, not_or, Nat.not_lt]
        at hhigh hlow
      have hu := unit.toNat_lt
      have hl := low.toNat_lt
      have hvalid : (0x10000 + (unit.toNat - 0xd800) * 0x400 + (low.toNat - 0xdc00)).isValidChar :=
        Or.inr ⟨by omega, by omega⟩
      have hc := toNat_ofNat_valid _ hvalid
      simp only [encodeUtf16, encodeUtf16Char, hc, ih rest hrest]
      rw [ite_eq_right (by omega)]
      simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
      constructor
      · apply UInt16.toNat_inj.mp
        rw [UInt16.toNat_ofNat']
        omega
      · apply UInt16.toNat_inj.mp
        rw [UInt16.toNat_ofNat']
        omega
  case case6 =>
    rename_i unit rest offset value hhigh hlow ih
    rw [decodeUtf16Units.eq_def] at h
    simp only [value] at hhigh hlow
    simp only [hhigh, hlow, ite_false, bind, Except.bind, pure, Except.pure,
      Bool.false_eq_true] at h
    split at h
    · contradiction
    · rename_i decoded hrest
      simp only [Except.ok.injEq] at h
      subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Nat.not_le] at hhigh hlow
      have hu := unit.toNat_lt
      have hvalid : unit.toNat.isValidChar := by
        unfold Nat.isValidChar
        by_cases hs : unit.toNat < 0xd800
        · exact Or.inl hs
        · exact Or.inr ⟨by omega, by omega⟩
      have hc := toNat_ofNat_valid _ hvalid
      simp only [encodeUtf16, encodeUtf16Char, hc, ih decoded hrest, ite_eq_left hu,
        UInt16.ofNat_toNat, List.singleton_append]

private theorem readUtf16Units_encodeUtf16Units (units : List UInt16) (pre suffix : ByteArray) :
    readUtf16Units units.length {
      data := pre ++ (encodeUtf16Units units ++ suffix), offset := pre.size } = .ok units := by
  induction units generalizing pre with
  | nil => rfl
  | cons unit rest ih =>
    simp only [List.length_cons, readUtf16Units, encodeUtf16Units, ByteArray.append_assoc]
    rw [Cursor.readUInt16BE_append_uint16BE]
    simp only [fromDecode, Except.mapError, bind, Except.bind]
    have hrest := ih (pre ++ uint16BE unit)
    simp only [ByteArray.size_append, uint16BE_size, ByteArray.append_assoc] at hrest
    rw [hrest]
    rfl

/-- The units `readUtf16Units` returns are exactly the big-endian words it read. -/
private theorem readUtf16Units_extract (count : Nat) (cursor : Cursor) (units : List UInt16)
    (h : readUtf16Units count cursor = .ok units) :
    units.length = count ∧
      encodeUtf16Units units = cursor.data.extract cursor.offset (cursor.offset + 2 * count) := by
  induction count generalizing cursor units with
  | zero =>
    simp only [readUtf16Units, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, by simp [encodeUtf16Units]⟩
  | succ count ih =>
    simp only [readUtf16Units, bind, Except.bind, pure, Except.pure] at h
    split at h
    · contradiction
    · rename_i x0 v0 e0
      split at h
      · contradiction
      · rename_i x1 rest e1
        simp only [Except.ok.injEq] at h
        subst h
        rw [fromDecode_ok] at e0
        obtain ⟨l0, d0, n0⟩ := Cursor.readUInt16BE_value _ _ _ e0
        rw [n0] at e1
        obtain ⟨hlen, henc⟩ := ih _ _ e1
        simp only at henc
        refine ⟨by simp [hlen], ?_⟩
        simp only [encodeUtf16Units, henc, d0]
        rw [← ByteArray.extract_two_uint16BE _ _ (by omega),
          ByteArray.extract_append_extract_of_le _ (by omega) (by omega)]
        congr 1
        omega

/-- Canonical decoding of a WSTRING: re-encoding a decoded value with the capacity
    from its header reproduces the header and the active UTF-16 units exactly. The
    unused capacity after them is the only input the decoder ignores; the encoder
    writes zeros there. -/
theorem decodeWString_canonical (data : ByteArray) (offset : Nat) (value : String)
    (h : decodeWString data offset = .ok value) :
    ∃ maximum current : Nat, current ≤ maximum ∧ offset + 4 + 2 * maximum ≤ data.size ∧
      encodeWString maximum value = .ok (data.extract offset (offset + 4 + 2 * current) ++
        ByteArray.mk (Array.replicate ((maximum - current) * 2) 0)) := by
  unfold decodeWString at h
  simp only [cursorAt, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at h
  repeat' (first | contradiction | split at h)
  all_goals first
    | (simp [fromDecode, Except.mapError] at ‹fromDecode _ = Except.ok _›; done)
    | skip
  rename_i x0 v0 e0 x1 v1 e1 hmax hcur x2 v2 e2 x3 v3 e3 x4 v4 e4
  rw [fromDecode_ok] at e0 e1 e3
  obtain ⟨l0, d0, n0⟩ := Cursor.readUInt16BE_value _ _ _ e0
  rw [n0] at e1
  obtain ⟨l1, d1, n1⟩ := Cursor.readUInt16BE_value _ _ _ e1
  rw [n1] at e2 e3
  obtain ⟨hlen, henc⟩ := readUtf16Units_extract _ _ _ e2
  have s3 := Cursor.readBytes_size _ _ _ _ e3
  obtain ⟨p3, _⟩ := Cursor.readBytes_value _ _ _ _ e3
  simp only at l0 l1 d0 d1 henc p3
  have hext := s3
  rw [p3, ByteArray.size_extract] at hext
  simp only [UInt16.lt_iff_toNat_lt, Nat.not_lt] at hcur
  have hunits := encodeUtf16_decodeUtf16Units _ _ _ e4
  injection h with h
  subst h
  refine ⟨v0.fst.toNat, v1.fst.toNat, hcur, by omega, ?_⟩
  unfold encodeWString
  rw [ite_eq_right hmax]
  simp only [String.toList_ofList, hunits, hlen]
  rw [ite_eq_right (by omega)]
  simp only [pure, Except.pure, Except.ok.injEq]
  rw [UInt16.ofNat_toNat, UInt16.ofNat_toNat, henc, d0, d1,
    ← ByteArray.extract_two_uint16BE _ offset (by omega),
    ← ByteArray.extract_two_uint16BE _ (offset + 2) (by omega),
    ByteArray.extract_append_extract_of_le _ (by omega) (by omega),
    ByteArray.extract_append_extract_of_le _ (by omega) (by omega)]
  simp only [zeros]

/-- WSTRING capacity counts UTF-16 code units: supplementary characters use two. -/
def utf16Length (value : String) : Nat := (encodeUtf16 value.toList).length

/-- Actual WSTRING encoder/decoder composition for all Unicode scalar values,
    including supplementary-plane surrogate pairs, at arbitrary DB offsets. -/
theorem decodeWString_encodeWString_surrounded (pre suffix : ByteArray) (maximum : Nat)
    (value : String) (hmax : maximum ≤ maxWStringLength)
    (hfits : utf16Length value ≤ maximum) :
    (encodeWString maximum value >>= fun encoded =>
      decodeWString (pre ++ (encoded ++ suffix)) pre.size) = .ok value := by
  let units := encodeUtf16 value.toList
  have hcapacity : ¬ maximum > maxWStringLength := by omega
  have hlength : ¬ units.length > maximum := by
    change units.length ≤ maximum at hfits
    omega
  have hm : (UInt16.ofNat maximum).toNat = maximum := by
    rw [UInt16.toNat_ofNat']
    apply Nat.mod_eq_of_lt
    unfold maxWStringLength at hmax
    omega
  have hc : (UInt16.ofNat units.length).toNat = units.length := by
    rw [UInt16.toNat_ofNat']
    apply Nat.mod_eq_of_lt
    unfold maxWStringLength at hmax
    omega
  have hencoded : encodeWString maximum value = .ok
      (uint16BE (UInt16.ofNat maximum) ++ (uint16BE (UInt16.ofNat units.length) ++
        (encodeUtf16Units units ++ zeros ((maximum - units.length) * 2)))) := by
    simp only [encodeWString, hcapacity, ite_false]
    change (if units.length > maximum then _ else _) = _
    rw [ite_eq_right hlength]
    simp only [pure, Except.pure, ByteArray.append_assoc]
    rfl
  rw [hencoded]
  simp only [bind, Except.bind, ByteArray.append_assoc]
  unfold decodeWString
  simp only [cursorAt]
  rw [Cursor.readUInt16BE_append_uint16BE]
  simp only [fromDecode, Except.mapError, bind, Except.bind]
  have hsecond := Cursor.readUInt16BE_append_uint16BE
    (pre ++ uint16BE (UInt16.ofNat maximum))
    (encodeUtf16Units units ++ (zeros ((maximum - units.length) * 2) ++ suffix))
    (UInt16.ofNat units.length)
  simp only [ByteArray.size_append, uint16BE_size, ByteArray.append_assoc] at hsecond
  rw [hsecond]
  have hactive : ¬ UInt16.ofNat units.length > UInt16.ofNat maximum := by
    simp only [UInt16.lt_iff_toNat_lt, hc, hm]
    omega
  simp only [hm, hcapacity, hactive, ite_false, hc]
  have hread := readUtf16Units_encodeUtf16Units units
    ((pre ++ uint16BE (UInt16.ofNat maximum)) ++ uint16BE (UInt16.ofNat units.length))
    (zeros ((maximum - units.length) * 2) ++ suffix)
  simp only [ByteArray.size_append, uint16BE_size, ByteArray.append_assoc] at hread
  rw [hread]
  have hz : (zeros ((maximum - units.length) * 2)).size = (maximum - units.length) * 2 := by
    simp only [zeros, ByteArray.size, Array.size_replicate]
  have havailable : maximum * 2 ≤
      (pre ++ (uint16BE (UInt16.ofNat maximum) ++ (uint16BE (UInt16.ofNat units.length) ++
        (encodeUtf16Units units ++ (zeros ((maximum - units.length) * 2) ++ suffix))))).size -
          (pre.size + 2 + 2) := by
    simp only [ByteArray.size_append, uint16BE_size, encodeUtf16Units_size, hz]
    omega
  simp only [Cursor.readBytes, Cursor.remaining, havailable, ite_true]
  rw [decodeUtf16Units_encodeUtf16]
  simp only [pure, Except.pure, String.ofList_toList]

private theorem decodeWString_arbitrary_units (pre padding suffix : ByteArray)
    (maximum : UInt16) (units : List UInt16)
    (hmax : maximum.toNat ≤ maxWStringLength) (hfits : units.length ≤ maximum.toNat)
    (hpadding : (maximum.toNat - units.length) * 2 ≤ padding.size) :
    decodeWString (pre ++ (uint16BE maximum ++ (uint16BE (UInt16.ofNat units.length) ++
      (encodeUtf16Units units ++ (padding ++ suffix))))) pre.size =
      (decodeUtf16Units units 0).map String.ofList := by
  have hc : (UInt16.ofNat units.length).toNat = units.length := by
    rw [UInt16.toNat_ofNat']
    apply Nat.mod_eq_of_lt
    unfold maxWStringLength at hmax
    omega
  unfold decodeWString
  simp only [cursorAt]
  rw [Cursor.readUInt16BE_append_uint16BE]
  simp only [fromDecode, Except.mapError, bind, Except.bind]
  have hsecond := Cursor.readUInt16BE_append_uint16BE (pre ++ uint16BE maximum)
    (encodeUtf16Units units ++ (padding ++ suffix)) (UInt16.ofNat units.length)
  simp only [ByteArray.size_append, uint16BE_size, ByteArray.append_assoc] at hsecond
  rw [hsecond]
  have hcapacity : ¬ maximum.toNat > maxWStringLength := by omega
  have hactive : ¬ UInt16.ofNat units.length > maximum := by
    simp only [UInt16.lt_iff_toNat_lt, hc]
    omega
  simp only [hcapacity, hactive, ite_false, hc]
  have hread := readUtf16Units_encodeUtf16Units units
    ((pre ++ uint16BE maximum) ++ uint16BE (UInt16.ofNat units.length)) (padding ++ suffix)
  simp only [ByteArray.size_append, uint16BE_size, ByteArray.append_assoc] at hread
  rw [hread]
  have havailable : maximum.toNat * 2 ≤
      (pre ++ (uint16BE maximum ++ (uint16BE (UInt16.ofNat units.length) ++
        (encodeUtf16Units units ++ (padding ++ suffix))))).size - (pre.size + 2 + 2) := by
    simp only [ByteArray.size_append, uint16BE_size, encodeUtf16Units_size]
    omega
  simp only [Cursor.readBytes, Cursor.remaining, havailable, ite_true]
  cases decodeUtf16Units units 0 <;> rfl

private theorem encodeUtf16Units_foldr (units : List UInt16) :
    encodeUtf16Units units = units.foldr (fun unit rest => uint16BE unit ++ rest) ByteArray.empty := by
  induction units with
  | nil => rfl
  | cons unit rest ih => simp only [encodeUtf16Units, List.foldr_cons, ih]

/-- For arbitrary UTF-16 units, even malformed surrogate sequences, WSTRING
    interpretation and structured errors do not depend on prefix, reserved
    padding, or suffix bytes. Each input must contain its entire allocation. -/
theorem decodeWString_active_units_locality
    (pre₁ pre₂ padding₁ padding₂ suffix₁ suffix₂ : ByteArray)
    (maximum : UInt16) (units : List UInt16)
    (hmax : maximum.toNat ≤ maxWStringLength) (hfits : units.length ≤ maximum.toNat)
    (hpadding₁ : (maximum.toNat - units.length) * 2 ≤ padding₁.size)
    (hpadding₂ : (maximum.toNat - units.length) * 2 ≤ padding₂.size) :
    decodeWString (pre₁ ++ (uint16BE maximum ++ (uint16BE (UInt16.ofNat units.length) ++
      (units.foldr (fun unit rest => uint16BE unit ++ rest) ByteArray.empty ++
        (padding₁ ++ suffix₁))))) pre₁.size =
    decodeWString (pre₂ ++ (uint16BE maximum ++ (uint16BE (UInt16.ofNat units.length) ++
      (units.foldr (fun unit rest => uint16BE unit ++ rest) ByteArray.empty ++
        (padding₂ ++ suffix₂))))) pre₂.size := by
  rw [← encodeUtf16Units_foldr]
  rw [decodeWString_arbitrary_units pre₁ padding₁ suffix₁ maximum units hmax hfits hpadding₁,
    decodeWString_arbitrary_units pre₂ padding₂ suffix₂ maximum units hmax hfits hpadding₂]


/-- The three BCD digits in the low twelve bits of a counter or timer word, or `none` when a
    digit is above 9 (the word is then not a counter or timer value). -/
def bcd3 (word : UInt16) : Option Nat :=
  let ones := (word &&& 0xf).toNat
  let tens := ((word >>> 4) &&& 0xf).toNat
  let hundreds := ((word >>> 8) &&& 0xf).toNat
  if ones < 10 && tens < 10 && hundreds < 10 then some (hundreds * 100 + tens * 10 + ones)
  else none

/-- A counter word as read from the counter area: the count 0..999 in BCD in bits 0-11.
    Bits 12-15 are not part of the value. A CPU 315-2 DP returned `0x0111` for C#111. -/
def counterValue (word : UInt16) : Option Nat :=
  bcd3 word

/-- The time base of a timer word (S5TIME), from bits 12-13: 10 ms, 100 ms, 1 s or 10 s. -/
def timerBaseMs (word : UInt16) : Nat :=
  match ((word >>> 12) &&& 0x3).toNat with
  | 0 => 10
  | 1 => 100
  | 2 => 1000
  | _ => 10000

/-- A timer word (S5TIME) in milliseconds: the BCD value in bits 0-11 times the time base.
    A CPU 315-2 DP returned `0x2111` (111 x 1 s) for a timer loaded with S5T#111s. -/
def timerMilliseconds (word : UInt16) : Option Nat :=
  (bcd3 word).map (· * timerBaseMs word)

end LeanS7.Value
