import LeanS7.Client

/-! Regression vectors taken from public Wireshark captures of a real Siemens S7-300
(`s7comm_reading_setting_plc_time`, `s7comm_reading_plc_status` and
`s7comm_downloading_block_db1`, `s7comm_program_blocklist_onlineview`) and from the CISA icsnpp-s7comm trace `snap7.pcap`; see `reports/real-s7-300-captures-2026-10-07.md` and
`integration/real_captures.py`). Each string is the S7 PDU exactly as captured. They
show what that PLC and engineering tool exchanged in those sessions; they do not
qualify any controller family or firmware. -/

namespace LeanS7.RealDeviceTests

open LeanS7

private def readClockRequest : String := "3207000007000008000400011204114701000a000000"
private def clockReply : String := "320700000700000c000e000112081287010100000000ff09000a00191408201159439124"
private def setClockAck : String := "320700000c00000c00040001120812870201000000000a000000"
private def szlRequest : String := "320700000300000800080001120411440100ff09000401320004"
private def szlReply : String := "320700000300000c0034000112081284010100000000ff090030013200040028000100040001000000010002000000005656bc04a3d58401d6b202000000000000000000000000000000"
private def szlRefused : String := "320700000c00000c000400011208128401010000d4020a000000"
private def downloadRequest : String := "320100000e00002000001a00010000000000095f30413030303031500d31303030353030303030343030"
private def downloadJob : String := "320100000100001200001b00000000000000095f3041303030303150"
private def fragmentReply : String := "320300000100000200e200001b0100de00fb70700101050a0001000001f400000000029147602bb5029147602bb5001c000000000190000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"
private def downloadEnded : String := "3203000007000001000000001c"
private def insertBlock : String := "320100000f00001a000028000000000000fd000a01003041303030303150055f494e5345"

private def listSfcRequest : String := "320700000500000800060001120411430200ff0900023044"
private def listSfcFollowUp : String := "320700000600000c00040001120812430201000000000a000000"

private def startUploadRequest : String := "320100000800001200001d00000000000000095f3042303030303041"
private def startUploadReply : String := "3203000008000010000000001d000100000000070730303030323136"
private def uploadFragmentReply : String := "320300000900000200dc00001e0000d800fb70700302070b0000000000d880000000003921002d9804ef6d80122c00000000000000901c031001010100001f0202040001210500140000019f003c01900027741553373330302f45543230304d2073746174696f6e5f310000504c435f31000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005354455020372023202020202020202020202020202020200000d1cc3152481400000000"
private def endUploadRequest : String := "320100000a00000800001f00000000000007"
private def endUploadReply : String := "320300000a000001000000001f"
private def startUploadRefused : String := "32020000150000000000d20c"

-- Replies to CPU-control and request-download jobs: the PLC's request-download and
-- insert-block (PI service 0x28) acknowledgements from `s7comm_downloading_block_db1`
-- (frames 44 and 59), and the stop (0x29) and cold-start (0x28) acknowledgements from the
-- CISA trace (frames 58 and 64). All are ACK_DATA.
private def requestDownloadReply : String := "320300000e000001000000001a"
private def insertBlockReply : String := "320300000f0000010000000028"
private def stopReply : String := "320300001c0000010000000029"
private def coldStartReply : String := "320300001f0000010000000028"

private def require (value : Bool) (label : String) : IO Unit :=
  unless value do throw <| IO.userError s!"real device vectors: {label}"

private def hexValue (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

private def hex (text : String) : ByteArray :=
  let rec go : List Char -> ByteArray -> ByteArray
    | high :: low :: rest, acc => go rest (acc.push (UInt8.ofNat (hexValue high * 16 + hexValue low)))
    | _, acc => acc
  go text.toList ByteArray.empty

/-- The same PDU sent as a plain ACK (PDU type 2) instead of ACK_DATA. -/
private def asAck (text : String) : ByteArray := (hex text).set! 1 S7.ackType

/-- The decoder rejected the response for its PDU type (offset 1). -/
private def rejectsPduType {α : Type} (result : Except DecodeError α) : Bool :=
  match result with
  | .error (.invalidField 1 _) => true
  | _ => false

private def sameBytes (result : Except S7.EncodeError ByteArray) (expected : String) : Bool :=
  match result with
  | .ok actual => actual == hex expected
  | .error _ => false

def run : IO Unit := do
  -- Requests the library builds are byte-identical to the real tool's.
  require (sameBytes (S7.encodeReadClock 0x0700) readClockRequest) "read clock request"
  require (sameBytes (S7.encodeReadSzl 0x0300 0x0132 4) szlRequest) "read SZL request"
  require (sameBytes (S7.encodeRequestDownload 0x0e00 .dataBlock 1 500 400) downloadRequest)
    "request download"
  require (sameBytes (S7.encodeDownloadEndedResponse 0x0700) downloadEnded) "download ended reply"
  require (sameBytes (S7.encodeInsertBlock 0x0f00 .dataBlock 1) insertBlock) "insert block"
  -- Block-list requests from the `s7comm_program_blocklist_onlineview` capture: the follow-up
  -- of a list-blocks-of-type exchange (group 3) carries the response method 0x12 and a
  -- twelve-byte parameter block, exactly like the SZL follow-ups.
  require (sameBytes (S7.encodeListBlocksOfType 0x0500 .systemFunction) listSfcRequest)
    "list blocks of type request"
  require (sameBytes (S7.encodeUserDataContinuation 0x0600 S7.blocksInfoGroup
    S7.listBlocksOfTypeSubfunction 1) listSfcFollowUp) "list blocks of type follow-up request"
  let fragment := hex fragmentReply
  -- ACK_DATA header (12) + two parameter bytes + length (2) + marker (2), then the payload.
  require (sameBytes (S7.encodeDownloadFragmentResponse 0x0100 false (fragment.extract 18 fragment.size))
    fragmentReply) "download fragment reply"
  -- The PLC's ten-byte clock reply decodes; Wednesday is weekday 4 (Sunday = 1).
  match S7.decodeUserDataResponse 0x0700 7 1 (hex clockReply) with
  | .error _ => throw <| IO.userError "real device vectors: clock reply rejected"
  | .ok response =>
    require (response.payload.size == 10) "clock payload is ten bytes"
    match S7.decodePlcDateTime response.payload with
    | .error _ => throw <| IO.userError "real device vectors: clock payload rejected"
    | .ok time =>
      require (time.year == 2014 && time.month == 8 && time.day == 20 && time.hour == 11 &&
        time.minute == 59 && time.second == 43 && time.millisecond == 912 && time.weekday == 4)
        "clock fields"
  -- A set-clock acknowledgement is return code 0x0a with no data.
  match S7.decodeUserDataResponse 0x0c00 7 2 (hex setClockAck) with
  | .ok response => require response.payload.isEmpty "set-clock acknowledgement carries no data"
  | .error _ => throw <| IO.userError "real device vectors: set-clock acknowledgement rejected"
  -- A genuine SZL reply is accepted; the PLC's error reply (0xd402) is rejected.
  match S7.decodeUserDataResponse 0x0300 4 1 (hex szlReply) with
  | .ok response =>
    match S7.decodeSzlFirst response with
    | .ok (id, index, rest) =>
      require (id == 0x0132 && index == 4) "SZL identity"
      require (rest.size == 44) "SZL fragment size"
      match S7.decodeSzl id index rest with
      | .ok szl =>
        let header := szl.recordLength == 40 && szl.recordCount == 1 && szl.data.size == 40
        require header "SZL record header"
      | .error _ => throw <| IO.userError "real device vectors: SZL did not decode"
    | .error _ => throw <| IO.userError "real device vectors: SZL first fragment rejected"
  | .error _ => throw <| IO.userError "real device vectors: SZL reply rejected"
  match S7.decodeUserDataResponse 0x0c00 4 1 (hex szlRefused) with
  | .ok _ => throw <| IO.userError "real device vectors: PLC error reply accepted"
  | .error _ => pure ()
  -- The PLC-sent download service job validates for data block 1.
  match S7.decodeJobPdu (hex downloadJob) with
  | .ok job =>
    match S7.validateDownloadServiceRequest job S7.downloadFunction .dataBlock 1 with
    | .ok _ => pure ()
    | .error _ => throw <| IO.userError "real device vectors: download service job rejected"
  | .error _ => throw <| IO.userError "real device vectors: download job did not decode"

  -- A real single-fragment upload of system data block 0 (216 bytes, upload id 7).
  require (sameBytes (S7.encodeStartUpload 0x0800 .systemDataBlock 0) startUploadRequest)
    "start upload request"
  require (sameBytes (S7.encodeUpload 0x0900 7) "320100000900000800001e00000000000007")
    "upload request"
  require (sameBytes (S7.encodeEndUpload 0x0a00 7) endUploadRequest) "end upload request"
  match S7.decodeResponse (hex startUploadReply) with
  | .ok response =>
    match S7.decodeStartUpload 0x0800 response with
    | .ok start => require (start.uploadId == 7 && start.loadSize == some 216) "start upload reply"
    | .error _ => throw <| IO.userError "real device vectors: start-upload reply rejected"
  | .error _ => throw <| IO.userError "real device vectors: start-upload reply did not decode"
  match S7.decodeResponse (hex uploadFragmentReply) with
  | .ok response =>
    match S7.decodeUploadFragment 0x0900 response with
    | .ok fragment => require (fragment.isLast && fragment.data.size == 216) "upload fragment"
    | .error _ => throw <| IO.userError "real device vectors: upload fragment rejected"
  | .error _ => throw <| IO.userError "real device vectors: upload reply did not decode"
  match S7.decodeResponse (hex endUploadReply) with
  | .ok response =>
    match S7.decodeEndUpload 0x0a00 response with
    | .ok _ => pure ()
    | .error _ => throw <| IO.userError "real device vectors: end-upload reply rejected"
  | .error _ => throw <| IO.userError "real device vectors: end-upload reply did not decode"
  -- The PLC's refusal (error 0xd20c) of a start-upload is rejected, not accepted as an upload.
  match S7.decodeResponse (hex startUploadRefused) with
  | .ok response =>
    match S7.decodeStartUpload 0x1500 response with
    | .ok _ => throw <| IO.userError "real device vectors: refused start-upload accepted"
    | .error _ => pure ()
  | .error _ => pure ()
  -- That refusal is a plain ACK; it must stay a PLC error, not a PDU-type error.
  require (match S7.decodeResponse (hex startUploadRefused) >>= S7.decodeStartUpload 0x1500 with
    | .error (.remoteFailure 10 _) => true | _ => false) "plain-ACK refusal reports the PLC error"

  -- The captured CPU-control and request-download acknowledgements are accepted.
  require ((S7.decodeResponse (hex requestDownloadReply) >>=
    S7.decodeRequestDownloadAck 0x0e00).toBool) "request-download acknowledgement"
  require ((S7.decodeResponse (hex insertBlockReply) >>=
    S7.decodePlcControl 0x0f00 S7.startFunction).toBool) "insert-block acknowledgement"
  require ((S7.decodeResponse (hex stopReply) >>=
    S7.decodePlcControl 0x1c00 S7.stopFunction).toBool) "stop acknowledgement"
  require ((S7.decodeResponse (hex coldStartReply) >>=
    S7.decodePlcControl 0x1f00 S7.startFunction).toBool) "cold-start acknowledgement"

  -- Apart from PLC control, an error-free reply is only accepted as ACK_DATA: the same
  -- captured replies sent as a plain ACK are rejected for their PDU type.
  require (rejectsPduType (S7.decodeResponse (asAck startUploadReply) >>=
    S7.decodeStartUpload 0x0800)) "start-upload reply as ACK"
  require (rejectsPduType (S7.decodeResponse (asAck uploadFragmentReply) >>=
    S7.decodeUploadFragment 0x0900)) "upload fragment as ACK"
  require (rejectsPduType (S7.decodeResponse (asAck endUploadReply) >>=
    S7.decodeEndUpload 0x0a00)) "end-upload reply as ACK"
  require (rejectsPduType (S7.decodeResponse (asAck requestDownloadReply) >>=
    S7.decodeRequestDownloadAck 0x0e00)) "request-download acknowledgement as ACK"
  -- PLC control is lenient: the command has already run, so the same acknowledgements
  -- sent as a plain ACK are still accepted.
  require ((S7.decodeResponse (asAck insertBlockReply) >>=
    S7.decodePlcControl 0x0f00 S7.startFunction).toBool) "insert-block acknowledgement as ACK"
  require ((S7.decodeResponse (asAck stopReply) >>=
    S7.decodePlcControl 0x1c00 S7.stopFunction).toBool) "stop acknowledgement as ACK"
  require ((S7.decodeResponse (asAck coldStartReply) >>=
    S7.decodePlcControl 0x1f00 S7.startFunction).toBool) "cold-start acknowledgement as ACK"
  IO.println "real device vectors passed"

end LeanS7.RealDeviceTests
