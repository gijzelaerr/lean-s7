import LeanS7.Client

/-! Regression vectors from real controllers. Most come from lean-s7's own runs against
four physical S7-1200/1500 controllers in a remote lab on 2026-11-28 (`reports/real-controllers-2026-11-28.md`):
a CPU 1211C FW V4.7.4, a CPU 1511-1 PN FW V2.9.9, and two CPU 1512SP F-1 PN at FW V2.6.1
and V4.1.6, all with PUT/GET enabled. Each string is an S7 PDU exactly as captured;
the lab owner agreed to their publication. PDUs that carry a serial number or a station
name (SZL 0x001C) are left out. The CPU 1215C vectors further down come from a later run
in the same lab (`reports/real-s7-1200-v4.0-2026-12-01.md`), partly from python-snap7's
session. They show what those CPUs answered in those sessions and qualify nothing about
other CPUs or firmware. -/

namespace LeanS7.RealControllerTests

open LeanS7

-- Setup communication: the request asks for 480; the S7-1200 grants 240, the S7-1500 480.
private def setupRequest : String := "32010000000100080000f0000001000101e0"
private def setupReply1211 : String := "320300000001000800000000f0000001000100f0"
private def setupReply1500 : String := "320300000001000800000000f0000001000101e0"

-- SZL 0x0011 (order code). The S7-1500s put the boot loader (index 0x0081) last (#78).
private def orderCodeRequest : String := "320700000002000800080001120411440100ff09000400110000"
private def orderCode1211 : String := "320700000002000c0060000112081284010100000000ff09005c00110000001c0003000136455337203231312d31414534302d30584230200000000e2020000636455337203231312d31414534302d30584230200000000e2020000736455337203231312d31414534302d3058423020000056040704"
private def orderCode1511 : String := "320700000002000c0098000112081284010100000000ff09009400110000001c0005000136455337203531312d31414b30312d3041423020000000030000000636455337203531312d31414b30312d3041423020000000030000000720202020202020202020202020202020202020200000560209090080364553373935342d384c4330322d3041413020200000010000000081426f6f74204c6f61646572202020202020202020000056020201"
private def orderCode1512V26 : String := "320700000002000c0098000112081284010100000000ff09009400110000001c0005000136455337203531322d31534b30312d3041423020000000030000000636455337203531322d31534b30312d3041423020000000030000000720202020202020202020202020202020202020200000560206010080364553373935342d384c4530332d3041413020200000010000000081426f6f74204c6f61646572202020202020202020000056020201"
private def orderCode1512V41 : String := "320700000002000c0098000112081284010100000000ff09009400110000001c0005000136455337203531322d31534d30332d3041423020000000060000000636455337203531322d31534d30332d3041423020000000060000000720202020202020202020202020202020202020200000560401060080364553373935342d384c4530332d3041413020200000010000000081426f6f74204c6f61646572202020202020202020000056040203"

-- SZL 0x0424 (CPU state), all four in RUN.
private def cpuStateRequest : String := "320700000002000800080001120411440100ff09000404240000"
private def cpuState1211 : String := "320700000002000c0020000112081284010100000000ff09001c04240000001400010251ff0800000000000000000000000000000000"
private def cpuState1500 : String := "320700000002000c0020000112081284010100000000ff09001c04240000001400015102ff0800000000000000000000000000000000"

-- Refusals: SZL 0x0232 (protection) with 0xD401 on the CPU 1511, the clock with 0x8104.
private def protectionRefused : String := "320700000005000c000400011208128401010000d4010a000000"
private def clockRequest : String := "3207000000020008000400011204114701000a000000"
private def clockRefused : String := "320700000002000c00040001120812870100000081040a000000"

-- DB1 bytes 0..36 of the lab's read-only test DB, and a refused read (item code 0x05).
private def dbReadRequest : String := "320100000002000e00000401120a10020025000184000000"
private def dbReadReply : String := "3203000000020002002900000401ff040128000a00ff42f6e6664407cd710ff0abcd12341234567889abcdef7fffffff0000002a462d01"
private def dbReadBytes : String := "000a00ff42f6e6664407cd710ff0abcd12341234567889abcdef7fffffff0000002a462d01"
private def dbReadRefused : String := "320300000002000200040000040105000000"

-- A write of INT -321 to DB2 (scratch), its acknowledgement, and a refused write.
private def dbWriteRequest : String := "320100000002000e00060501120a1002000200028400000000040010febf"
private def dbWriteAck : String := "3203000000020002000100000501ff"
private def dbWriteRefused : String := "320300000002000200010000050105"

-- A CPU 1215C DC/DC/Rly FW V4.0 (2026-12-01, `reports/real-s7-1200-v4.0-2026-12-01.md`)
-- refuses the clock read (group 7), the block list (group 3, subfunction 1) and list blocks
-- of type (group 3, subfunction 2) with 0x8104. Unlike the CPUs above it did not echo the
-- request's group: python-snap7's requests (references 7-9) were answered under type/group
-- byte 0x84 (CPU functions) and subfunction 1.
private def clockRequest1215 : String := "3207000000070008000400011204114701000a000000"
private def clockRefused1215 : String := "320700000007000c00040001120812840100000081040a000000"
private def blockListRequest1215 : String := "3207000000080008000400011204114301000a000000"
private def blockListRefused1215 : String := "320700000008000c00040001120812840100000081040a000000"
private def blocksOfTypeRequest1215 : String := "320700000009000800060001120411430200ff0900023041"
private def blocksOfTypeRefused1215 : String := "320700000009000c00040001120812840100000081040a000000"
-- In two other sessions it refused a clock and a block-list request (reference 2, the first
-- request after setup) under type/group byte 0x80 (group 0) and subfunction 0xf0.
private def clockRequest1215Ref2 : String := "3207000000020008000400011204114701000a000000"
private def blockListRequest1215Ref2 : String := "3207000000020008000400011204114301000a000000"
private def groupZeroRefused1215 : String := "320700000002000c0004000112081280f000000081040a000000"

private def require (value : Bool) (label : String) : IO Unit :=
  unless value do throw <| IO.userError s!"real controller vectors: {label}"

private def hexValue (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

private def hex (text : String) : ByteArray :=
  let rec go : List Char -> ByteArray -> ByteArray
    | high :: low :: rest, acc => go rest (acc.push (UInt8.ofNat (hexValue high * 16 + hexValue low)))
    | _, acc => acc
  go text.toList ByteArray.empty

private def sameBytes (result : Except S7.EncodeError ByteArray) (expected : String) : Bool :=
  match result with
  | .ok actual => actual == hex expected
  | .error _ => false

private def szlOf (reference : UInt16) (reply : String) : Except DecodeError S7.Szl := do
  let response ← S7.decodeUserDataResponse reference 4 1 (hex reply)
  let (id, index, rest) ← S7.decodeSzlFirst response
  S7.decodeSzl id index rest

/-- The PLC's USER_DATA error code, in decimal as the client reports it, when the reply
    decodes to the parameter-error refusal (offset 20); `none` for any other outcome. -/
private def refusalCode (reference : UInt16) (group subfunction : UInt8) (reply : String) :
    Option String :=
  match S7.decodeUserDataResponse reference group subfunction (hex reply) with
  | .error (.remoteFailure 20 message) =>
    (message.dropPrefix? "USER_DATA request failed with code ").map (·.toString)
  | _ => none

/-- The same PDU sent as a plain ACK (PDU type 2) instead of ACK_DATA. -/
private def asAck (text : String) : ByteArray := (hex text).set! 1 S7.ackType

/-- The decoder rejected the response for its PDU type (offset 1). -/
private def rejectsPduType {α : Type} (result : Except DecodeError α) : Bool :=
  match result with
  | .error (.invalidField 1 _) => true
  | _ => false

private def pduLength (reply : String) : Option UInt16 :=
  match S7.decodeResponse (hex reply) with
  | .ok response =>
    match S7.decodeSetupCommunication 0x0001 response with
    | .ok setup => some setup.pduLength
    | .error _ => none
  | .error _ => none

private def checkOrderCode (reply code : String) (major minor patch : UInt8) (label : String) : IO Unit :=
  match szlOf 0x0002 reply >>= S7.parseOrderCode with
  | .ok order =>
    require (order.code == code && order.versionMajor == major && order.versionMinor == minor &&
      order.versionPatch == patch) label
  | .error _ => throw <| IO.userError s!"real controller vectors: {label}: order code rejected"

def run : IO Unit := do
  -- The requests the library builds are byte-identical to the captured ones.
  require (sameBytes (S7.encodeSetupCommunication 0x0001 { pduLength := 480 }) setupRequest)
    "setup communication request"
  require (sameBytes (S7.encodeReadSzl 0x0002 0x0011 0) orderCodeRequest) "order-code request"
  require (sameBytes (S7.encodeReadSzl 0x0002 0x0424 0) cpuStateRequest) "CPU-state request"
  require (sameBytes (S7.encodeReadClock 0x0002) clockRequest) "read clock request"
  require (sameBytes (S7.encodeDbRead 0x0002 { dbNumber := 1, start := 0, size := 37 }) dbReadRequest)
    "DB read request"
  require (sameBytes (S7.encodeDbWrite 0x0002 2 0 (hex "febf")) dbWriteRequest) "DB write request"

  -- The negotiated PDU sizes.
  require (pduLength setupReply1211 == some 240) "the S7-1200 grants a 240-byte PDU"
  require (pduLength setupReply1500 == some 480) "the S7-1500 grants a 480-byte PDU"

  -- Order codes and firmware versions, from the firmware record (index 0x0007).
  checkOrderCode orderCode1211 "6ES7 211-1AE40-0XB0" 4 7 4 "CPU 1211C V4.7.4"
  checkOrderCode orderCode1511 "6ES7 511-1AK01-0AB0" 2 9 9 "CPU 1511-1 PN V2.9.9, not the boot loader's V2.2.1"
  checkOrderCode orderCode1512V26 "6ES7 512-1SK01-0AB0" 2 6 1 "CPU 1512SP F-1 PN V2.6.1"
  checkOrderCode orderCode1512V41 "6ES7 512-1SM03-0AB0" 4 1 6 "CPU 1512SP F-1 PN V4.1.6, not V4.2.3"

  -- The CPU state reads RUN on both families.
  for (reply, label) in [(cpuState1211, "S7-1200"), (cpuState1500, "S7-1500")] do
    match szlOf 0x0002 reply >>= S7.parseCpuState with
    | .ok state => require (state == .running) s!"{label} reports RUN"
    | .error _ => throw <| IO.userError s!"real controller vectors: {label} CPU state rejected"

  -- Refused services are rejected, not accepted with an empty payload.
  require (refusalCode 0x0005 4 1 protectionRefused == some "54273") "protection SZL refused with 0xD401"
  require (refusalCode 0x0002 7 1 clockRefused == some "33028") "clock read refused with 0x8104"

  -- The CPU 1215C V4.0 refuses under group 4 or group 0, whatever the request's group and
  -- subfunction were. Each refusal is a PLC rejection with code 0x8104.
  require (sameBytes (S7.encodeReadClock 0x0007) clockRequest1215) "CPU 1215C clock request"
  require (sameBytes (S7.encodeListBlocks 0x0008) blockListRequest1215) "CPU 1215C block list request"
  require (sameBytes (S7.encodeListBlocksOfType 0x0009 .dataBlock) blocksOfTypeRequest1215)
    "CPU 1215C list-blocks-of-type request"
  require (refusalCode 0x0007 7 1 clockRefused1215 == some "33028") "CPU 1215C clock refusal is 0x8104"
  require (refusalCode 0x0008 3 1 blockListRefused1215 == some "33028")
    "CPU 1215C block list refusal is 0x8104"
  require (refusalCode 0x0009 3 2 blocksOfTypeRefused1215 == some "33028")
    "CPU 1215C list-blocks-of-type refusal is 0x8104"
  require (sameBytes (S7.encodeReadClock 0x0002) clockRequest1215Ref2) "CPU 1215C clock request, reference 2"
  require (sameBytes (S7.encodeListBlocks 0x0002) blockListRequest1215Ref2) "CPU 1215C block list request, reference 2"
  require (refusalCode 0x0002 7 1 groupZeroRefused1215 == some "33028")
    "CPU 1215C group-0 clock refusal is 0x8104"
  require (refusalCode 0x0002 3 1 groupZeroRefused1215 == some "33028")
    "CPU 1215C group-0 block list refusal is 0x8104"
  -- The relaxation is limited to a refusal with an empty data item, correlated by
  -- reference. Every variant that is not one stays a malformed reply (offset 15).
  let base := hex clockRefused1215
  let variants : List (String × ByteArray) := [
    ("zero error code", (base.set! 20 0).set! 21 0),
    ("success return code", (base.set! 22 0xff).set! 23 0x09),
    ("continuation flag", base.set! 19 1),
    ("request type nibble", base.set! 15 0x44)]
  for (label, packet) in variants do
    match S7.decodeUserDataResponse 0x0007 7 1 packet with
    | .error (.invalidField 15 _) => pure ()
    | _ => throw (IO.userError
      s!"real controller vectors: other-group reply with {label} not rejected as malformed")
  let withPayload := hex "320700000007000c00050001120812840100000081040a000001aa"
  match S7.decodeUserDataResponse 0x0007 7 1 withPayload with
  | .error (.invalidField 15 _) => pure ()
  | _ => throw (IO.userError
    "real controller vectors: other-group refusal with payload not rejected as malformed")
  match S7.decodeUserDataResponse 0x0006 7 1 base with
  | .error (.invalidField 4 _) => pure ()
  | _ => throw <| IO.userError "real controller vectors: uncorrelated other-group refusal not rejected"

  -- A DB read returns the captured bytes; a refused item (code 0x05) is rejected.
  match S7.decodeResponse (hex dbReadReply) >>= S7.decodeDbRead 0x0002 with
  | .ok data => require (data == hex dbReadBytes) "DB read data"
  | .error _ => throw <| IO.userError "real controller vectors: DB read reply rejected"
  match S7.decodeResponse (hex dbReadRefused) >>= S7.decodeDbRead 0x0002 with
  | .ok _ => throw <| IO.userError "real controller vectors: refused DB read accepted"
  | .error _ => pure ()

  -- A write is acknowledged with 0xff; a refused one (code 0x05) is rejected.
  match S7.decodeResponse (hex dbWriteAck) >>= S7.decodeDbWrite 0x0002 with
  | .ok _ => pure ()
  | .error _ => throw <| IO.userError "real controller vectors: write acknowledgement rejected"
  match S7.decodeResponse (hex dbWriteRefused) >>= S7.decodeDbWrite 0x0002 with
  | .ok _ => throw <| IO.userError "real controller vectors: refused write accepted"
  | .error _ => pure ()

  -- These controllers answer every error-free job with ACK_DATA; the same replies sent
  -- as a plain ACK are rejected for their PDU type.
  require (rejectsPduType (S7.decodeResponse (asAck setupReply1211) >>=
    S7.decodeSetupCommunication 0x0001)) "setup reply as ACK"
  require (rejectsPduType (S7.decodeResponse (asAck dbReadReply) >>= S7.decodeDbRead 0x0002))
    "DB read reply as ACK"
  require (rejectsPduType (S7.decodeResponse (asAck dbWriteAck) >>= S7.decodeDbWrite 0x0002))
    "write acknowledgement as ACK"
  IO.println "real controller vectors passed"

end LeanS7.RealControllerTests
