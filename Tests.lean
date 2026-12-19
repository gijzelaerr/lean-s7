import LeanS7
import LeanS7.S7Conformance
import LeanS7.MutationTests
import LeanS7.ExpandedMutationTests
import LeanS7.MultiSemanticsTests
import LeanS7.StatefulFaultTests
import LeanS7.ValueCodecAssuranceTests
import LeanS7.RetryProgressTests
import LeanS7.WriteProvenanceTests
import LeanS7.UserDataCompletionTests
import LeanS7.TransportResourceTests
import LeanS7.HardCloseTests
import LeanS7.TimeoutTests
import LeanS7.OperationConformance
import LeanS7.ExtendedValueAssuranceTests
import LeanS7.ConnectionBudgetTests
import LeanS7.NonemptyStringAssuranceTests
import LeanS7.ClockCodecAssuranceTests
import LeanS7.BitUpdateAssuranceTests
import LeanS7.ValueConformance
import LeanS7.ConversationConformance
import LeanS7.MultiResponseAssuranceTests
import LeanS7.UserDataAssuranceTests
import LeanS7.SessionConformance
import LeanS7.SessionAssuranceTests
import LeanS7.AdvancedDecoderAssuranceTests
import LeanS7.ManagementConformance
import LeanS7.ValueDecoderAssuranceTests
import LeanS7.RetryBudgetTests
import LeanS7.CorrelationTests
import LeanS7.RealDeviceTests
import LeanS7.RealControllerTests
import LeanS7.RealS7300CounterTimerTests
import LeanS7.RealS7300UploadTests
import LeanS7.NativeRequestTests
import LeanS7.BatchingTests
import LeanS7.UserDataAssemblyTests
import LeanS7.DbLayoutConformance

open LeanS7

def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw <| IO.userError message

def isOkEq [BEq α] (result : Except ε α) (expected : α) : Bool :=
  match result with
  | .ok value => value == expected
  | .error _ => false

def testClientErrorCategories : IO Unit := do
  check (classifyClientError (ClientError.protocol "bad packet") == .protocol)
    "protocol error classification failed"
  check (classifyClientError (ClientError.plcRejected "denied") == .plcRejected)
    "PLC rejection classification failed"
  check (classifyClientError (ClientError.timeout "deadline") == .timeout)
    "timeout error classification failed"
  check (classifyClientError (ClientError.disconnected "closed") == .disconnected)
    "disconnected error classification failed"
  check (classifyClientError (ClientError.lifecycle "wrong state") == .lifecycle)
    "lifecycle error classification failed"
  check (isRetryableClientError (ClientError.timeout "deadline") &&
      isRetryableClientError (ClientError.disconnected "closed") &&
      !isRetryableClientError (ClientError.protocol "malformed") &&
      !isRetryableClientError (ClientError.plcRejected "denied") &&
      !isRetryableClientError (ClientError.invalidInput "bad argument"))
    "client retryability classification failed"
  let rejected ← try
    discard <| Client.connect {
      endpoint := .hostname "unused.invalid"
      rack := 8
    }
    pure false
  catch error =>
    pure (classifyClientError error == .invalidInput)
  check rejected "invalid client configuration did not raise a structured invalid-input error"

def testBinary : IO Unit := do
  let cursor : Cursor := { data := bytes #[0x12, 0x34, 0x56] }
  match cursor.readUInt16BE with
  | .ok (value, cursor) =>
      check (value == 0x1234) "big-endian UInt16 decoding failed"
      check (cursor.remaining == 1) "cursor did not advance"
  | .error err => throw <| IO.userError s!"unexpected binary decode error: {repr err}"

def testChunking : IO Unit := do
  check (Chunking.counts 0 10 == []) "empty transfer produced chunks"
  check (Chunking.counts 25 10 == [10, 10, 5]) "transfer chunk plan has gaps"
  check (Chunking.counts 20 10 == [10, 10]) "exact transfer produced an empty remainder"
  check (Chunking.counts 5 10 == [5]) "small transfer was not kept in one chunk"
  check (Chunking.counts 5 0 == []) "zero-capacity transfer produced chunks"

def testLifecycle : IO Unit := do
  check (Lifecycle.transition .connected .transportClosed == some .disconnected)
    "transport closure did not disconnect the lifecycle"
  check (Lifecycle.transition .disconnected .reconnected == some .connected)
    "reconnect did not restore the connected lifecycle"
  check (Lifecycle.transition .connected .reconnected == none)
    "connected lifecycle accepted a reconnect transition"
  check (Lifecycle.transition .closed .reconnected == none)
    "closed lifecycle accepted a reconnect transition"
  check (Lifecycle.transition .connected .disconnect == some .closed &&
      Lifecycle.transition .disconnected .disconnect == some .closed &&
      Lifecycle.transition .closed .disconnect == some .closed)
    "disconnect did not reach the terminal lifecycle state"

def testDownloadState : IO Unit := do
  let payload := bytes #[1, 2, 3, 4, 5]
  let start := Download.start payload
  check ((Download.nextFragment payload start 2).isNone)
    "download sent a fragment before acknowledgement"
  check ((Download.finish payload start).isNone)
    "download finished before acknowledgement"
  let some ready := Download.acknowledge start
    | throw <| IO.userError "download acknowledgement was rejected"
  check ((Download.acknowledge ready).isNone && (Download.finish payload ready).isNone)
    "download accepted a duplicate acknowledgement or early completion"
  check ((Download.nextFragment payload ready 0).isNone)
    "download accepted a zero-byte PDU budget"
  let some first := Download.nextFragment payload ready 2
    | throw <| IO.userError "first download fragment was rejected"
  let some second := Download.nextFragment payload first.after 2
    | throw <| IO.userError "second download fragment was rejected"
  let some last := Download.nextFragment payload second.after 2
    | throw <| IO.userError "final download fragment was rejected"
  check (first.chunk == bytes #[1, 2] && second.chunk == bytes #[3, 4] &&
      last.chunk == bytes #[5] &&
      first.chunk ++ second.chunk ++ last.chunk == payload)
    "download fragments did not cover the block exactly in order"
  check (first.after.phase == .awaitingFragment &&
      second.after.phase == .awaitingFragment && last.after.phase == .awaitingEnd)
    "download advanced to the wrong transfer phase"
  check ((Download.nextFragment payload last.after 2).isNone &&
      (Download.finish payload second.after).isNone)
    "download accepted an extra fragment or premature final response"
  let some completed := Download.finish payload last.after
    | throw <| IO.userError "completed download was rejected"
  check (completed.phase == .complete && completed.offset == payload.size &&
      (Download.nextFragment payload completed 2).isNone &&
      (Download.finish payload completed).isNone)
    "completed download accepted another transition"

def testUploadState : IO Unit := do
  let .ok ready := Upload.start 5 (some 5)
    | throw <| IO.userError "upload initialization failed"
  check (match Upload.start 5 (some 6) with | .error _ => true | _ => false)
    "upload accepted a declared length above its safety limit"
  check (match Upload.finish ready with | .error _ => true | _ => false)
    "upload completed before its final fragment"
  for fragment in #[
      { isLast := false, data := ByteArray.empty : S7.UploadFragment },
      { isLast := true, data := bytes #[1, 2] },
      { isLast := true, data := bytes #[1, 2, 3, 4, 5, 6] },
      { isLast := false, data := bytes #[1, 2, 3, 4, 5] }] do
    check (match Upload.accept ready fragment with | .error _ => true | _ => false)
      "upload accepted an empty continuation or inconsistent declared length"
  let .ok first := Upload.accept ready { isLast := false, data := bytes #[1, 2] }
    | throw <| IO.userError "first upload fragment was rejected"
  let .ok last := Upload.accept first.after { isLast := true, data := bytes #[3, 4, 5] }
    | throw <| IO.userError "final upload fragment was rejected"
  check (first.after.phase == .receiving && last.after.phase == .awaitingEnd &&
      last.after.assembly.data == bytes #[1, 2, 3, 4, 5])
    "upload assembly changed byte order or phase"
  check (match Upload.accept last.after { isLast := true, data := bytes #[6] } with
    | .error _ => true | _ => false) "upload accepted another fragment after the final fragment"
  let .ok completed := Upload.finish last.after
    | throw <| IO.userError "upload END acknowledgement was rejected"
  check (completed.phase == .complete &&
      (match Upload.finish completed with | .error _ => true | _ => false))
    "completed upload accepted another completion"
  let .ok legacy := Upload.start 5 none
    | throw <| IO.userError "upload with no declared length was rejected"
  check (match Upload.accept legacy { isLast := true, data := bytes #[1, 2, 3, 4, 5, 6] } with
    | .error _ => true | _ => false) "legacy upload exceeded the cumulative safety limit"
  let .ok exact := Upload.accept legacy { isLast := true, data := bytes #[1, 2, 3, 4, 5] }
    | throw <| IO.userError "upload rejected its exact cumulative safety limit"
  check (exact.after.assembly.data.size == 5) "bounded upload truncated its final fragment"

def testUploadResponseValidation : IO Unit := do
  let start : S7.Response := {
    pduType := S7.ackDataType, reference := 1,
    parameters := bytes #[0x1d, 0, 0, 0, 0, 0, 0, 0x78, 0, 0, 0] ++ "00123".toUTF8,
    data := ByteArray.empty, errorClass := 0, errorCode := 0
  }
  check (isOkEq (S7.decodeStartUpload 1 start) { uploadId := 0x78, loadSize := some 123 })
    "start-upload decoded the ID or length incorrectly"
  check (isOkEq (S7.decodeStartUpload 1 { start with parameters := start.parameters.extract 0 8 })
      { uploadId := 0x78, loadSize := none }) "legacy start-upload form was rejected"
  for size in #[0, 7, 9, 11, 15, 17] do
    let params := if size == 17 then start.parameters ++ bytes #[0] else start.parameters.extract 0 size
    check (match S7.decodeStartUpload 1 { start with parameters := params } with
      | .error _ => true | _ => false) "start-upload accepted a malformed parameter length"
  check (match S7.decodeStartUpload 1 { start with data := bytes #[1] } with
    | .error _ => true | _ => false) "start-upload accepted unexpected data"
  check (match S7.decodeStartUpload 1
      { start with parameters := start.parameters.extract 0 11 ++ "00x23".toUTF8 } with
    | .error _ => true | _ => false) "start-upload accepted a nondecimal length"
  for flag in #[2, 0xff] do
    check (match S7.decodeUploadFragment 1 {
        start with parameters := bytes #[0x1e, flag], data := bytes #[0, 2, 0, 0xfb, 1, 2] } with
      | .error _ => true | _ => false) "upload accepted an invalid continuation flag"

def testTPKTRoundTrip : IO Unit := do
  let frame : TPKT.Frame := { payload := bytes #[2, 0xf0, 0x80, 0xde, 0xad] }
  match TPKT.encode frame with
  | .error err => throw <| IO.userError s!"unexpected TPKT encode error: {repr err}"
  | .ok encoded =>
      check (encoded == bytes #[3, 0, 0, 9, 2, 0xf0, 0x80, 0xde, 0xad]) "unexpected TPKT wire encoding"
      check (match TPKT.decode encoded with | .ok decoded => decoded == frame | .error _ => false)
        "TPKT round trip failed"

def testTPKTRejectsMalformedFrames : IO Unit := do
  check (match TPKT.decode (bytes #[4, 0, 0, 4]) with | .error _ => true | _ => false)
    "invalid TPKT version was accepted"
  check (match TPKT.decode (bytes #[3, 0, 0, 8, 0xaa]) with | .error _ => true | _ => false)
    "invalid TPKT length was accepted"
  check (match TPKT.decode (bytes #[3, 0, 0, 6, 0xaa, 0xbb]) with
    | .error _ => true | _ => false) "undersized TPKT frame was accepted"

def testTPKTIgnoresReservedInput : IO Unit := do
  let expected : TPKT.Frame := { payload := bytes #[2, 0xf0, 0x80] }
  check (isOkEq (TPKT.decode (bytes #[3, 0xff, 0, 7, 2, 0xf0, 0x80])) expected)
    "TPKT reserved byte was not ignored on input"

def testTPKTSizeBoundary : IO Unit := do
  let minimumPayloadSize := TPKT.minFrameSize - TPKT.headerSize
  let minimumFrame : TPKT.Frame := {
    payload := ByteArray.mk (Array.replicate minimumPayloadSize 0xaa)
  }
  match TPKT.encode minimumFrame with
  | .error err => throw <| IO.userError s!"minimum-size TPKT frame was rejected: {repr err}"
  | .ok encoded =>
      check (encoded.size == TPKT.minFrameSize) "minimum-size TPKT frame has the wrong size"
      check (isOkEq (TPKT.decode encoded) minimumFrame) "minimum-size TPKT round trip failed"

  let undersizedFrame : TPKT.Frame := {
    payload := ByteArray.mk (Array.replicate (minimumPayloadSize - 1) 0xaa)
  }
  check (match TPKT.encode undersizedFrame with
    | .error (.frameTooSmall size minimum) =>
        size == TPKT.minFrameSize - 1 && minimum == TPKT.minFrameSize
    | .error _ | .ok _ => false) "undersized TPKT frame was encoded"

  let maximumPayloadSize := TPKT.maxFrameSize - TPKT.headerSize
  let maximumFrame : TPKT.Frame := {
    payload := ByteArray.mk (Array.replicate maximumPayloadSize 0xaa)
  }
  match TPKT.encode maximumFrame with
  | .error err => throw <| IO.userError s!"maximum-size TPKT frame was rejected: {repr err}"
  | .ok encoded =>
      check (encoded.size == TPKT.maxFrameSize) "maximum-size TPKT frame has the wrong size"
      check (isOkEq (TPKT.decode encoded) maximumFrame) "maximum-size TPKT round trip failed"

  let oversizedFrame : TPKT.Frame := {
    payload := ByteArray.mk (Array.replicate (maximumPayloadSize + 1) 0xaa)
  }
  check (match TPKT.encode oversizedFrame with
    | .error (.frameTooLarge size maximum) =>
        size == TPKT.maxFrameSize + 1 && maximum == TPKT.maxFrameSize
    | .error _ | .ok _ => false) "oversized TPKT frame was accepted"

def tpktEncodeErrorName : TPKT.EncodeError → String
  | .frameTooSmall _ _ => "frame-too-small"
  | .frameTooLarge _ _ => "frame-too-large"

def tpktDecodeErrorName : DecodeError → String
  | .unexpectedEnd _ _ _ => "unexpected-end"
  | .invalidField 0 _ => "invalid-version"
  | .invalidField 2 message =>
      if message.startsWith "invalid TPKT length" then
        "length-below-minimum"
      else
        "length-mismatch"
  | .remoteFailure _ _ => "other-decode-error"
  | .invalidField _ _ | .trailingBytes _ _ => "other-decode-error"

def testTPKTConformanceCorpus : IO Unit := do
  for test in Conformance.TPKT.encodeCases do
    let actual := TPKT.encode { payload := test.payload.materialize }
    let conforms := match test.expected, actual with
      | .accept expected, .ok packet => packet == expected.materialize
      | .reject expected, .error error => tpktEncodeErrorName error == expected
      | _, _ => false
    check conforms s!"TPKT encode conformance case failed: {test.id}"

  for test in Conformance.TPKT.decodeCases do
    let actual := TPKT.decode test.packet.materialize
    let conforms := match test.expected, actual with
      | .accept expected, .ok frame => frame.payload == expected.materialize
      | .reject expected, .error error => tpktDecodeErrorName error == expected
      | _, _ => false
    check conforms s!"TPKT decode conformance case failed: {test.id}"

def testCOTPConnectionRequest : IO Unit := do
  let encoded := COTP.encodeConnectionRequest {}
  let expected := bytes #[
    0x11, 0xe0, 0x00, 0x00, 0x00, 0x01, 0x00,
    0xc1, 0x02, 0x01, 0x00,
    0xc2, 0x02, 0x01, 0x02,
    0xc0, 0x01, 0x0a]
  check (encoded == expected) "unexpected COTP connection request encoding"
  let disconnect := COTP.encodeDisconnectRequest {
    destinationReference := 0x1234
    sourceReference := 0x5678
    reason := 0
  }
  check (disconnect == bytes #[0x06, 0x80, 0x12, 0x34, 0x56, 0x78, 0x00])
    "unexpected COTP disconnect request encoding"
  check (isOkEq (COTP.decodeDisconnectRequest disconnect) {
    destinationReference := 0x1234
    sourceReference := 0x5678
    reason := 0
  }) "COTP disconnect request round trip failed"
  check (match COTP.decodeDisconnectRequest (disconnect ++ bytes #[0]) with
    | .error _ => true
    | .ok _ => false) "trailing COTP disconnect byte was accepted"

  let request : COTP.ConnectionRequest := { sourceReference := 0x1234, classOption := 0 }
  let confirmation : COTP.ConnectionConfirm := {
    destinationReference := 0x1234
    sourceReference := 0x5678
    classOption := 0
    parameters := ByteArray.empty
  }
  check (isOkEq (COTP.validateConnectionConfirm request confirmation) ())
    "matching COTP connection confirmation was rejected"
  check (match COTP.validateConnectionConfirm request
      { confirmation with destinationReference := 0x4321 } with
    | .error _ => true
    | .ok _ => false) "uncorrelated COTP connection confirmation was accepted"
  check (match COTP.validateConnectionConfirm request
      { confirmation with classOption := 1 } with
    | .error _ => true
    | .ok _ => false) "wrong COTP transport class was accepted"

  let reorderedParameters := bytes #[0xc0, 1, 9, 0xc1, 2, 1, 0, 0xc0, 1, 10]
  match COTP.decodeParameters reorderedParameters with
  | .error err => throw <| IO.userError s!"could not decode COTP parameters: {repr err}"
  | .ok parameters =>
      check (COTP.findLastParameter parameters COTP.pduSizeParameter ==
        some (bytes #[10])) "last duplicate COTP parameter did not win"
  check (match COTP.decodeParameters (bytes #[0xc0, 2, 10]) with
    | .error _ => true
    | .ok _ => false) "truncated COTP parameter value was accepted"
  check (isOkEq (COTP.validateConnectionConfirm request
      { confirmation with parameters := reorderedParameters }) ())
    "reordered valid COTP negotiation parameters were rejected"
  check (isOkEq (COTP.negotiatedTpduSizeExponent request
      { confirmation with parameters := reorderedParameters }) 10)
    "negotiated COTP TPDU size did not use the last parameter"
  check (match COTP.validateConnectionConfirm request
      { confirmation with parameters := bytes #[0xc0, 2, 0, 10] } with
    | .error _ => true
    | .ok _ => false) "invalid COTP TPDU size parameter length was accepted"
  check (match COTP.validateConnectionConfirm request
      { confirmation with parameters := bytes #[0xc0, 1, 11] } with
    | .error _ => true
    | .ok _ => false) "larger-than-requested COTP TPDU size was accepted"
  check (isOkEq (COTP.validateDataPayloadBudget 10 480) ())
    "valid COTP/S7 payload budget was rejected"
  check (match COTP.validateDataPayloadBudget 8 480 with
    | .error _ => true
    | .ok _ => false) "oversized S7 PDU was accepted for a small COTP TPDU"

def testCOTPDataRoundTrip : IO Unit := do
  let pdu : COTP.Data := { payload := bytes #[0x32, 0x01, 0x00] }
  let encoded := COTP.encodeData pdu
  check (encoded == bytes #[2, 0xf0, 0x80, 0x32, 0x01, 0x00]) "unexpected COTP data encoding"
  check (match COTP.decodeData encoded with | .ok decoded => decoded == pdu | .error _ => false)
    "COTP data round trip failed"
  let segment : COTP.Data := { payload := bytes #[0x32], endOfTransmission := false }
  check (isOkEq (COTP.decodeData (COTP.encodeData segment)) segment)
    "segmented COTP data round trip failed"
  check (match COTP.decodeData (bytes #[3, 0xf0, 0x80, 0x32]) with
    | .error _ => true | .ok _ => false) "invalid COTP data header length was accepted"
  check (match COTP.decodeData (bytes #[2, 0xf0, 0x81, 0x32]) with
    | .error _ => true | .ok _ => false) "nonzero COTP TPDU number was accepted"
  let first : COTP.Data := {
    payload := bytes #[0x32, 0x03]
    endOfTransmission := false
  }
  let last : COTP.Data := { payload := bytes #[0xaa, 0xbb] }
  let (state, complete) := ({} : COTP.Reassembly).push first
  check (!complete && state.payload == first.payload)
    "non-final COTP segment completed or was not accumulated"
  let (state, complete) := state.push last
  check (complete && state.payload == first.payload ++ last.payload)
    "COTP segment reassembly lost order or completion"
  check (isOkEq (({ payload := first.payload, segments := 1 } : COTP.Reassembly).pushBounded last 4)
      (state, true)) "exact reassembly budget was rejected"
  check (match ({} : COTP.Reassembly).pushBounded last 1 with
    | .error _ => true | .ok _ => false) "oversized first segment was accepted"
  check (match ({ payload := first.payload } : COTP.Reassembly).pushBounded last 3 with
    | .error _ => true | .ok _ => false) "cumulative reassembly overflow was accepted"

def cotpDecodeErrorName : DecodeError → String
  | .unexpectedEnd _ _ _ => "unexpected-end"
  | .invalidField 0 _ => "invalid-header-length"
  | .invalidField 1 _ => "invalid-tpdu-code"
  | .invalidField 2 _ => "nonzero-tpdu-number"
  | .invalidField _ _ | .remoteFailure _ _ | .trailingBytes _ _ => "other-decode-error"

def testCOTPConformanceCorpus : IO Unit := do
  for test in Conformance.COTP.encodeCases do
    let actual := COTP.encodeData {
      payload := test.payload.materialize
      endOfTransmission := test.endOfTransmission
    }
    check (actual == test.expected.materialize)
      s!"COTP encode conformance case failed: {test.id}"

  for test in Conformance.COTP.decodeCases do
    let actual := COTP.decodeData test.packet.materialize
    let conforms := match test.expected, actual with
      | .accept expected, .ok data =>
          data.payload == expected.payload.materialize &&
            data.endOfTransmission == expected.endOfTransmission
      | .reject expected, .error error => cotpDecodeErrorName error == expected
      | _, _ => false
    check conforms s!"COTP decode conformance case failed: {test.id}"

def testS7SetupCommunication : IO Unit := do
  let expected := bytes #[
    0x32, 0x01, 0x00, 0x00, 0x00, 0x01, 0x00, 0x08, 0x00, 0x00,
    0xf0, 0x00, 0x00, 0x01, 0x00, 0x01, 0x01, 0xe0]
  match S7.encodeSetupCommunication 1 with
  | .error err => throw <| IO.userError s!"could not encode S7 handshake: {repr err}"
  | .ok encoded =>
      check (encoded == expected) "unexpected S7 setup-communication encoding"
      check (isOkEq (S7.decodeJob encoded) {
        reference := 1
        parameters := bytes #[0xf0, 0x00, 0x00, 0x01, 0x00, 0x01, 0x01, 0xe0]
      }) "S7 setup-communication job round trip failed"
      let cotp := COTP.encodeData { payload := encoded }
      match TPKT.encode { payload := cotp } with
      | .ok packet => check (packet.size == 25) "unexpected complete handshake packet size"
      | .error err => throw <| IO.userError s!"could not frame S7 handshake: {repr err}"

  let job : S7.Job := {
    reference := 0x1234
    parameters := bytes #[0x04, 0x01]
    data := bytes #[0xaa, 0xbb, 0xcc]
  }
  match S7.encodeJob job with
  | .error err => throw <| IO.userError s!"could not encode generic S7 job: {repr err}"
  | .ok encoded =>
      check (encoded.size == S7.jobHeaderSize + job.parameters.size + job.data.size)
        "generic S7 job encoded length is incorrect"
      check (isOkEq (S7.decodeJob encoded) job) "generic S7 job round trip failed"
      check (isOkEq (S7.decodePduReference encoded) job.reference)
        "S7 job correlation reference was decoded incorrectly"

  match Protocol.encodeJob job with
  | .error err => throw <| IO.userError s!"could not encode complete S7 packet: {repr err}"
  | .ok packet =>
      check (isOkEq (Protocol.decodeJob packet) job)
        "complete TPKT/COTP/S7 job round trip failed"

  match TPKT.encode {
    payload := COTP.encodeData {
      payload := bytes #[0x32, 0x01, 0, 0, 0, 1, 0, 0, 0, 0]
      endOfTransmission := false
    }
  } with
  | .error err => throw <| IO.userError s!"could not frame segmented S7 test: {repr err}"
  | .ok packet =>
      check (match Protocol.decodeJob packet with | .error _ => true | .ok _ => false)
        "segmented COTP data was accepted as a complete S7 job"

  check (match S7.decodeJob (bytes #[0x31, 0x01, 0, 0, 0, 1, 0, 0, 0, 0]) with
    | .error _ => true | .ok _ => false) "invalid S7 job protocol ID was accepted"
  check (match S7.decodeJob (bytes #[0x32, 0x03, 0, 0, 0, 1, 0, 0, 0, 0]) with
    | .error _ => true | .ok _ => false) "non-job S7 PDU was accepted as a job"
  check (match S7.decodeJob (bytes #[0x32, 0x01, 0, 0, 0, 1, 0, 1, 0, 0]) with
    | .error _ => true | .ok _ => false) "truncated S7 job section was accepted"
  check (match S7.decodeJob (bytes #[0x32, 0x01, 0, 0, 0, 1, 0, 0, 0, 0, 0]) with
    | .error _ => true | .ok _ => false) "trailing S7 job byte was accepted"

def testS7ResponseDecoding : IO Unit := do
  let setupAck := bytes #[
    0x32, 0x03, 0x00, 0x00, 0x00, 0x01, 0x00, 0x08, 0x00, 0x00, 0x00, 0x00,
    0xf0, 0x00, 0x00, 0x01, 0x00, 0x01, 0x01, 0xe0]
  match S7.decodeResponse setupAck with
  | .error err => throw <| IO.userError s!"could not decode setup ACK: {repr err}"
  | .ok response =>
      check (match S7.validateResponse response 2 S7.setupCommunicationFunction with
        | .error _ => true | .ok _ => false) "mismatched S7 response reference was accepted"
      check (match S7.validateResponse { response with errorClass := 0x81 }
          1 S7.setupCommunicationFunction with
        | .error (.remoteFailure 10 _) => true | _ => false)
        "S7 PLC error status was not classified as a remote failure"
      check (match S7.validateResponse response 1 S7.readFunction with
        | .error _ => true | .ok _ => false) "wrong S7 response function was accepted"
      match S7.decodeSetupCommunication 1 response with
      | .ok setup => check (setup.pduLength == 480) "unexpected negotiated PDU length"
      | .error err => throw <| IO.userError s!"could not decode setup parameters: {repr err}"
      let undersized := {
        response with
        parameters := bytes #[S7.setupCommunicationFunction, 0, 0, 1, 0, 1, 0, 239]
      }
      check (match S7.decodeSetupCommunication 1 undersized with
        | .error _ => true
        | .ok _ => false) "undersized negotiated S7 PDU length was accepted"
  check (match S7.decodeResponse (setupAck.extract 0 15) with | .error _ => true | _ => false)
    "truncated S7 response was accepted"
  let parameters := bytes #[S7.readFunction, 1]
  let data := bytes #[0xff, S7.byteTransportSize, 0, 8, 0xaa]
  match S7.encodeAckData 0x1234 parameters data with
  | .error err => throw <| IO.userError s!"could not encode S7 ACK_DATA: {repr err}"
  | .ok encoded =>
      check (isOkEq (S7.decodePduReference encoded) 0x1234)
        "S7 ACK_DATA correlation reference was decoded incorrectly"
      check (isOkEq (S7.decodeResponse encoded) {
        pduType := S7.ackDataType
        reference := 0x1234
        parameters
        data
        errorClass := 0
        errorCode := 0
      }) "S7 ACK_DATA round trip failed"
  match Protocol.encodeAckData 0x1234 parameters data with
  | .error err => throw <| IO.userError s!"could not encode complete ACK_DATA packet: {repr err}"
  | .ok packet =>
      check (isOkEq (Protocol.decodeResponse packet) {
        pduType := S7.ackDataType
        reference := 0x1234
        parameters
        data
        errorClass := 0
        errorCode := 0
      }) "complete TPKT/COTP/S7 ACK_DATA round trip failed"

def testS7DbVectors : IO Unit := do
  let readRange : S7.DbRange := { dbNumber := 1, start := 10, size := 4 }
  match S7.encodeDbRead 2 readRange with
  | .error err => throw <| IO.userError s!"could not encode DB read: {repr err}"
  | .ok request =>
      let expected := bytes #[
        0x32, 0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x0e, 0x00, 0x00,
        0x04, 0x01, 0x12, 0x0a, 0x10, 0x02, 0x00, 0x04, 0x00, 0x01,
        0x84, 0x00, 0x00, 0x50]
      check (request == expected) "unexpected DB read request encoding"
  let readAck := bytes #[
    0x32, 0x03, 0x00, 0x00, 0x00, 0x02, 0x00, 0x02, 0x00, 0x08, 0x00, 0x00,
    0x04, 0x01, 0xff, 0x04, 0x00, 0x20, 0xaa, 0xbb, 0xcc, 0xdd]
  match S7.decodeResponse readAck with
  | .error err => throw <| IO.userError s!"could not decode DB read ACK: {repr err}"
  | .ok response =>
      match S7.decodeDbRead 2 response with
      | .ok payload => check (payload == bytes #[0xaa, 0xbb, 0xcc, 0xdd]) "wrong DB read payload"
      | .error err => throw <| IO.userError s!"could not extract DB read payload: {repr err}"
  let payload := bytes #[0xde, 0xad, 0xbe, 0xef]
  match S7.encodeDbWrite 3 1 16 payload with
  | .error err => throw <| IO.userError s!"could not encode DB write: {repr err}"
  | .ok request =>
      let expected := bytes #[
        0x32, 0x01, 0x00, 0x00, 0x00, 0x03, 0x00, 0x0e, 0x00, 0x08,
        0x05, 0x01, 0x12, 0x0a, 0x10, 0x02, 0x00, 0x04, 0x00, 0x01,
        0x84, 0x00, 0x00, 0x80, 0x00, 0x04, 0x00, 0x20, 0xde, 0xad,
        0xbe, 0xef]
      check (request == expected) "unexpected DB write request encoding"
  let writeAck := bytes #[
    0x32, 0x03, 0x00, 0x00, 0x00, 0x03, 0x00, 0x02, 0x00, 0x01, 0x00, 0x00,
    0x05, 0x01, 0xff]
  match S7.decodeResponse writeAck with
  | .error err => throw <| IO.userError s!"could not decode DB write ACK: {repr err}"
  | .ok response =>
      match S7.decodeDbWrite 3 response with
      | .ok () => pure ()
      | .error err => throw <| IO.userError s!"could not validate DB write ACK: {repr err}"

def testS7AreaVectors : IO Unit := do
  let counterRange : S7.MemoryRange := {
    area := .counters
    dbNumber := 0
    start := 4
    count := 2
  }
  match S7.encodeAreaRead 4 counterRange with
  | .error err => throw <| IO.userError s!"could not encode counter read: {repr err}"
  | .ok request =>
      let expected := bytes #[
        0x32, 0x01, 0x00, 0x00, 0x00, 0x04, 0x00, 0x0e, 0x00, 0x00,
        0x04, 0x01, 0x12, 0x0a, 0x10, 0x1c, 0x00, 0x02, 0x00, 0x00,
        0x1c, 0x00, 0x00, 0x04]
      check (request == expected) "unexpected counter read request encoding"
  let timerPayload := bytes #[0x12, 0x34, 0x56, 0x78]
  let timerRange : S7.MemoryRange := {
    area := .timers
    dbNumber := 0
    start := 4
    count := 2
  }
  match S7.encodeAreaWrite 5 timerRange timerPayload with
  | .error err => throw <| IO.userError s!"could not encode timer write: {repr err}"
  | .ok request =>
      let expected := bytes #[
        0x32, 0x01, 0x00, 0x00, 0x00, 0x05, 0x00, 0x0e, 0x00, 0x08,
        0x05, 0x01, 0x12, 0x0a, 0x10, 0x1d, 0x00, 0x02, 0x00, 0x00,
        0x1d, 0x00, 0x00, 0x04, 0x00, 0x09, 0x00, 0x04, 0x12, 0x34,
        0x56, 0x78]
      check (request == expected) "unexpected timer write request encoding"
  let timerAck := bytes #[
    0x32, 0x03, 0x00, 0x00, 0x00, 0x05, 0x00, 0x02, 0x00, 0x08, 0x00, 0x00,
    0x04, 0x01, 0xff, 0x09, 0x00, 0x04, 0x12, 0x34, 0x56, 0x78]
  match S7.decodeResponse timerAck with
  | .error err => throw <| IO.userError s!"could not decode timer ACK: {repr err}"
  | .ok response =>
      match S7.decodeAreaRead 5 .timers 4 response with
      | .ok payload => check (payload == timerPayload) "wrong timer read payload"
      | .error err => throw <| IO.userError s!"could not extract timer payload: {repr err}"
  check (match S7.encodeAreaRead 6 {
      area := .markers, dbNumber := 1, start := 0, count := 1
    } with | .error (.invalidDbNumber 1) => true | _ => false)
    "non-DB area accepted a DB number"
  check (match S7.encodeAreaWrite 6 timerRange (bytes #[0]) with
    | .error (.invalidPayloadSize 1 4) => true | _ => false)
    "mis-sized timer payload was accepted"
  -- Counters and timers are addressed by number, odd numbers included: counter 3 is
  -- address 3 (a CPU 315-2 DP returned counter 111 for address 111).
  check (match S7.encodeAreaRead 6 { counterRange with start := 3 } with
    | .ok request => request.extract 21 24 == bytes #[0x00, 0x00, 0x03] | _ => false)
    "odd counter number was not sent as its own address"
  check (match S7.encodeAreaRead 6 { counterRange with start := 0xffffff, count := 1 } with
    | .ok _ => true | _ => false) "last addressable counter number rejected"
  check (match S7.encodeAreaRead 6 { counterRange with start := 0xffffff, count := 2 } with
    | .error (.addressTooLarge _) => true | _ => false)
    "counter range past the 24-bit address field was accepted"
  check (match S7.encodeAreaRead 6 {
      area := .dataBlocks, dbNumber := 1, start := 0x200000, count := 1
    } with | .error (.addressTooLarge _) => true | _ => false)
    "out-of-range byte address was accepted"

def testCounterTimerSingleRequest : IO Unit := do
  -- Counter and timer writes must fit one request (no controller write evidence, see
  -- `MultiValidation.singleRequestOnly`); reads and the other areas are chunked.
  let rangeOf (area : S7.Area) (count : Nat) : S7.MemoryRange :=
    { area, dbNumber := if area == .dataBlocks then 1 else 0, start := 0, count }
  let accepted (result : Except S7.EncodeError Unit) : Bool :=
    match result with | .ok () => true | .error _ => false
  for (pdu, writeMax) in [(480, 226), (240, 106), (240 + 8, 110)] do
    for area in [S7.Area.counters, .timers] do
      check (accepted (MultiValidation.writeFits pdu (rangeOf area writeMax)))
        "counter/timer write at the single-request maximum rejected"
      check (match MultiValidation.writeFits pdu (rangeOf area (writeMax + 1)) with
        | .error (.counterTimerSpansRequests count maximum) => count == writeMax + 1 && maximum == writeMax
        | _ => false) "multi-request counter/timer write accepted"
    for area in [S7.Area.dataBlocks, .markers, .processInputs, .processOutputs] do
      check (accepted (MultiValidation.writeFits pdu (rangeOf area 100000)))
        "byte-addressed write wrongly limited to one request"
  -- Batch write validation applies the same rule before any IO.
  let counters : S7.WriteItem := { range := rangeOf .counters 227, payload := bytes (Array.replicate 454 0) }
  check (match MultiValidation.writes 480 #[counters] with
    | .error (.counterTimerSpansRequests ..) => true | _ => false) "oversize counter batch write accepted"
  -- A long counter or timer read is planned in element steps: 500 counters from 16 at
  -- PDU 480 are requested at 16, 247 and 478 (not 16, 478 and 940), and an odd start works.
  for area in [S7.Area.counters, .timers] do
    let wide : S7.MemoryRange := { area, dbNumber := 0, start := 16, count := 500 }
    let plan := MultiValidation.chunkRanges wide
      (Chunking.counts 500 (MultiValidation.readMaximum 480 area))
    check (plan.map (fun chunk => (chunk.wireAddress, chunk.count)) == [(16, 231), (247, 231), (478, 38)])
      "counter/timer read chunks do not advance by elements"
    let odd : S7.MemoryRange := { area, dbNumber := 0, start := 1001, count := 300 }
    let plan := MultiValidation.chunkRanges odd
      (Chunking.counts 300 (MultiValidation.readMaximum 240 area))
    check (plan.map (fun chunk => (chunk.wireAddress, chunk.count)) == [(1001, 111), (1112, 111), (1223, 78)])
      "odd-start counter/timer read chunks"
  -- The byte areas are unchanged: 1,000 DB bytes from 10 at PDU 480 start at bit
  -- addresses 80, 3,776 and 7,472, as before and as the native Snap7 client sends.
  let dbRange : S7.MemoryRange := { area := .dataBlocks, dbNumber := 1, start := 10, count := 1000 }
  let dbPlan := MultiValidation.chunkRanges dbRange
    (Chunking.counts 1000 (MultiValidation.readMaximum 480 .dataBlocks))
  check (dbPlan.map (fun chunk => (chunk.wireAddress, chunk.count)) == [(80, 462), (3776, 462), (7472, 76)])
    "DB read chunks changed"

def testValues : IO Unit := do
  let numeric := bytes #[
    0x80, 0x12, 0x34, 0x89, 0xab, 0xcd, 0xef,
    0x01, 0x23, 0x45, 0x67, 0x89, 0xab, 0xcd, 0xef]
  check (isOkEq (Value.getUInt8 numeric 0) 0x80) "UInt8 decoding failed"
  check (isOkEq (Value.getInt8 numeric 0) (UInt8.toInt8 0x80)) "Int8 decoding failed"
  check (isOkEq (Value.getUInt16 numeric 1) 0x1234) "UInt16 decoding failed"
  check (isOkEq (Value.getInt16 (Value.putInt16 (UInt16.toInt16 0x8123))) (UInt16.toInt16 0x8123))
    "Int16 round trip failed"
  check (isOkEq (Value.getUInt32 numeric 3) 0x89abcdef) "UInt32 decoding failed"
  check (isOkEq (Value.getInt32 (Value.putInt32 (UInt32.toInt32 0x89abcdef)))
    (UInt32.toInt32 0x89abcdef)) "Int32 round trip failed"
  check (isOkEq (Value.getUInt64 numeric 7) 0x0123456789abcdef) "UInt64 decoding failed"
  check (isOkEq (Value.getInt64 (Value.putInt64 (UInt64.toInt64 0x8123456789abcdef)))
    (UInt64.toInt64 0x8123456789abcdef)) "Int64 round trip failed"
  let real := Float32.ofBits 0x41480000
  match Value.getReal (Value.putReal real) with
  | .ok decoded => check (decoded.toBits == real.toBits) "REAL round trip failed"
  | .error err => throw <| IO.userError s!"REAL decoding failed: {repr err}"
  let lreal := Float.ofBits 0x400921fb54442d18
  match Value.getLReal (Value.putLReal lreal) with
  | .ok decoded => check (decoded.toBits == lreal.toBits) "LREAL round trip failed"
  | .error err => throw <| IO.userError s!"LREAL decoding failed: {repr err}"
  check (isOkEq (Value.setBit 0xa0 0 true) 0xa1) "setting a bit changed neighboring bits"
  check (isOkEq (Value.setBit 0xa1 5 false) 0x81) "clearing a bit changed neighboring bits"
  check (isOkEq (Value.getBit (bytes #[0x81]) 0 7) true) "bit decoding failed"
  check (match Value.getBit (bytes #[0]) 0 8 with
    | .error (.invalidBitIndex 8) => true | _ => false) "invalid bit index was accepted"
  match Value.encodeString 8 "S7 café" with
  | .error err => throw <| IO.userError s!"STRING encoding failed: {repr err}"
  | .ok encoded =>
      check (encoded.size == 10) "STRING field has the wrong size"
      check (isOkEq (Value.decodeString encoded) "S7 café") "STRING round trip failed"
  check (match Value.encodeString 4 "hello" with
    | .error (.valueTooLong 5 4) => true | _ => false) "oversized STRING was accepted"
  check (match Value.decodeString (bytes #[4, 5, 0, 0, 0, 0]) with
    | .error (.invalidStringHeader 5 4) => true | _ => false) "invalid STRING length was accepted"
  check (match Value.encodeString 4 "λ" with
    | .error (.invalidCharacter _) => true | _ => false) "non-Latin-1 STRING character was accepted"
  match Value.encodeWString 8 "PLC 🚀" with
  | .error err => throw <| IO.userError s!"WSTRING encoding failed: {repr err}"
  | .ok encoded =>
      check (encoded.size == 20) "WSTRING field has the wrong size"
      check (isOkEq (Value.decodeWString encoded) "PLC 🚀") "WSTRING round trip failed"
  check (match Value.decodeWString (bytes #[0, 1, 0, 1, 0xd8, 0x00]) with
    | .error (.invalidUtf16 0 _) => true | _ => false) "invalid UTF-16 was accepted"

def testS7MultiVectors : IO Unit := do
  let dbRange : S7.MemoryRange :=
    { area := .dataBlocks, dbNumber := 1, start := 0, count := 3 }
  let markerRange : S7.MemoryRange :=
    { area := .markers, dbNumber := 0, start := 4, count := 2 }
  let ranges := #[dbRange, markerRange]
  match S7.encodeAreaReadMany 7 ranges with
  | .error err => throw <| IO.userError s!"could not encode multi-read: {repr err}"
  | .ok request =>
      let expected := bytes #[
        0x32, 0x01, 0x00, 0x00, 0x00, 0x07, 0x00, 0x1a, 0x00, 0x00,
        0x04, 0x02,
        0x12, 0x0a, 0x10, 0x02, 0x00, 0x03, 0x00, 0x01, 0x84, 0x00, 0x00, 0x00,
        0x12, 0x0a, 0x10, 0x02, 0x00, 0x02, 0x00, 0x00, 0x83, 0x00, 0x00, 0x20]
      check (request == expected) "unexpected multi-read request encoding"
  let readAck := bytes #[
    0x32, 0x03, 0x00, 0x00, 0x00, 0x07, 0x00, 0x02, 0x00, 0x0e, 0x00, 0x00,
    0x04, 0x02,
    0xff, 0x04, 0x00, 0x18, 0xaa, 0xbb, 0xcc, 0x00,
    0xff, 0x04, 0x00, 0x10, 0x11, 0x22]
  match S7.decodeResponse readAck with
  | .error err => throw <| IO.userError s!"could not decode multi-read ACK: {repr err}"
  | .ok response =>
      let expected := #[
        S7.ReadItemResult.success (bytes #[0xaa, 0xbb, 0xcc]),
        S7.ReadItemResult.success (bytes #[0x11, 0x22])]
      check (isOkEq (S7.decodeAreaReadMany 7 ranges response) expected)
        "multi-read results or fill-byte handling were incorrect"
  let partialReadAck := bytes #[
    0x32, 0x03, 0x00, 0x00, 0x00, 0x07, 0x00, 0x02, 0x00, 0x0c, 0x00, 0x00,
    0x04, 0x02,
    0xff, 0x04, 0x00, 0x18, 0xaa, 0xbb, 0xcc, 0x00,
    0x05, 0x00, 0x00, 0x00]
  match S7.decodeResponse partialReadAck with
  | .error err => throw <| IO.userError s!"could not decode partial multi-read ACK: {repr err}"
  | .ok response =>
      let expected := #[
        S7.ReadItemResult.success (bytes #[0xaa, 0xbb, 0xcc]),
        S7.ReadItemResult.failure 0x05]
      check (isOkEq (S7.decodeAreaReadMany 7 ranges response) expected)
        "multi-read item failure was not preserved"
  let writes : Array S7.WriteItem := #[
    { range := dbRange, payload := bytes #[0xaa, 0xbb, 0xcc] },
    { range := markerRange, payload := bytes #[0x11, 0x22] }
  ]
  match S7.encodeAreaWriteMany 8 writes with
  | .error err => throw <| IO.userError s!"could not encode multi-write: {repr err}"
  | .ok request =>
      let expected := bytes #[
        0x32, 0x01, 0x00, 0x00, 0x00, 0x08, 0x00, 0x1a, 0x00, 0x0e,
        0x05, 0x02,
        0x12, 0x0a, 0x10, 0x02, 0x00, 0x03, 0x00, 0x01, 0x84, 0x00, 0x00, 0x00,
        0x12, 0x0a, 0x10, 0x02, 0x00, 0x02, 0x00, 0x00, 0x83, 0x00, 0x00, 0x20,
        0x00, 0x04, 0x00, 0x18, 0xaa, 0xbb, 0xcc, 0x00,
        0x00, 0x04, 0x00, 0x10, 0x11, 0x22]
      check (request == expected) "unexpected multi-write request encoding"
  let writeAck := bytes #[
    0x32, 0x03, 0x00, 0x00, 0x00, 0x08, 0x00, 0x02, 0x00, 0x02, 0x00, 0x00,
    0x05, 0x02, 0xff, 0x05]
  match S7.decodeResponse writeAck with
  | .error err => throw <| IO.userError s!"could not decode multi-write ACK: {repr err}"
  | .ok response =>
      let expected := #[S7.WriteItemResult.success, S7.WriteItemResult.failure 0x05]
      check (isOkEq (S7.decodeAreaWriteMany 8 2 response) expected)
        "multi-write item results were incorrect"
  let tooMany := Array.replicate 21 dbRange
  check (match S7.encodeAreaReadMany 9 tooMany with
    | .error (.invalidSize 21) => true | _ => false) "more than 20 read items were accepted"

def testS7ManagementVectors : IO Unit := do
  let readSzl := bytes #[
    0x32, 0x07, 0, 0, 0, 9, 0, 8, 0, 8,
    0, 1, 0x12, 4, 0x11, 0x44, 1, 0,
    0xff, 9, 0, 4, 0x04, 0x24, 0, 0]
  check (isOkEq (S7.encodeReadSzl 9 0x0424 0) readSzl)
    "unexpected read-SZL request encoding"
  let responsePdu := bytes #[
    0x32, 0x07, 0, 0, 0, 9, 0, 12, 0, 16,
    0, 1, 0x12, 8, 0x12, 0x84, 1, 3, 0x22, 1, 0, 0,
    0xff, 9, 0, 12, 0x04, 0x24, 0, 0, 0, 4, 0, 1, 0, 0, 0, 8]
  match S7.decodeUserDataResponse 9 S7.szlGroup S7.readSzlSubfunction responsePdu with
  | .error err => throw <| IO.userError s!"could not decode USER_DATA response: {repr err}"
  | .ok response =>
      check response.hasMoreData "fragment continuation flag was lost"
      check (response.sequence == 3 && response.dataUnitReference == 0x22)
        "fragment sequence metadata was decoded incorrectly"
      let (id, index, payload) ← match S7.decodeSzlFirst response with
        | .ok value => pure value
        | .error err => throw <| IO.userError s!"could not decode first SZL fragment: {repr err}"
      check (id == 0x0424 && index == 0) "SZL identity was decoded incorrectly"
      match S7.decodeSzl id index payload with
      | .error err => throw <| IO.userError s!"could not decode SZL records: {repr err}"
      | .ok szl =>
          check (szl.recordLength == 4 && szl.recordCount == 1)
            "SZL record framing was decoded incorrectly"
          check (isOkEq (S7.parseCpuState szl) .running) "CPU RUN state was not decoded"
  let clock : S7.PlcDateTime := {
    year := 2026, month := 9, day := 7, hour := 14, minute := 5, second := 59,
    millisecond := 123, weekday := 1
  }
  match S7.encodePlcDateTime clock with
  | .error err => throw <| IO.userError s!"could not encode PLC clock: {repr err}"
  | .ok encoded =>
      check (encoded == bytes #[0, 0x19, 0x26, 0x09, 0x07, 0x14, 0x05, 0x59, 0x12, 0x31])
        "unexpected PLC DATE_AND_TIME encoding"
      check (isOkEq (S7.decodePlcDateTime encoded) clock) "PLC clock round trip failed"
  check (match S7.decodePlcDateTime (bytes #[0, 0x19, 0x26, 0x1a, 7, 0, 0, 0, 0, 1]) with
    | .error _ => true | _ => false) "invalid BCD clock value was accepted"
  check (isOkEq (S7.encodePassword "secret") (bytes #[0x26, 0x30, 0x10, 0x17, 0x20, 0x36, 0x55, 0x43]))
    "unexpected S7 password encoding"
  check (match S7.encodePassword "" with | .error _ => true | _ => false)
    "empty session password was accepted"
  let diagRecord : List UInt8 := [0x43, 0x02, 0xff, 0x84, 0, 0, 0, 0, 0, 0, 0, 1,
    0x26, 0x10, 0x07, 0x12, 0x30, 0x45, 0x00, 0x02]
  let diagSzl : S7.Szl := S7.Szl.mk 0x00A0 0 20 2 (ByteArray.mk (diagRecord ++ diagRecord).toArray)
  check (match Diagnostic.parseDiagnosticBuffer diagSzl with
    | .ok [e, _] => e.eventId == 0x4302 && e.info == [0xff, 0x84, 0, 0, 0, 0, 0, 0, 0, 1] &&
        e.timestamp == [0x26, 0x10, 0x07, 0x12, 0x30, 0x45, 0x00, 0x02]
    | _ => false) "diagnostic buffer record misread"
  check (match Diagnostic.parseDiagnosticBuffer (S7.Szl.mk 0x00A0 0 28 1 (ByteArray.mk (List.replicate 28 0).toArray)) with
    | .error _ => true | _ => false) "diagnostic buffer with 28-byte records was accepted"
  let optItem (o l n : Nat) : Optimizer.ReadItem := Optimizer.ReadItem.mk 0x84 1 o 0 l n
  let optPlan := Optimizer.plan 5 462 240 20 [optItem 6 2 0, optItem 0 4 1, optItem 100 300 2]
  check (optPlan.map (·.map fun b => (b.start, b.length, b.items.map (·.index))) ==
      [[(0, 8, [1, 0])], [(100, 300, [2])]])
    "unexpected read optimizer plan"
  check (DateTime.decodeDt [0x26, 0x02, 0x19, 0x12, 0x30, 0x45, 0x12, 0x33] ==
      some (DateTime.Dt.mk 2026 2 19 12 30 45 123 3)) "DATE_AND_TIME misread"
  check (DateTime.decodeDt [0x26, 0x02, 0x30, 0x12, 0x30, 0x45, 0x12, 0x33] == none) "DT of 30 February accepted"
  check (DateTime.decodeDtl [0x07, 0xEA, 12, 16, 4, 12, 30, 45, 0x07, 0x5B, 0xCD, 0x15] ==
      some (DateTime.Dtl.mk 2026 12 16 4 12 30 45 123456789)) "DTL misread"
  check (DateTime.decodeS5Time [0x21, 0x23] == some 123000) "S5TIME misread"
  check (DateTime.encodeS5Time 500 == [0x00, 0x50] && DateTime.encodeS5Time 123000 == [0x21, 0x23])
    "S5TIME base not the finest"
  check (DateTime.decodeTime [0xFF, 0xFF, 0xFC, 0x18] == some (-1000)) "TIME misread"
  check (DateTime.decodeDate [0xFF, 0x63] == none) "DATE after 2168-12-31 accepted"
  let routeTarget : Routing.Target := ⟨0x0152, 0x0013, [1], 0x0102⟩
  check (Routing.encodeRoutedConnectionRequest 1 0x0100 routeTarget 0x0a ==
      [69, 0xE0, 0, 0, 0, 1, 0, 0xC1, 28, 1, 0, 0, 2] ++ List.replicate 22 0 ++ [1, 0] ++
      [0xC2, 28, 1, 6, 1, 2, 0x01, 0x52, 0, 0, 0, 0x13, 1] ++ List.replicate 15 0 ++ [1, 2, 0xC0, 1, 0x0a])
    "routed connection request differs from libnodave's layout"
  check (Routing.decodeCalledTsap ([1, 6, 1, 2, 0x01, 0x52, 0, 0, 0, 0x13, 1, 9] ++ List.replicate 14 0 ++ [1, 2])
      == none) "routed TSAP with bytes in its address padding accepted"
  let boolTag : TagAddress.Tag := { area := .db, db := 1, offset := 0, bit := 6, datatype := "BOOL".toList, count := 4 }
  check (boolTag.size == some 2) "BOOL[4] from bit 6 should cover two bytes"
  check (TagValue.decodeTag boolTag [0xC0, 0x01] ==
      some [.bool true, .bool true, .bool true, .bool false]) "BOOL array not read bit by bit"
  check (TagValue.encodeTag boolTag [0x5A, 0xA4] [.bool true, .bool false, .bool true, .bool true] ==
      some [0x5A, 0xA7]) "BOOL array write changed other bits"
  let intTag : TagAddress.Tag := { area := .db, db := 1, offset := 4, bit := 0, datatype := "INT".toList, count := 2 }
  check (TagValue.encodeTag intTag [] [.int (-2), .int 300] == some [0xFF, 0xFE, 0x01, 0x2C]) "INT[2] misencoded"
  check (TagValue.encodeTag intTag [] [.int 40000, .int 0] == none) "INT of 40000 accepted"
  check (TagValue.decodeTag intTag [0xFF, 0xFE, 0x01] == none) "short INT[2] accepted"
  let strTag : TagAddress.Tag := { area := .db, db := 1, offset := 0, bit := 0, datatype := "STRING[4]".toList, count := 1 }
  check (TagValue.encodeTag strTag [] [.chars [0x53, 0x37]] == some [4, 2, 0x53, 0x37, 0x20, 0x20])
    "STRING not written as set_string writes it"
  check (TagValue.decodeTag strTag [254, 2, 0x53, 0x37, 9, 9] == some [.chars [0x53, 0x37]]) "STRING misread"
  check (TagValue.decodeTag strTag [1, 2, 0x53, 0x37, 9, 9] == none) "STRING longer than its maximum accepted"
  let fstrTag : TagAddress.Tag := { strTag with datatype := "FSTRING[4]".toList }
  check (TagValue.decodeTag fstrTag [0x41, 0x20, 0x42, 0x20] == some [.chars [0x41, 0x20, 0x42]]) "FSTRING misread"
  check (TagValue.encodeTag fstrTag [] [.chars [0x41, 0x20]] == none) "FSTRING ending in a space accepted"
  let wstrTag : TagAddress.Tag := { strTag with datatype := "WSTRING[2]".toList }
  check (TagValue.decodeTag wstrTag [0, 2, 0, 1, 0x03, 0xA9, 0, 0] == some [.wchars [0x3A9]]) "WSTRING misread"
  check (TagValue.decodeTag wstrTag [0, 2, 0, 2, 0xD8, 0x3D, 0xDE, 0x00] == none) "WSTRING surrogate accepted"
  check (isOkEq (S7.encodePlcStop 10) (bytes #[
    0x32, 1, 0, 0, 0, 10, 0, 16, 0, 0,
    0x29, 0, 0, 0, 0, 0, 9, 0x50, 0x5f, 0x50, 0x52, 0x4f, 0x47, 0x52, 0x41, 0x4d]))
    "unexpected PLC stop request encoding"
  check (isOkEq (S7.encodePlcHotStart 11) (bytes #[
    0x32, 1, 0, 0, 0, 11, 0, 20, 0, 0,
    0x28, 0, 0, 0, 0, 0, 0, 0xfd, 0, 0, 9,
    0x50, 0x5f, 0x50, 0x52, 0x4f, 0x47, 0x52, 0x41, 0x4d]))
    "unexpected PLC hot-start request encoding"
  check (isOkEq (S7.encodePlcColdStart 12) (bytes #[
    0x32, 1, 0, 0, 0, 12, 0, 22, 0, 0,
    0x28, 0, 0, 0, 0, 0, 0, 0xfd, 0, 2, 0x43, 0x20, 9,
    0x50, 0x5f, 0x50, 0x52, 0x4f, 0x47, 0x52, 0x41, 0x4d]))
    "unexpected PLC cold-start request encoding"

def testS7AdvancedVectors : IO Unit := do
  let listBlocks := bytes #[
    0x32, 7, 0, 0, 0, 13, 0, 8, 0, 4,
    0, 1, 0x12, 4, 0x11, 0x43, 1, 0, 0x0a, 0, 0, 0]
  check (isOkEq (S7.encodeListBlocks 13) listBlocks)
    "unexpected list-blocks request encoding"
  check (isOkEq (S7.encodeUserDataContinuation 13 S7.blocksInfoGroup
    S7.listBlocksOfTypeSubfunction 7) (bytes #[
      0x32, 7, 0, 0, 0, 13, 0, 12, 0, 4,
      0, 1, 0x12, 8, 0x12, 0x43, 2, 7, 0, 0, 0, 0,
      0x0a, 0, 0, 0])) "unexpected block-list continuation encoding"
  -- Every follow-up carries the response method 0x12 (real S7-300 SZL captures and
  -- the native Snap7 list-blocks-of-type follow-up); the generic and SZL encoders
  -- must agree wherever they overlap.
  for sequence in [0, 1, 7, 255] do
    check ((S7.encodeUserDataContinuation 13 S7.szlGroup S7.readSzlSubfunction sequence).toOption ==
      (S7.encodeReadSzlContinuation 13 sequence).toOption) "generic and SZL continuation encoders differ"
  let countsPayload := bytes #[
    0x30, 0x38, 0, 1, 0x30, 0x45, 0, 2, 0x30, 0x43, 0, 3,
    0x30, 0x41, 0, 4, 0x30, 0x42, 0, 5, 0x30, 0x44, 0, 6,
    0x30, 0x46, 0, 7]
  match S7.decodeBlockCounts countsPayload with
  | .error err => throw <| IO.userError s!"could not decode block counts: {repr err}"
  | .ok counts =>
      check (counts.organizationBlocks == 1 && counts.functionBlocks == 2 &&
        counts.functions == 3 && counts.dataBlocks == 4 && counts.systemDataBlocks == 5 &&
        counts.systemFunctions == 6 && counts.systemFunctionBlocks == 7)
        "block counts were assigned to the wrong types"
  let entries := bytes #[0, 1, 0x10, 2, 0x12, 0x34, 0x20, 3]
  match S7.decodeBlockEntries entries with
  | .error err => throw <| IO.userError s!"could not decode block entries: {repr err}"
  | .ok decoded =>
      check (decoded == #[
        { number := 1, flags := 0x10, language := 2 },
        { number := 0x1234, flags := 0x20, language := 3 }])
        "block entries were decoded incorrectly"
  check (isOkEq (S7.encodeStartUpload 14 .dataBlock 1) (bytes #[
    0x32, 1, 0, 0, 0, 14, 0, 18, 0, 0,
    0x1d, 0, 0, 0, 0, 0, 0, 0, 9, 0x5f, 0x30, 0x41,
    0x30, 0x30, 0x30, 0x30, 0x31, 0x41]))
    "unexpected start-upload encoding"
  let uploadAck := bytes #[
    0x32, 3, 0, 0, 0, 15, 0, 2, 0, 7, 0, 0,
    0x1e, 0, 0, 3, 0, 0xfb, 0xde, 0xad, 0xbe]
  match S7.decodeResponse uploadAck with
  | .error err => throw <| IO.userError s!"could not decode upload ACK: {repr err}"
  | .ok response =>
      match S7.decodeUploadFragment 15 response with
      | .error err => throw <| IO.userError s!"could not decode upload fragment: {repr err}"
      | .ok fragment =>
          check (fragment.isLast && fragment.data == bytes #[0xde, 0xad, 0xbe])
            "upload fragment was decoded incorrectly"
  let serviceParams := bytes #[0x1b, 0, 0, 0, 0, 0, 0, 0, 9,
    0x5f, 0x30, 0x41, 0x30, 0x30, 0x30, 0x30, 0x37, 0x50]
  let downloadAck : S7.Response := {
    pduType := S7.ackDataType, reference := 0x1234,
    parameters := bytes #[S7.requestDownloadFunction], data := ByteArray.empty,
    errorClass := 0, errorCode := 0
  }
  check (isOkEq (S7.decodeRequestDownloadAck 0x1234 downloadAck) ())
    "canonical request-download acknowledgement was rejected"
  check (match S7.decodeRequestDownloadAck 0x1234
      { downloadAck with parameters := bytes #[S7.requestDownloadFunction, 0] } with
    | .error _ => true | .ok _ => false)
    "request-download acknowledgement with extra parameters was accepted"
  check (match S7.decodeRequestDownloadAck 0x1234
      { downloadAck with data := bytes #[1] } with
    | .error _ => true | .ok _ => false)
    "request-download acknowledgement with unexpected data was accepted"
  let serverDownload := bytes #[
    0x32, 1, 0, 0, 0x12, 0x34, 0, 18, 0, 0] ++ serviceParams
  match S7.decodeJobPdu serverDownload with
  | .error err => throw <| IO.userError s!"could not decode PLC download job: {repr err}"
  | .ok job =>
      check (job.reference == 0x1234 && job.parameters == serviceParams)
        "PLC download job was decoded incorrectly"
      check (isOkEq (S7.validateDownloadServiceRequest job S7.downloadFunction .dataBlock 7) ())
        "canonical PLC download service request was rejected"
      check (match S7.validateDownloadServiceRequest job S7.downloadFunction .dataBlock 8 with
        | .error _ => true | .ok _ => false)
        "PLC download service request for the wrong block was accepted"
      check (match S7.validateDownloadServiceRequest job S7.downloadEndedFunction .dataBlock 7 with
        | .error _ => true | .ok _ => false)
        "PLC download service request with the wrong function was accepted"
      let corruptReserved := { job with parameters := bytes #[0x1b, 1] ++ serviceParams.extract 2 18 }
      check (match S7.validateDownloadServiceRequest corruptReserved S7.downloadFunction .dataBlock 7 with
        | .error _ => true | .ok _ => false)
        "PLC download service request with nonzero reserved bytes was accepted"
      let unexpectedData := { job with data := bytes #[1] }
      check (match S7.validateDownloadServiceRequest unexpectedData S7.downloadFunction .dataBlock 7 with
        | .error _ => true | .ok _ => false)
        "PLC download service request with unexpected data was accepted"
  check (match S7.decodeJobPdu (bytes #[
      0x32, 1, 0, 0, 0x12, 0x34, 0, 0, 0, 0, 0x1b]) with
    | .error _ => true | .ok _ => false)
    "PLC-driven job decoder accepted a trailing undeclared section byte"
  check (isOkEq (S7.encodeDownloadFragmentResponse 0x1234 true (bytes #[1, 2, 3])) (bytes #[
    0x32, 3, 0, 0, 0x12, 0x34, 0, 2, 0, 7, 0, 0,
    0x1b, 0, 0, 3, 0, 0xfb, 1, 2, 3]))
    "unexpected download-fragment response encoding"
  let forceSzl : S7.Szl := {
    id := 0x0025, index := 0, recordLength := 8, recordCount := 2,
    data := bytes #[0, 0x81, 0, 12, 3, 1, 0, 0, 0, 0x82, 0, 20, 7, 0, 0, 0]
  }
  check (isOkEq (S7.decodeForceTable forceSzl) #[
    { areaCode := 0x81, byteOffset := 12, bit := 3, value := true },
    { areaCode := 0x82, byteOffset := 20, bit := 7, value := false }])
    "force-table entries were decoded incorrectly"

/-- Tag addresses: what python-snap7's parse_tag returns for the same strings. -/
def testTagAddress : IO Unit := do
  let parse (s : String) (strict := true) := (TagAddress.parseTag s.toList strict).toOption
  let tag (area : TagAddress.Area) (db offset bit : Nat) (datatype : String) (count := 1) : TagAddress.Tag :=
    { area, db, offset, bit, datatype := datatype.toList, count }
  check (parse "DB1.DBX0.5:BOOL" == some (.plc4x, tag .db 1 0 5 "BOOL")) "PLC4X DB bit"
  check (parse "DB1:10:REAL[5]" == some (.plc4x, tag .db 1 10 0 "REAL" 5)) "PLC4X array"
  check (parse "db3:0:string[020]" == some (.plc4x, tag .db 3 0 0 "STRING[020]")) "PLC4X string keeps its text"
  check (parse "%MW20:WORD" == some (.plc4x, tag .marker 0 20 0 "WORD")) "PLC4X marker word"
  check (parse "  Q1.7:BOOL " == some (.plc4x, tag .output 0 1 7 "BOOL")) "PLC4X output bit"
  check (parse "DB1,S10.020" == some (.nodeS7, tag .db 1 10 0 "STRING[20]")) "nodeS7 string length"
  check (parse "DB2,ULI8" == some (.nodeS7, tag .db 2 8 0 "ULINT")) "nodeS7 longest typecode"
  check (parse "E0.1" false == some (.nodeS7, tag .input 0 0 1 "BOOL")) "nodeS7 German input"
  check (parse "M7.1" == none && parse "M7.1" false == some (.nodeS7, tag .marker 0 7 1 "BOOL")) "bare form"
  check (parse "DB1:0:FOO" == none && parse "DB1:0:FOO" false == some (.plc4x, tag .db 1 0 0 "FOO")) "unknown type"
  -- refused since gijzelaerr/python-snap7#1036
  for bad in ["DB1:-4:INT", "DB-1:0:INT", "DB1:+4:INT", "DB1:1_0:INT", "MW 5:WORD", "DB1:0:REAL[0]",
      "DB1:0.5:INT", "DB1.DBX0.5:INT", "M10.8:BOOL", "DB1,X0.8", "DB1,R4.1", "DB1,X0"] do
    check (parse bad false == none) s!"{bad} is refused"
  -- rendering reads back
  for t in [tag .db 1 0 5 "BOOL", tag .db 7 12 0 "LREAL" 3, tag .db 2 4 0 "WSTRING[30]",
      tag .input 0 3 0 "INT", tag .output 0 2 7 "BOOL"] do
    check ((TagAddress.parsePlc4x (TagAddress.renderPlc4x t)).toOption == some t) s!"{String.ofList (TagAddress.renderPlc4x t)}"
  check (String.ofList (TagAddress.renderPlc4x (tag .db 1 10 0 "REAL" 5)) == "DB1:10:REAL[5]") "PLC4X text"
  -- nodeS7 text as python-snap7's _render_nodes7 writes it
  let node (t : TagAddress.Tag) := String.ofList (TagAddress.renderNodeS7 t)
  for (t, text) in [(tag .db 1 0 3 "BOOL", "DB1,X0.3"), (tag .db 1 4 0 "INT", "DB1,I4"),
      (tag .db 2 10 0 "STRING[20]", "DB2,S10.20"), (tag .db 2 0 0 "WSTRING[5]", "DB2,WS0.5"),
      (tag .marker 0 7 1 "BOOL", "M7.1"), (tag .marker 0 20 0 "WORD", "MW20"), (tag .input 0 3 0 "BYTE", "IB3"),
      (tag .output 0 8 0 "ULINT", "QULI8")] do
    check (node t == text) s!"nodeS7 text of {text}"
    check ((TagAddress.parseNodeS7 (TagAddress.renderNodeS7 t)).toOption == some t) s!"{text} reads back"
  -- since gijzelaerr/python-snap7#1054 python-snap7 writes no nodeS7 text for tags nodeS7 cannot name
  for (t, why) in [(tag .db 1 0 0 "STRING[020]", "STRING[020]"), (tag .db 1 0 0 "FSTRING[4]", "FSTRING"),
      (tag .db 1 0 0 "UINT", "UINT"), (tag .db 1 0 0 "REAL" 5, "REAL[5]"), (tag .db 1 0 0 "BOOL" 3, "BOOL[3]"),
      (tag .marker 4 0 0 "INT", "a DB number outside a DB"), (tag .db 1 0 2 "INT", "bit 2 of an INT")] do
    check (TagAddress.renderNodeS7? t == none) s!"no nodeS7 text for {why}"
  for (t, text) in [(tag .db 1 0 3 "BOOL", "DB1,X0.3"), (tag .db 2 10 0 "STRING[20]", "DB2,S10.20"),
      (tag .output 0 8 0 "ULINT", "QULI8")] do
    check ((TagAddress.renderNodeS7? t).map String.ofList == some text) s!"{text} is written"
  -- python-snap7's DB specification text
  let spec := DbSpec.parseSpecification
    "# motor\n0.0\trunning  BOOL\n2 speed INT\n\n4.0   tank level  STRING[20]\n2 speed DINT\n6  REAL\n8 x\n".toList
  check (spec.map (fun e => (String.ofList e.name, String.ofList e.index, String.ofList e.type)) ==
      [("running", "0.0", "BOOL"), ("speed", "2", "DINT"), ("tank level", "4.0", "STRING[20]"), ("", "6", "REAL")])
    "DB specification entries"
  check (spec.map DbSpec.rowOffset == [some (0, some 0), some (2, none), some (4, none), some (6, none)])
    "DB specification offsets"
  check (DbSpec.rowOffset ⟨"b".toList, "3".toList, "bool".toList⟩ == none) "a BOOL needs byte.bit"

/-- LOGO! VM addresses: what python-snap7's parse_address and Logo.read() return. -/
def testLogo : IO Unit := do
  let parse (s : String) := (Logo.parseVm s.toList).toOption
  check (parse "V10" == some ⟨.byte, 10⟩) "byte"
  check (parse "VW20" == some ⟨.word, 20⟩) "word"
  check (parse "VD30" == some ⟨.dword, 30⟩) "double word"
  check (parse "V10.3" == some ⟨.bit, 83⟩) "bit"
  check (parse "V9999.7" == some ⟨.bit, 79999⟩) "largest bit"
  check (parse "V0010" == some ⟨.byte, 10⟩ && parse "V00.1" == some ⟨.bit, 1⟩) "leading zeros"
  -- refused since gijzelaerr/python-snap7#1038
  for bad in ["V10.3.4", "V10 ", " V10", "VW1_0", "V1\u0660", "V10x", "V10.8", "V12345.1", "V10.", "V.1",
      "VW", "VD", "V", "VX10", "v10", "V-1", "VW1.2", "M10", ""] do
    check (parse bad == none) s!"{repr bad} is refused"
  for a in [(⟨.bit, 83⟩ : Logo.VmAddress), ⟨.byte, 0⟩, ⟨.word, 850⟩, ⟨.dword, 12⟩, ⟨.bit, 79999⟩] do
    check ((Logo.parseVm (Logo.renderVm a)).toOption == some a) s!"{String.ofList (Logo.renderVm a)} reads back"
  check ((⟨.bit, 83⟩ : Logo.VmAddress).access == (10, 1) && (⟨.dword, 30⟩ : Logo.VmAddress).access == (30, 4))
    "access ranges"
  check (Logo.decodeVm ⟨.bit, 83⟩ [0x08] == some 1 && Logo.decodeVm ⟨.bit, 82⟩ [0x08] == some 0) "bit value"
  check (Logo.decodeVm ⟨.byte, 0⟩ [0xff] == some 255) "byte is unsigned"
  check (Logo.decodeVm ⟨.word, 0⟩ [0xff, 0xfe] == some (-2) && Logo.decodeVm ⟨.word, 0⟩ [0x7f, 0xff] == some 32767)
    "word is signed"
  check (Logo.decodeVm ⟨.dword, 0⟩ [0x80, 0, 0, 0] == some (-2147483648)) "double word is signed"
  check (Logo.decodeVm ⟨.word, 0⟩ [0x01] == none) "short data"
  -- what Logo.write() sends
  check (Logo.encodeVm ⟨.bit, 83⟩ 1 0x00 == some [0x08] && Logo.encodeVm ⟨.bit, 83⟩ 0 0xff == some [0xf7]) "bit write"
  check (Logo.encodeVm ⟨.bit, 83⟩ (-5) 0x08 == some [0x00]) "a value that is not positive clears the bit"
  check (Logo.encodeVm ⟨.word, 10⟩ (-2) 0 == some [0xff, 0xfe] && Logo.encodeVm ⟨.word, 10⟩ 32768 0 == none) "word write"
  check (Logo.encodeVm ⟨.dword, 0⟩ (-2147483648) 0 == some [0x80, 0, 0, 0]) "double word write"
  check (Logo.encodeVm ⟨.byte, 0⟩ 256 0 == none && Logo.encodeVm ⟨.byte, 0⟩ (-1) 0 == none) "byte range"
/-- Partner BSEND frames: the bytes python-snap7's _build_partner_data_pdu and
    _build_partner_ack send. -/
def testPpi : IO Unit := do
  let hex (bytes : List UInt8) : String := String.join (bytes.map fun b =>
    let d := "0123456789abcdef".toList
    String.ofList [d[b.toNat / 16]!, d[b.toNat % 16]!])
  -- golden frames from python-snap7's encode_sd1, encode_sd2 and encode_sd3
  check ((Ppi.encodeSd1 2 0 0x5C).toOption.map hex == some "1002005c5e16") "PPI SD1 frame"
  check ((Ppi.encodeSd2 2 0 0x6C [0x32, 0x01]).toOption.map hex == some "6805056802006c3201a116") "PPI SD2 frame"
  check ((Ppi.encodeSd3 2 0 0x6C ((List.range 8).map UInt8.ofNat)).toOption.map hex ==
    some "a202006c00010203040506078a16") "PPI SD3 frame"
  check ((Ppi.encodeSd1 127 0 0).toOption.isNone && (Ppi.encodeSd3 2 0 0 [1]).toOption.isNone &&
    (Ppi.encodeSd2 2 0 0 (List.replicate 247 0)).toOption.isNone) "PPI encoders refuse bad input"
  check ((Ppi.decodeFrame [0xE5]).toOption == some .sc) "PPI SC"
  check ((Ppi.decodeFrame [0x68, 0x05, 0x05, 0x68, 0x02, 0x00, 0x6C, 0x32, 0x01, 0xA1, 0x16]).toOption ==
    some (.sd2 2 0 0x6C [0x32, 0x01])) "PPI SD2 reads back"
  check ((Ppi.decodeFrame [0x68, 0x05, 0x05, 0x68, 0x02, 0x00, 0x6C, 0x32, 0x01, 0xA2, 0x16]).toOption.isNone)
    "PPI checksum checked"
  check ((Ppi.decodeFrame [0x68, 0x05, 0x06, 0x68, 0x02, 0x00, 0x6C, 0x32, 0x01, 0xA1, 0x16]).toOption.isNone)
    "PPI repeated length checked"
  let read := Ppi.readFrame [0x10, 0x02, 0x00, 0x5C, 0x5E, 0x16, 0xE5]
  check (read.1.toOption == some (.sd1 2 0 0x5C) && read.2 == [0xE5]) "PPI stream read"
  -- PPITransport.exchange: SC acknowledgement, one poll, the reply
  let link : Ppi.Link := ⟨2, 0, 3⟩
  let reply := Ppi.frameBytes (.sd2 0 2 0x08 [0x32, 0x03])
  let (w, r, rest) := Ppi.exchange link [0x32, 0x01] (0xE5 :: reply ++ [0x16])
  check (w.map hex == ["6805056802006c3201a116", "1002005c5e16"] && r.toOption == some [0x32, 0x03] && rest == [0x16])
    "PPI exchange"
  let (w, r, _) := Ppi.exchange link [0x32, 0x01] [0xE5, 0xE5, 0xE5]
  check (w.map hex == ["6805056802006c3201a116", "1002005c5e16", "1002007c7e16", "1002005c5e16"] &&
    r.toOption.isNone) "PPI exchange toggles the poll and times out"
  -- PPIClient.read_area and write_area requests, from python-snap7
  check ((Ppi.readRequest 5 .v 10 4 240).toOption.map hex == some "320100000005000e00000401120a10020004000184000050")
    "PPI V read request"
  check ((Ppi.writeRequest 5 .c 3 [0, 1, 0, 2] 240).toOption.map hex ==
    some "320100000005000e00080501120a101e000200001e0000030004002000010002") "PPI counter write request"
  check ((Ppi.readRequest 5 .ai 0 115 246).toOption.isNone && (Ppi.writeRequest 5 .ai 0 [1] 240).toOption.isNone)
    "PPI requests refuse what does not fit"

def testDiscovery : IO Unit := do
  let hex (bytes : List UInt8) : String := String.join (bytes.map fun b =>
    let d := "0123456789abcdef".toList
    String.ofList [d[b.toNat / 16]!, d[b.toNat % 16]!])
  let me : List UInt8 := [0x02, 0, 0, 0, 0, 0x01]
  -- the Identify-All request pnio-dcp sends
  check (hex (Discovery.encodeIdentifyRequest Discovery.identifyMulticast me 1) ==
    "010ecf0000000200000000018892fefe05000000000100800004ffff0000") "DCP Identify-All request"
  -- a response: name of station "plc-1" (odd, padded), IP block, device family
  let plc : List UInt8 := [0x00, 0x1B, 0x1B, 0x12, 0x34, 0x56]
  let device : Discovery.Device := ⟨"plc-1".toUTF8.toList, [192, 168, 0, 10], plc, [255, 255, 255, 0],
    [192, 168, 0, 1], "S7-1500".toUTF8.toList⟩
  let frame := Discovery.encodeFrame (Discovery.responseOf me 1 device)
  match Discovery.responseFor me 1 frame with
  | .ok (some f) => check ((Discovery.deviceOf f).toOption == some device) "DCP response reads back as the device"
  | _ => check false "DCP response reads back as the device"
  check ((Discovery.responseFor me 2 frame).toOption == some none) "DCP response to another request is ignored"
  check ((Discovery.responseFor me 1 (frame.set 15 0x93)).toOption.isNone) "DCP EtherType checked"
  check ((Discovery.decodeFrame (frame.take (frame.length - 1))).toOption.isNone) "DCP truncated block refused"

def testSzlRecords : IO Unit := do
  -- S7-1500 style SZL 0x0011: catalog record (no version), firmware record V2.9.2, boot loader V3.3.0.
  let mlfb := Server.padTo 20 0x20 (Server.ascii "6ES7 511-1AK02-0AB0")
  let record (index : Nat) (tail : List UInt8) := Partner.be16 index ++ mlfb ++ tail
  let d := Partner.be16 28 ++ Partner.be16 3 ++ record 1 [0, 0, 0, 0, 0, 0] ++ record 7 [0, 0, 0x56, 2, 9, 2] ++
    record 0x81 [0, 0, 0x56, 3, 3, 0]
  let o := SzlRecords.orderCode d
  check (o.code == Server.ascii "6ES7 511-1AK02-0AB0" && o.v1 == 2 && o.v2 == 9 && o.v3 == 2)
    "order code takes the firmware record, not the boot loader"
  -- S7-300 text records: the MLFB is found by searching for 6ES7.
  let text := Server.ascii "CPU 315-2 PN/DP 6ES7 315-2EH14-0AB0 " ++ [0, 3, 2, 4] ++ List.replicate 16 0x20
  let flat := SzlRecords.orderCode (Partner.be16 28 ++ Partner.be16 2 ++ text)
  check (flat.code == Server.ascii "6ES7 315-2EH14-0AB0" && flat.v1 == 3 && flat.v2 == 2 && flat.v3 == 4)
    "order code reads S7-300 text records"
  check (SzlRecords.cpuState (SzlRecords.encodeCpuState 0x4302 0x48) == some .run) "RUN after STOP is RUN"
  check (SzlRecords.cpuState (SzlRecords.encodeCpuState 0x4304 0x03) == some .stop) "STOP variant is STOP"
  check (SzlRecords.cpuState [0, 20, 0, 1, 0x43, 0x02, 0xFF] == none) "a short state reply raises"
  check (SzlRecords.cpInfo [0, 40, 0, 1, 0, 1, 0x01, 0xE0] == ⟨480, 0, 0, 0⟩) "CP info reads what is there"
  IO.println "SZL record tests passed"

def testServer : IO Unit := do
  let spec : List UInt8 := [0x12, 0x0A, 0x10, 0x02, 0x00, 0x02, 0x00, 0x01, 0x84, 0x00, 0x00, 0x10]
  let write : List UInt8 := [0x32, 0x01, 0, 0, 0, 1, 0, 14, 0, 6, 0x05, 0x01] ++ spec ++ [0x00, 0x04, 0x00, 0x10, 0xAA, 0xBB]
  let read : List UInt8 := [0x32, 0x01, 0, 0, 0, 2, 0, 14, 0, 0, 0x04, 0x01] ++ spec
  let now : Server.Clock := ⟨2026, 12, 16, 17, 5, 9, 123, 4⟩
  let s : Server.State := { cpu := 4, mem := [⟨0x84, 1, [1, 2, 3, 4], false⟩] }
  let (wr, s') := Server.handle now s write
  check (wr == .reply (Server.ackData 1 [0x05, 0x01] [0xFF])) "server acknowledges a DB write"
  check ((Server.handle now s' read).1 == .reply (Server.ackData 2 [0x04, 0x01] [0xFF, 0x04, 0x00, 0x10, 0xAA, 0xBB]))
    "server reads back what was written"
  check ((Server.handle now { cpu := 4, mem := [⟨0x84, 1, [1, 2, 3, 4], true⟩] } write).1 ==
    .reply (Server.ackData 1 [0x05, 0x01] [0x03])) "server refuses a write to a read-only area"
  check ((Server.handle now s (read.take 20)).1 == .silent) "server ignores a truncated job"
  -- USER_DATA: read the clock, read SZL 0x0424 (STOP), set a clock the server refuses (century 0x20)
  let userData (seq : UInt8) (group sub : UInt8) (data : List UInt8) : List UInt8 :=
    [0x32, 0x07, 0, 0, 0, seq, 0, 8] ++ [UInt8.ofNat (data.length / 256), UInt8.ofNat data.length] ++
      [0x00, 0x01, 0x12, 0x04, 0x11, 0x40 ||| group, sub, 0x00] ++ data
  check ((Server.handle now s (userData 3 7 1 [0x0A, 0, 0, 0])).1 ==
    .reply (Server.userDataReply 3 7 1 0 (some [0, 0x20, 0x26, 0x12, 0x16, 0x17, 0x05, 0x09, 0x12, 0x34])))
    "server reads its clock in BCD"
  check ((Server.handle now s (userData 4 4 1 [0xFF, 0x09, 0, 4, 0x04, 0x24, 0, 0])).1 ==
    .reply (Server.userDataReply 4 4 1 0 (some ([0x04, 0x24, 0, 0, 0, 20, 0, 1, 0x43, 0x04, 0xFF, 4] ++
      List.replicate 16 0)))) "server answers SZL 0x0424 with its CPU state"
  check ((Server.handle now s (userData 5 7 2 ([0xFF, 0x09, 0, 10] ++ [0, 0x20, 0x26, 0x12, 0x16, 0x17, 5, 9, 0x12, 0x34]))).1 ==
    .reply (Server.userDataReply 5 7 2 0 none)) "server accepts a clock with century 0x20"
  -- a download of two bytes into DB 1: request, fragment, end
  let ascii (text : String) : List UInt8 := text.toList.map fun c => UInt8.ofNat c.toNat
  let dlParams := [0x1A, 0, 1, 0, 0, 0, 0, 0, 0x09, 0x5F, 0x30, 0x41] ++ ascii "00001" ++ [0x50, 0x0D, 0x31] ++
    ascii "000002" ++ ascii "000002"
  let (sent1, d1) := Server.serve now s ([0x32, 0x01, 0, 0, 0, 7, 0, 32, 0, 0] ++ dlParams)
  check (sent1.length == 2 && d1.download.isSome) "server acknowledges a download and asks for a fragment"
  let (sent2, d2) := Server.serve now d1 [0x32, 0x03, 0, 0, 0, 8, 0, 2, 0, 6, 0, 0, 0x1B, 0x00, 0, 2, 0, 0xFB, 0xAA, 0xBB]
  check (sent2.length == 1) "server asks for the end of the download"
  let (sent3, d3) := Server.serve now d2 [0x32, 0x03, 0, 0, 0, 9, 0, 1, 0, 0, 0, 0, 0x1C]
  check (sent3.isEmpty && d3.download.isNone && (Server.lookup d3.mem 0x84 1).map (·.data) == some [0xAA, 0xBB, 3, 4])
    "server stores a finished download"
  -- a TCP session: connection request with TSAPs, a setup job split over two data frames
  let cr : List UInt8 := [3, 0, 0, 22, 17, 0xE0, 0, 0, 0x12, 0x34, 0, 0xC0, 1, 9, 0xC1, 2, 1, 0, 0xC2, 2, 1, 2]
  let setup : List UInt8 := [0x32, 0x01, 0, 0, 0, 9, 0, 8, 0, 0, 0xF0, 0, 0, 1, 0, 1, 0x03, 0xC0]
  let frames := Server.dtFrame (setup.take 5) false ++ Server.dtFrame (setup.drop 5) true
  let cc : List UInt8 := [3, 0, 0, 22, 17, 0xD0, 0x12, 0x34, 0, 1, 0, 0xC0, 1, 9, 0xC1, 2, 1, 0, 0xC2, 2, 1, 2]
  let reply := Server.tpkt ([2, 0xF0, 0x80] ++ Server.handleSetup ⟨1, 9, setup.drop 10, []⟩)
  check ((Server.session now s (cr ++ frames)).1 == cc ++ reply) "server session confirms and answers a split job"
  check ((Server.session now s (cr ++ Server.tpkt [6, 0x80, 0, 0, 0, 1, 0])).1 == cc ++ Server.dcBytes ⟨0x1234, 9, none, none⟩)
    "server session confirms a disconnect"

def testPartner : IO Unit := do
  let hexByte (b : UInt8) : String :=
    let digits := Nat.toDigits 16 b.toNat
    String.mk (if digits.length < 2 then '0' :: digits else digits)
  let hex (bytes : List UInt8) : String := String.join (bytes.map hexByte)
  let first : Partner.BsendUnit :=
    ⟨0x1234, 0, 5, true, 0x11223344, some 3, [1, 2, 3]⟩
  let next : Partner.BsendUnit := ⟨0x1235, 7, 5, false, 1, none, [0xaa, 0xbb]⟩
  check (hex (Partner.encodeBsend first) ==
    "320700001234000c0011000112081246010005000000ff09000d12061300112233440003010203") "first data unit"
  check (hex (Partner.encodeBsend next) ==
    "320700001235000c000e000112081246010705010000ff09000a1206130000000001aabb") "following data unit"
  check (hex (Partner.encodeAck ⟨0x1234, 7, 0⟩) == "320700001234000c00040001120812860107000000000a000000") "ack"
  -- _build_partner_data_pdu_u(b"\x01\x02\x03", b"\xaa\xbb", item_count=2, r_id=0x11223344)
  let usend : Partner.UsendFrame := ⟨0, 0x11223344, [[1, 2, 3], [0xaa, 0xbb]]⟩
  check (hex (Partner.encodeUsend usend) ==
    "320700000000000a001200011206130011223344ff020002000400180102030000040010aabb") "USEND frame"
  check ((Partner.decodeUsend (Partner.encodeUsend usend)).toOption == some usend) "USEND reads back"
  -- b_send with a 40-byte PDU: 4 bytes, then 6 per fragment
  let block : List UInt8 := (List.range 15).map UInt8.ofNat
  check ((Partner.chunks 4 6 block).map List.length == [4, 6, 5]) "BSEND fragments"
  let units := Partner.bsendUnits 40 9 1 7 (Partner.nextSeq 255) block
  check (units.map (·.sequence) == [0, 1, 1] && units.map (·.last) == [false, false, true]) "BSEND sequence numbers"
  match Partner.recvLoop (.init 255) (units.map .bsend) with
  | .ok (.block d, st) => check (d == block && st.acks == [(9, 1), (9, 1), (9, 1)]) "BSEND reassembly"
  | _ => check false "BSEND reassembly"
  check ((Partner.decodeBsend (Partner.encodeBsend first)).toOption == some first) "first unit reads back"
  check ((Partner.decodeBsend (Partner.encodeBsend next)).toOption == some next) "following unit reads back"
  let frame := Partner.encodeBsend next
  check ((Partner.decodeBsend (frame ++ [0])).toOption == none) "a trailing byte is refused"
  check ((Partner.decodeBsend (frame.set 21 2)).toOption == none) "a last-unit flag of 2 is refused"
  check ((Partner.decodeBsend (frame.set 22 0xFE)).toOption == none) "a return code other than 0xFF is refused"
  check ((Partner.decodeBsend (frame.set 25 0x0B)).toOption == none) "a wrong data-block length is refused"
  check ((Partner.decodeBsend (frame.take 30)).toOption == none) "a truncated frame is refused"

def main : IO Unit := do
  testClientErrorCategories
  testBinary
  testChunking
  testLifecycle
  testDownloadState
  testUploadState
  testUploadResponseValidation
  testTPKTRoundTrip
  testTPKTRejectsMalformedFrames
  testTPKTIgnoresReservedInput
  testTPKTSizeBoundary
  testTPKTConformanceCorpus
  Conformance.S7.validate
  Conformance.Operations.validate
  Conformance.Values.validate
  Conformance.Conversations.validate
  MultiResponseAssuranceTests.run
  UserDataAssuranceTests.run
  Conformance.Sessions.validate
  SessionAssuranceTests.run
  AdvancedDecoderAssuranceTests.run
  Conformance.ManagementPdus.validate
  MutationTests.run
  ExpandedMutationTests.run
  StatefulFaultTests.run
  ValueCodecAssuranceTests.run
  ExtendedValueAssuranceTests.run
  NonemptyStringAssuranceTests.run
  ClockCodecAssuranceTests.run
  BitUpdateAssuranceTests.run
  ValueDecoderAssuranceTests.run
  RetryProgressTests.run
  RetryBudgetTests.run
  CorrelationTests.run
  RealDeviceTests.run
  RealControllerTests.run
  RealS7300CounterTimerTests.run
  RealS7300UploadTests.run
  NativeRequestTests.run
  WriteProvenanceTests.run
  UserDataCompletionTests.run
  TransportResourceTests.run
  HardCloseTests.run
  TimeoutTests.run
  ConnectionBudgetTests.run
  MultiSemanticsTests.run
  BatchingTests.run
  testUserDataAssembly
  DbLayoutConformance.validate
  testTagAddress
  testLogo
  testPartner
  testPpi
  testDiscovery
  testServer
  testSzlRecords
  check (Transport.earlierReceiveDeadline none none == none &&
    Transport.earlierReceiveDeadline (some 10) none == some 10 &&
    Transport.earlierReceiveDeadline none (some 20) == some 20 &&
    Transport.earlierReceiveDeadline (some 30) (some 20) == some 20 &&
    Transport.earlierReceiveDeadline (some 10) (some 20) == some 10)
    "exchange/transfer deadline minimum failed"
  testCOTPConnectionRequest
  testCOTPDataRoundTrip
  testCOTPConformanceCorpus
  testS7SetupCommunication
  testS7ResponseDecoding
  testS7DbVectors
  testS7AreaVectors
  testCounterTimerSingleRequest
  testValues
  testS7MultiVectors
  testS7ManagementVectors
  testS7AdvancedVectors
  IO.println "All s7-lean tests passed."
