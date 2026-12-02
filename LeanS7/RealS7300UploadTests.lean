import LeanS7.Client
import LeanS7.Upload

/-! Regression vectors from lean-s7's block uploads from a physical S7-300 on 2026-12-02
(`reports/real-s7-300-block-upload-2026-12-02.md`): a CPU 315-2 DP (6ES7 315-2AG10-0AB0,
FW V2.0.8) at a negotiated PDU of 240 bytes. The strings are S7 PDUs as captured, without
TPKT and COTP. The fragment replies keep only the captured header: the block bytes are
replaced by zeros, because they are the controller owner's program. -/

namespace LeanS7.RealS7300UploadTests

open LeanS7

private def startOb1Request : String :=
  "320100000002001200001d00000000000000095f3038303030303141"
private def startOb1Reply : String :=
  "3203000000020010000000001d000100000000070730303030313434"
private def startFc12Request : String :=
  "320100000008001200001d00000000000000095f3043303030313241"
private def startFc12Reply : String :=
  "3203000000080010000000001d000100000000070730303032363538"
private def fragmentRequest : String :=
  "320100000009000800001e00000000000007"
/-- Header of a fragment with more to follow: 222 block bytes after it. -/
private def moreFragmentHeader : String :=
  "320300000009000200e200001e0100de00fb"
private def lastFragmentRequest : String :=
  "320100000014000800001e00000000000007"
/-- Header of the last fragment: 216 block bytes after it. -/
private def lastFragmentHeader : String :=
  "320300000014000200dc00001e0000d800fb"
private def endRequest : String :=
  "320100000015000800001f00000000000007"
private def endReply : String :=
  "3203000000150001000000001f"

private def require (value : Bool) (label : String) : IO Unit :=
  unless value do throw <| IO.userError s!"real S7-300 upload vectors: {label}"

private def hexValue (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

private def hex (text : String) : ByteArray :=
  let rec go : List Char -> ByteArray -> ByteArray
    | high :: low :: rest, acc => go rest (acc.push (UInt8.ofNat (hexValue high * 16 + hexValue low)))
    | _, acc => acc
  go text.toList ByteArray.empty

private def same (encoded : Except S7.EncodeError ByteArray) (expected : String) : Bool :=
  match encoded with
  | .ok packet => packet == hex expected
  | .error _ => false

/-- A captured fragment header followed by `count` zero bytes in place of the block bytes. -/
private def fragment (reference : UInt16) (header : String) (count : Nat) :
    Except DecodeError S7.UploadFragment :=
  S7.decodeResponse (hex header ++ ByteArray.mk (Array.replicate count 0)) >>=
    S7.decodeUploadFragment reference

private def started (reference : UInt16) (reply : String) : Option S7.StartUploadResponse :=
  match S7.decodeResponse (hex reply) >>= S7.decodeStartUpload reference with
  | .ok start => some start
  | .error _ => none

def run : IO Unit := do
  require (same (S7.encodeStartUpload 0x0002 .organizationBlock 1) startOb1Request) "start OB1"
  require (same (S7.encodeStartUpload 0x0008 .function 12) startFc12Request) "start FC12"
  require (same (S7.encodeUpload 0x0009 7) fragmentRequest) "first fragment request"
  require (same (S7.encodeUpload 0x0014 7) lastFragmentRequest) "last fragment request"
  require (same (S7.encodeEndUpload 0x0015 7) endRequest) "end request"
  require (started 0x0002 startOb1Reply == some { uploadId := 7, loadSize := some 144 }) "OB1 start reply"
  require (started 0x0008 startFc12Reply == some { uploadId := 7, loadSize := some 2658 })
    "FC12 start reply"

  -- Eleven full fragments and a 216-byte last one complete the declared 2658 bytes.
  let some more := (fragment 0x0009 moreFragmentHeader 222).toOption
    | throw <| IO.userError "real S7-300 upload vectors: fragment rejected"
  let some last := (fragment 0x0014 lastFragmentHeader 216).toOption
    | throw <| IO.userError "real S7-300 upload vectors: last fragment rejected"
  require (!more.isLast && more.data.size == 222) "fragment with more to follow"
  require (last.isLast && last.data.size == 216) "last fragment"
  let upload (full : Nat) : Except DecodeError Nat := do
    let mut state ← Upload.start 65536 (some 2658)
    for _ in List.range full do
      state := (← Upload.accept state more).after
    state := (← Upload.accept state last).after
    return (← Upload.finish state).assembly.data.size
  require ((upload 11).toOption == some 2658) "FC12 assembly"
  require ((upload 10).toOption == none) "short FC12 upload accepted"
  match S7.decodeResponse (hex endReply) >>= S7.decodeEndUpload 0x0015 with
  | .ok _ => pure ()
  | .error _ => throw <| IO.userError "real S7-300 upload vectors: end reply rejected"
  IO.println "real S7-300 upload vectors passed"

end LeanS7.RealS7300UploadTests
