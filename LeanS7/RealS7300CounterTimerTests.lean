import LeanS7.Client

/-! Regression vectors from a run of python-snap7 3.6.0 against a physical S7-300 on
2026-12-01 (`reports/real-s7-300-counters-timers-2026-12-01.md`): a CPU 315-2 DP
(6ES7 315-2AG10-0AB0, FW V2.0.8) at a negotiated PDU of 240 bytes, whose program loads counter
`n` with C#n and timer `n` with S5T#ns for n = 0..255. Each string is an S7 PDU exactly as
captured, without TPKT and COTP. They pin the counter/timer addressing that run established:
the address field is the counter or timer number, odd numbers included, a long read
advances by the elements transferred, and numbers past the CPU's range are refused with item
code 0x05. They qualify nothing about other CPUs, firmware, PDU sizes or writes. -/

namespace LeanS7.RealS7300CounterTimerTests

open LeanS7

-- Single reads of C7, C111, T7 and T111 (odd numbers), and the refused C256.
-- The 256-counter read in three requests: 111 counters at 0, 111 at 111, 34 at 222.
private def c7Request : String :=
  "320100000007000e00000401120a101c000100001c000007"
private def c7Reply : String :=
  "3203000000070002000600000401ff0900020007"
private def c111Request : String :=
  "320100000009000e00000401120a101c000100001c00006f"
private def c111Reply : String :=
  "3203000000090002000600000401ff0900020111"
private def t7Request : String :=
  "320100000025000e00000401120a101d000100001d000007"
private def t7Reply : String :=
  "3203000000250002000600000401ff0900020700"
private def t111Request : String :=
  "320100000027000e00000401120a101d000100001d00006f"
private def t111Reply : String :=
  "3203000000270002000600000401ff0900022111"
private def chunk0Request : String :=
  "32010000001d000e00000401120a101c006f00001c000000"
private def chunk0Reply : String :=
  "32030000001d000200e200000401ff0900de000000010002000300040005000600070008000900100011001200130014001500160017001800190020002100220023002400250026002700280029003000310032003300340035003600370038003900400041004200430044004500460047004800490050005100520053005400550056005700580059006000610062006300640065006600670068006900700071007200730074007500760077007800790080008100820083008400850086008700880089009000910092009300940095009600970098009901000101010201030104010501060107010801090110"
private def chunk1Request : String :=
  "32010000001e000e00000401120a101c006f00001c00006f"
private def chunk1Reply : String :=
  "32030000001e000200e200000401ff0900de011101120113011401150116011701180119012001210122012301240125012601270128012901300131013201330134013501360137013801390140014101420143014401450146014701480149015001510152015301540155015601570158015901600161016201630164016501660167016801690170017101720173017401750176017701780179018001810182018301840185018601870188018901900191019201930194019501960197019801990200020102020203020402050206020702080209021002110212021302140215021602170218021902200221"
private def chunk2Request : String :=
  "32010000001f000e00000401120a101c002200001c0000de"
private def chunk2Reply : String :=
  "32030000001f0002004800000401ff0900440222022302240225022602270228022902300231023202330234023502360237023802390240024102420243024402450246024702480249025002510252025302540255"
private def c256Request : String :=
  "320100000011000e00000401120a101c000100001c000100"
private def c256Refused : String :=
  "320300000011000200040000040105000000"

private def require (value : Bool) (label : String) : IO Unit :=
  unless value do throw <| IO.userError s!"real S7-300 counter/timer vectors: {label}"

private def hexValue (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

private def hex (text : String) : ByteArray :=
  let rec go : List Char -> ByteArray -> ByteArray
    | high :: low :: rest, acc => go rest (acc.push (UInt8.ofNat (hexValue high * 16 + hexValue low)))
    | _, acc => acc
  go text.toList ByteArray.empty

private def request (reference : UInt16) (range : S7.MemoryRange) : Option ByteArray :=
  match S7.encodeAreaRead reference range with
  | .ok packet => some packet
  | .error _ => none

private def payload (reference : UInt16) (area : S7.Area) (count : Nat) (reply : String) :
    Option ByteArray :=
  match S7.decodeResponse (hex reply) >>= S7.decodeAreaRead reference area (count * 2) with
  | .ok data => some data
  | .error _ => none

private def words (data : ByteArray) : List UInt16 :=
  (List.range (data.size / 2)).map fun index =>
    (data.get! (2 * index)).toUInt16 <<< 8 ||| (data.get! (2 * index + 1)).toUInt16

private def counters (start count : Nat) : S7.MemoryRange :=
  { area := .counters, dbNumber := 0, start, count }

private def timers (start count : Nat) : S7.MemoryRange :=
  { area := .timers, dbNumber := 0, start, count }

def run : IO Unit := do
  -- The library sends the captured requests byte for byte; the address is the number.
  require (request 0x0007 (counters 7 1) == some (hex c7Request)) "C7 request"
  require (request 0x0009 (counters 111 1) == some (hex c111Request)) "C111 request"
  require (request 0x0025 (timers 7 1) == some (hex t7Request)) "T7 request"
  require (request 0x0027 (timers 111 1) == some (hex t111Request)) "T111 request"
  require (request 0x0011 (counters 256 1) == some (hex c256Request)) "C256 request"

  -- The replies decode to the loaded values: C#7, C#111, S5T#7s (700 x 10 ms) and
  -- S5T#111s (111 x 1 s).
  let single (reference : UInt16) (area : S7.Area) (reply : String) : Option UInt16 :=
    (payload reference area 1 reply).bind fun data => (words data).head?
  require (single 0x0007 .counters c7Reply == some 0x0007) "C7 word"
  require ((single 0x0007 .counters c7Reply).bind Value.counterValue == some 7) "C7 value"
  require ((single 0x0009 .counters c111Reply).bind Value.counterValue == some 111) "C111 value"
  require ((single 0x0025 .timers t7Reply).bind Value.timerMilliseconds == some 7000) "T7 value"
  require ((single 0x0027 .timers t111Reply).bind Value.timerMilliseconds == some 111000)
    "T111 value"
  require (payload 0x0011 .counters 1 c256Refused == none) "refused C256 accepted"

  -- The chunk plan for 256 counters at PDU 240 is the captured one: the request
  -- references 0x1d..0x1f, 111 counters at 0, 111 at 111 and 34 at 222.
  let plan := MultiValidation.chunkRanges (counters 0 256)
    (Chunking.counts 256 (MultiValidation.readMaximum 240 .counters))
  require (plan.map (fun chunk => (chunk.wireAddress, chunk.count)) == [(0, 111), (111, 111), (222, 34)])
    "256-counter chunk plan"
  let captured := [(0x001d, chunk0Request, chunk0Reply), (0x001e, chunk1Request, chunk1Reply),
    (0x001f, chunk2Request, chunk2Reply)]
  require (plan.length == captured.length) "chunk count"
  let mut assembled := ByteArray.empty
  for (chunk, (reference, sent, reply)) in plan.zip captured do
    require (request reference chunk == some (hex sent)) s!"chunk request at {chunk.start}"
    match payload reference .counters chunk.count reply with
    | some data => assembled := assembled ++ data
    | none => throw <| IO.userError s!"real S7-300 counter/timer vectors: chunk reply at {chunk.start}"
  -- The assembled 512 bytes are counters 0..255 in order, each holding its own number.
  require (assembled.size == 512) "assembled size"
  require ((words assembled).map Value.counterValue == (List.range 256).map some)
    "assembled counters are not 0..255"

  -- BCD decoding: a nibble above 9 is not a value.
  require (Value.counterValue 0x00a0 == none) "non-BCD counter word accepted"
  require (Value.timerMilliseconds 0x0099 == some 990) "S5TIME 99 x 10 ms"
  require (Value.timerMilliseconds 0x3999 == some 9990000) "S5TIME 999 x 10 s"
  IO.println "real S7-300 counter/timer vectors passed"

end LeanS7.RealS7300CounterTimerTests
