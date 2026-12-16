# Client behaviour

What the s7-lean client does, beyond what the [README](../README.md) summarizes: its
operations, how it bounds IO with deadlines and retries, and how to use it from Lean. The
checked properties behind each part are in the [completeness matrix](COMPLETENESS.md).

## Operations

- bounded immutable packet cursor
- big-endian integer encoding and decoding
- strict TPKT encoding and decoding
- strict S7 job encoding and decoding
- composed TPKT/COTP/S7 job packet encoding and decoding
- composed TPKT/COTP/S7 ACK_DATA packet encoding and response decoding
- COTP connection-request encoding
- COTP connection-confirmation decoding
- machine-checked COTP connection-confirmation reference and class validation
- bounded, order-independent COTP TLV parameter decoding with last-duplicate lookup
- machine-checked COTP TPDU-size bounds and confirmation negotiation validation
- live-stack rejection tests for invalid COTP references, transport class, TPDU
  size, and incompatible S7 PDU negotiation
- COTP data TPDU encoding and decoding
- ordered COTP data-TPDU reassembly with machine-checked append/EOT invariants
- S7 job framing and setup-communication request encoding
- machine-checked setup-communication request size and codec round trip
- machine-checked lower bound for accepted negotiated S7 PDU budgets
- IPv4 TCP transport and ISO-on-TCP session negotiation
- classic S7 client connection and PDU-length negotiation
- cross-validated negotiated S7 PDU and COTP TPDU payload budgets
- PDU-aware, chunked `Client.readArea` and `Client.writeArea`
- machine-checked gap-free chunk coverage and per-chunk size bounds used by those transfers
- DB, process-input, process-output, marker, counter, and timer accessors
- machine-checked memory-range count, area, alignment, and 24-bit address invariants
- machine-checked exact single-read and single-write request budget formulas
- big-endian integer, REAL/LREAL, bit, STRING, and WSTRING DB accessors
- machine-checked fixed-width signed and unsigned integer round trips and sizes
- multi-variable reads and writes with item-count and PDU-aware batching
- proof-carrying batch plans used by the client, including ordered partitions,
  item counts, request/response budgets, and write payload-size invariants
- IPv4, IPv6, and hostname endpoints with configurable deadlines and TSAP routing
- serialized requests, stale-response filtering, bounded reconnect, and COTP disconnect
- reconnect rejection when a smaller negotiated PDU would invalidate an
  already-planned request or transfer chunk
- strict COTP disconnect decoding with fixed connection/disconnect request sizes
- a machine-checked lifecycle transition system used by connect, reconnect, transport close, and disconnect
- machine-checked response-reference, PLC-status, and function validation invariants
- machine-checked wire-reference extraction for encoded jobs and ACK_DATA responses
- machine-checked ACK_DATA response length and codec round-trip properties
- machine-checked complete-stack ACK_DATA packet round-trip properties
- machine-checked multi-item batching order, coverage, item-count bounds, and
  negotiated request/response PDU budgets
- fragmented SZL reads and the SZL directory
- machine-checked USER_DATA section sizes and request-reference encoding
- typed order-code, CPU, communication-processor, protection, and CPU-state queries
- PLC clock get/set using validated S7 `DATE_AND_TIME` values
- CPU hot start, cold start, and stop operations
- classic S7 session-password enter/clear operations
- block counts, block lists, and typed block metadata
- fragmented MC7 and full load-memory block uploads
- validated upload lengths and continuation flags, with machine-checked bounded
  assembly, byte order, continuation progress, and completion properties
- PLC-driven fragmented block downloads, insertion, and deletion
- exact machine-checked PLC-driven download-fragment size
- machine-checked PLC-driven download phases, ordered fragment-prefix coverage,
  final-completion guard, and negotiated response-budget bound
- live-stack rejection of malformed SZL and upload fragments, including
  continuation limits and end-upload cleanup
- memory compression and RAM-to-ROM copy commands
- force-table reads and input/output process-image bit overrides
- a validated raw S7 PDU exchange escape hatch
- PLC4X (`DB1.DBX0.5:BOOL`, `DB1:10:REAL[5]`, `MW20:WORD`) and nodeS7 (`DB1,R4`, `M10.5`)
  tag-address parsing as python-snap7's tag parser does it, with a machine-checked
  PLC4X render/parse round trip (`TagAddress.parsePlc4x_renderPlc4x`) and a differential
  fuzzer against python-snap7 (`integration/tag_address_fuzz.py`)
- LOGO! VM addresses (`V10.3`, `V10`, `VW20`, `VD30`) as python-snap7's LOGO! client parses
  and reads them, with a machine-checked render/parse round trip (`Logo.parseVm_renderVm`)
  and a differential fuzzer against python-snap7 (`integration/logo_address_fuzz.py`)
- partner (peer-to-peer) BSEND data frames and acknowledgements, with machine-checked
  round trips (`Partner.decodeBsend_encodeBsend`), canonical forms
  (`Partner.decodeBsend_canonical`) and a differential fuzzer against python-snap7's
  `Partner` (`integration/partner_fuzz.py`)
- protocol-vector and malformed-input tests
- machine-checked binary-word, TPKT, COTP data, S7 job, and complete outbound
  packet size/round-trip properties
- end-to-end tests against the python-snap7 emulator

Next: close the finite emulator-only gates in the completion matrix, strengthen
independent interoperability evidence, and validate explicit real-controller
profiles. A native Lean emulator remains useful where it supports those goals,
but is not a completeness requirement.

## Transport, deadlines, retries and write outcomes

This is a classic S7comm client. S7comm Plus, including optimized symbolic
access on newer controllers, is a different protocol and is not implemented.

The current transport accepts IPv4, IPv6, and DNS hostnames and reassembles
segmented COTP data TPDUs until the end-of-transmission flag.
Reassembly rejects cumulative payloads beyond the negotiated S7 PDU budget before
appending the offending segment. Before negotiation, the default cap is 65535
bytes. The size-bound theorem is included in the core assurance contract.
Reassembly also limits a TSDU to 4096 segments, even with no receive deadline;
low-level receive methods accept a trailing `maxSegments` override. TPKT version,
minimum length, and the remaining body budget are checked before receiving a
declared body. Empty segments consume the segment budget.
Scripted peers test exact-budget acceptance, single and cumulative overflow,
missing EOT, truncated headers, and stale-response exhaustion. Each receive uses
one monotonic deadline across TCP fragments, TPKT headers/payloads, and COTP
segments; stale responses share the same deadline within an exchange attempt.
Continuous small or empty segments cannot refresh that deadline. Sends are
bounded too: a send that misses its deadline (`operationTimeoutMs` for requests,
the connection budget during setup) or fails closes the socket, which cancels
the pending native write, so a peer that stops reading cannot stall the client.
The deadlines do not bound the total duration of multiple reconnect attempts.
Timer budgets must be between 0 and 4,294,967,295 milliseconds; larger values
reject as invalid input rather than wrapping. Generic timeout races use native
cancellable timers, not sleeping worker tasks. A TCP connect that runs out of
budget is cancelled by closing its socket; a DNS lookup has no socket and is
only abandoned. Resolved endpoints are deduplicated in order, and a protocol
failure during connection negotiation does not trigger address fallback.
`connectTimeoutMs` now shares one absolute budget across DNS, all distinct TCP
candidates, COTP negotiation, and S7 setup. S7 setup also obeys the earlier
`operationTimeoutMs` deadline. Failed setup closes the socket directly rather
than starting a separately timed graceful disconnect. `disconnect` spends one
`operationTimeoutMs` budget on the COTP disconnect request and a graceful
shutdown, then closes the socket in every case. These are IO deadlines, not a
hard real-time guarantee.

Uploads, downloads, chunked memory reads/writes, multi-item calls, SZL reads,
and segmented block lists additionally share one absolute
receive deadline for the whole transfer. `ClientConfig.transferReceiveTimeoutMs`
defaults to 30000 ms; `none` disables this whole-transfer budget but retains
`operationTimeoutMs` for each exchange. The earlier deadline applies, and a
continuation, retry, or upload cleanup does not refresh the transfer budget.
Only the initial exchange can automatically reconnect; subsequent chunks and
batches are not retried after a partially completed transfer. Download completion
and insertion acknowledgements remain inside the original receive budget.
Each send within a transfer is bounded by `operationTimeoutMs`.

Reconnect retries also depend on operation safety. Typed read-only operations
may retry their initial exchange when `reconnectRetries` is nonzero. Writes,
CPU/clock/security commands, raw exchanges, and upload-session allocation do not
replay by default: a missing acknowledgement does not mean the PLC did nothing.
`allowPotentiallyMutatingRetries := true` explicitly accepts possible duplicate
side effects; it does not provide exactly-once execution or retry later chunks.
Retries belong to an already-active operation. Newly queued requests do not
reconnect a session closed by an earlier terminal failure or explicit disconnect.
After an operation exhausts its retries and leaves the client disconnected,
create a new client with `Client.connect`; a later request cannot restart it.
`Client.pendingOperationCount` reports running and queued gate admissions for
diagnostics; the snapshot is not a synchronization lock.

`writeAreaDetailed` and `writeMultiDetailed` return structured wire-level
progress on success and failure. `acknowledged` retains validated per-chunk/item
results, including item rejection codes; `rejected` records scalar/global PLC
rejections, and `uncertain` identifies outstanding writes whose outcome is
unknown. With explicit replay enabled, `replayedUncertain` retains earlier
unacknowledged attempts even if a later attempt succeeds or rejects. Earlier
acknowledged writes are not rolled back. `attempts` preserves chronological
wire-item outcomes, including replayed attempts. Each location carries the
original multi-item `itemIndex` (scalar writes use `none`) and the byte offset
within that item's payload, so duplicate ranges and chunked items remain
distinguishable. Acknowledgements carry the same provenance. The existing
`writeArea`/`writeMulti` APIs retain their signatures and raise the underlying
error when the detailed call fails.
SZL/USER_DATA assembly checks byte and fragment limits before appending; its
order, bounds, fragment progress, and continuation-room properties are proved.
Single-response USER_DATA services reject replies marked as incomplete rather
than exposing an initial fragment or reporting command success. Clock,
block-count, and password peers cover complete and incomplete replies; segmented
SZL and block-list services retain their separate bounded assembly paths.
Empty metadata fragments remain legal and consume a fragment slot.

The deterministic test suite also mutates valid corpus seeds with byte
substitutions, bit flips, truncations, and trailing bytes. It checks structural
and correlation invariants for accepted mutations rather than assuming every
mutation is malformed. Discovered failures become focused corpus regressions.
Short stateful conversations additionally compare production transfer state
machines to independent phase/size/order oracles. Barrier-synchronized peers
exercise concurrent calls, queued failures, disconnect, and reconnect; other
peers inject faults at every upload and segmented SZL receive phase.

Compound bit read-modify-write calls (`dbWriteBit`, `forceBit`, and
`cancelForceBit`) hold the same client gate across both exchanges. STRING and
WSTRING reads hold it across their header and body, including typed decoding.
Their capacity must remain unchanged between the sizing and body headers;
ordinary updates to current length remain allowed. This does not provide a
consistent snapshot across controller scans or other connections.
Each compound call uses one shared receive budget; only its initial read can
reconnect, never a subsequent body read or write. Invalid string header lengths
reject before the body request. This prevents interleaving on the same client,
but does not make the operation atomic against other connections or PLC scan
cycles, nor does it provide a coherent controller-wide snapshot.

## Using the client

```lean
import LeanS7

open LeanS7 Std.Net

def readBytes : IO ByteArray := do
  let some address := IPv4Addr.ofString "192.168.1.10"
    | throw <| IO.userError "invalid PLC address"
  let client ← Client.connect {
    endpoint := .ipv4 address
    rack := 0
    slot := 2
    connectTimeoutMs := some 5000
    operationTimeoutMs := some 5000
    reconnectRetries := 2
  }
  try
    let value ← client.dbRead 1 0 4
    let markers ← client.markersRead 0 16
    let temperature ← client.dbReadReal 1 32
    let label ← client.dbReadString 1 64
    let cpu ← client.getCpuInfo
    let state ← client.getCpuState
    let clock ← client.getPlcDateTime
    client.disconnect
    return value
  catch error =>
    try client.disconnect catch _ => pure ()
    throw error
```

Large transfers are split automatically according to the negotiated PDU size.
For DB, input, output, and marker operations, `start` and `size` are byte based.
For timer and counter operations, `start` is the first counter or timer number (any
number, odd ones included, up to 0xFFFFFF; the CPU decides which exist) and `count` is the
number of two-byte elements. Long counter and timer reads are split like other reads, each
request starting at the previous number plus the elements already read
(`MultiValidation.counterTimer_chunk_addresses`). A counter or timer write must still fit one
request (226 elements at PDU 480, 106 at PDU 240); longer writes are rejected as invalid
input before any IO, because no controller has been written to
(`MultiValidation.writeFits_single_request`).

Typed DB methods cover signed and unsigned 8-, 16-, 32-, and 64-bit integers,
32-bit REAL, 64-bit LREAL, individual bits, S7 STRING, and S7 WSTRING. Bit
writes use a read-modify-write operation to preserve neighboring bits. Calls on
the same client are serialized; other connections and controller scans still
require application-level coordination when that distinction matters.

`Client.readMulti` and `Client.writeMulti` preserve caller item order, expose
per-item PLC failures, enforce the classic 20-item limit per telegram, and split
larger calls according to both request and response PDU budgets.
Oversized individual items are chunked while retaining item-level PLC failure
codes. A failed item's remaining chunks are skipped, and later items continue
in order. Before sending writes, the entire logical request is validated,
including payload sizes and final addresses, so locally invalid later items
cannot cause earlier writes. This is not atomic: successful write chunks before
a PLC rejection remain written.
Machine-checked encoder/planner correspondence now bounds actual read/write
request bytes, including odd-payload inter-item padding, by their plan budgets.
Planning also respects each transport's 16-bit length field: byte-transport
payloads beyond 8,191 bytes are chunked even when a larger PDU has space.

Requests on a client are serialized without occupying worker threads while they
wait. `Client.isConnected` reports lifecycle state, and `Client.disconnect`
sends a COTP disconnect request before shutting down the socket. TSAPs, COTP
references/class/TPDU size, deadlines, stale-response allowance, and bounded
reconnect attempts are configurable through `ClientConfig`. The initial
post-handshake PDU reference is configurable for deterministic correlation and
wraparound testing; normal clients retain the default reference 2.
Reconnect retries are limited to timeout, disconnect, and transport failures.
Protocol violations, PLC-declared rejection, lifecycle misuse, and invalid
caller input are never automatically resent.

Both live exchange paths and the portable primitive model use the same pure
`retryBudgetAfter` decision. Checked contracts show that a permitted retry has a
positive allowance, eligible error/safety gates, a nonterminal lifecycle and
exactly one fewer allowance. Every chain of successful decisions preserves
`retry_count + final_allowance = initial_allowance`, bounding retries by the
configured budget. This bounds decisions, not native IO completion time or remote
effects. Forty live repeated-failure conversations exercise allowances 0/1/2/4
for typed reads, raw requests and writes with conservative and explicit opt-in
replay policies; exhausted clients reject fresh operations without resurrection.

Management methods include `readSzl`, `readSzlList`, `getOrderCode`,
`getCpuInfo`, `getCpInfo`, `getProtection`, `getCpuState`, `getPlcDateTime`,
`setPlcDateTime`, `plcHotStart`, `plcColdStart`, `plcStop`,
`setSessionPassword`, and `clearSessionPassword`. CPU control and clock-setting
calls change PLC state; applications should apply their own authorization and
safety interlocks before exposing them.

Block methods include `listBlocks`, `listBlocksOfType`, `getBlockInfo`,
`upload`, `fullUpload`, `downloadBlock`, `deleteBlock`, `compress`, and
`copyRamToRom`. `downloadBlock` accepts the complete load-memory image returned
by `fullUpload`; the PLC drives fragment requests as required by classic S7.
`rawExchange` is available for services without a typed wrapper, but callers
must provide the reference encoded in the request and decode the returned PDU.

`readForceTable` reads the CPU force table where SZL `0x0025` is supported.
`forceBit` and `cancelForceBit` only write the input/output process image; they
do not create or remove persistent CPU force-table entries and the scan cycle
may overwrite their values.

## Design

Pure codecs are kept separate from networking. Parsers return structured errors
instead of indexing packet buffers unsafely. Protocol properties will be added
next to the executable definitions they describe.

The stateful client preserves its existing `IO` API while raising structured
`IO.Error` constructors at its boundaries: invalid caller input, protocol
violations, PLC-reported rejections, receive/connect timeouts, disconnected
transports, and illegal lifecycle transitions are distinct. `classifyClientError` maps those and native
socket failures to the stable `ClientErrorKind` enum, so applications do not
need to parse rendered error messages. The original diagnostic text and OS code
remain available on the caught `IO.Error`.

The existing [python-snap7](https://github.com/gijzelaerr/python-snap7) test
suite and packet behavior currently serve as compatibility evidence, but not as
the protocol specification. The model must also be grounded in protocol
documentation, independent implementations, packet captures, and real PLC
behavior. Testing Python against a proved Lean model can provide much stronger
assurance, but does not by itself constitute a formal proof of the Python code.
This project does not share the python-snap7 API and does not require Python at
runtime.
