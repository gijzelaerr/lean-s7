# Classic S7 completeness contract

This is the finite acceptance roadmap for the existing classic S7 client and
executable protocol specification. It separates implementation, checked
properties, regression evidence and controller compatibility. It is not a
percentage estimate or a claim that all classic S7 services have been specified.

Baseline: 2026-09-24. Code and evidence on the current branch may be unpublished;
a local passing check is not a passing check of a published release.
Experimental 0.1.0 was published after its exact branch revision passed Linux
and macOS. The repeated tag run exposed a remaining compound-deadline fixture
race. The owner approved a fix-forward 0.1.1 release; see
[the patch validation record](../reports/release-readiness-0.1.1-2026-09-24.md).
Version 0.2.0 was published on 2026-10-07 after its exact-revision CI and resource soak
passed on Linux and macOS; see [the 0.2.0 notes](releases/0.2.0.md).
Version 0.3.0 was published on 2026-11-11 after its exact-revision CI and resource soak
passed on Linux and macOS; see [the 0.3.0 notes](releases/0.3.0.md) and
[its readiness record](../reports/release-readiness-0.3.0-2026-11-11.md).
Version 0.4.0 was published on 2026-11-30 after its exact-revision CI (Linux, macOS and
Windows) and resource soak (Linux and macOS) passed; see [the 0.4.0 notes](releases/0.4.0.md) and
[its readiness record](../reports/release-readiness-0.4.0-2026-11-30.md).
Version 0.5.0 was published on 2026-12-09 after its exact-revision CI (Linux, macOS and
Windows) and resource soak (Linux and macOS) passed; see [the 0.5.0 notes](releases/0.5.0.md) and
[its readiness record](../reports/release-readiness-0.5.0-2026-12-09.md).
Full Linux/macOS CI and [official native endpoint cross-tests](../reports/native-interop-2026-09-24.md)
remain required evidence, not hardware qualification.

## Scope and meaning of completion

The target is the public operations in [Client.lean](../LeanS7/Client.lean), the
pure codecs and state machines they use, and reproducible conformance artifacts.
The supported profiles and limitations must be explicit. The user accepts the
result against this contract before any work item is called complete.

Completion does **not** require python-snap7 API parity, a native Lean server,
S7comm Plus, optimized/symbolic DB access, asynchronous API parity, or every
possible USER_DATA service. Those are separate scope decisions. Python is a test
dependency, not a runtime requirement of the client.

The [coverage plan](plans/coverage.md) is the owner's 2026-12-16 scope decision for
the next milestone: full Lean coverage of everything python-snap7 ships, server included.

Two separate milestones prevent emulator success from implying PLC success:

- **Local-profile candidate:** the non-hardware gates below pass for the declared
  client profile; unresolved controller/runtime boundaries are documented.
- **Controller-qualified profile:** independent captures or lab tests additionally
  establish the relevant behavior on named CPU families and firmware versions.
  This is never a safety certification or universal controller-compatibility claim.

## Feature and assurance matrix

“Covered” means the named tests exist, not that their finite cases exhaust the
state space. “Checked” refers only to the named theorem scope. Source comparisons,
synthetic dissection and independent test oracles are identified separately from
executing another protocol endpoint. The final column identifies the remaining
acceptance boundary; it does not silently require a theorem for every IO function.

| Feature / implementation | Deterministic and live evidence | Checked proof scope | Independent evidence | Remaining acceptance boundary |
| --- | --- | --- | --- | --- |
| Binary IO and TPKT/COTP/S7 framing: [Binary](../LeanS7/Binary.lean), [TPKT](../LeanS7/TPKT.lean), [COTP](../LeanS7/COTP.lean), [Protocol](../LeanS7/Protocol.lean) | [Lean tests](../Tests.lean), golden packets, truncation/mutation controls, [segmentation/resource peers](../integration/transport_resources.py) | Selected encode/decode round trips, sizes, bounded reassembly, segment order and composed stack properties in [core assurance](../LeanS7/Assurance.lean) | TPKT/COTP/S7 portable corpora and separate Python consumers | Retain exact corpus reproduction and rejection checks. No full socket or arbitrary remote-peer theorem is claimed. |
| TCP connection, TSAPs and negotiation: [Transport](../LeanS7/Transport.lean), `Client.connect` | IPv4/IPv6/DNS paths, malformed handshakes, PDU/TPDU negotiation and [connection-budget peers](../integration/connection_budget.py) | Confirmation correlation, payload budgets and minimum negotiated S7 PDU | Scripted peers independent of the emulator | Sends, receives and TCP connects past their deadline close the socket, which cancels the native operation (gate H2); DNS lookups are only abandoned. |
| Scalar DB/I/Q/M/C/T memory operations and chunking: [S7](../LeanS7/S7.lean), [Chunking](../LeanS7/Chunking.lean), Client area accessors | Emulator reads/writes (counters and timers by number, with distinct per-element fixture data and odd starts), whole-range validation, chunk/PDU boundary tests | Address extent, encoded sizes, complete non-overlapping chunk plans whose counter/timer address fields cover exactly the requested numbers (`MultiValidation.counterTimer_chunk_addresses`, `MultiValidation.chunkRanges_elements`), PDU bounds. The chunk loops of `Client.readArea` and `Client.writeArea`, and the per-item chunk loops of `Client.readMulti` and `Client.writeMulti`, are monad-generic definitions in [IOPlan](../LeanS7/IOPlan.lean) that the client runs in IO with its real exchange. Run on a recording exchange whose answer is an arbitrary function of the request (not of earlier exchanges), each issues exactly the planned requests up to and including the first that throws or (multi-item) returns an item failure, so a prefix of the plan (`IOPlan.readAreaLoop_log`, `IOPlan.writeAreaLoop_log`, `IOPlan.readChunksLoop_log`, `IOPlan.writeChunksLoop_log`); when every request succeeds, that is the whole plan: the `MultiValidation.chunkRanges` ranges and, for writes, slices at their byte offsets that concatenate to the payload (`IOPlan.readAreaLoop_complete`, `IOPlan.writeAreaLoop_complete`, `IOPlan.readChunksLoop_complete`, `IOPlan.writeChunksLoop_complete`) | [Native source plus synthetic TShark addressing check](../reports/addressing-evidence-2026-09-09.md); [one CPU 315-2 DP read with python-snap7 and s7-lean](../reports/real-s7-300-counters-timers-2026-12-01.md), pinned in [RealS7300CounterTimerTests](../LeanS7/RealS7300CounterTimerTests.lean) | DB/I/Q/M local profile is exercised. Counter/timer addressing (the address is the number, odd numbers included; long reads advance by elements) rests on one CPU 315-2 DP at FW V2.0.8 and PDU 240, read by python-snap7 3.6.0 and by `s7-lean-cli read c|t`. The native client's byte step, recorded in the [native-client sweep](../reports/native-client-sweep-2026-10-10.md), is wrong on that CPU. Counter and timer writes are still limited to one request (`MultiValidation.writeFits_single_request`): no controller has been written to. Not proved: the per-chunk exchange the loops call (encoding, PDU checks, retransmission inside `exchangeWithRetries`, decoding, sockets); that IO behaves like the recording model beyond both running the same loop definition; and which items the batching loops `Client.readMultiLoop` and `Client.writeMultiLoop` (`partial`) hand to the chunk loops. The emulator test checks the wire ranges. |
| Multi-variable reads/writes and detailed write outcomes: [MultiValidation](../LeanS7/MultiValidation.lean), Client batch planners, [WriteProgress](../LeanS7/WriteProgress.lean) | [Batching](../integration/multi_batching.py), [item semantics](../integration/multi_semantics.py), duplicate/overlap cases, [write provenance](../integration/write_provenance.py) and queued calls | Planner order/count/request/response bounds, actual encoder correspondence, actual response count/order/status contracts and chronological progress primitives | Portable S7/sequence/operation/conversation cases and stdlib consumers | Keep item-level rejection distinct from malformed packets and retain lost-ACK uncertainty. No atomic batch or exactly-once guarantee. |
| Typed DB values: [Value](../LeanS7/Value.lean), 8–64-bit integers, REAL/LREAL, bits, STRING/WSTRING | Exhaustive/boundary Lean controls, [live boundaries](../integration/boundary_operations.py), [overlapping memory oracle](../integration/overlap_operations.py) | Surrounded integer/string round trips, supported Unicode/Latin-1 bounds, arbitrary-input storage/locality contracts, bit preservation; floats interpreted through bits | [207 value cases](../conformance/v1/values.json) and independent stdlib oracle | Preserve capacity consistency between compound reads and document non-atomic reads/read-modify-write. No NaN equality, arbitrary NaN-payload or PLC snapshot claim. |
| Serialization, lifecycle and conservative replay: Client gate, [Lifecycle](../LeanS7/Lifecycle.lean), [RetryPolicy](../LeanS7/RetryPolicy.lean) | [Concurrency](../integration/concurrency.py), [queued lifecycle](../integration/queued_lifecycle.py), fixed and seeded reconnect failures, whole-transfer deadline checks | Legal pure lifecycle transitions; the actual shared retry-budget helper decreases allowance and prevents prohibited replay; selected [pure session contracts](../LeanS7/SessionAssurance.lean); the pure [correlation core](../LeanS7/Correlation.lean), which `Client.exchangeBytesCurrent` and `Client.freshReference` call, proves a reply is delivered only to the awaited reference, stale replies (including pre-wrap references) never complete a later request within one 65 536-reference window, and the stale allowance is spent exactly | Separate portable session oracle; scripted live peers | Gate L2 must identify which live observations match the pure model and which are deliberately outside it. The pure `Correlation.Gate` ticket model, which `Client.serialized` updates in the same atomic step as its promise-chain tail and checks (`mayStart`) before running each operation, proves tickets are issued sequentially (`Gate.submit_sequence`), at most one may run (`Gate.mayStart_unique`), a ticket starts only after every earlier ticket finished (`Gate.mayStart_after_earlier`, `Gate.finish_next`), and a new submission cannot jump the queue (`Gate.submit_not_next`). Not proved: that the IO promise chain itself realizes this order (a runtime check throws if a ticket ever starts out of order; tests and live peers cover the chain), and the correspondence between the `scan` model and the socket loop beyond the shared `step` function. No full IO/scheduler equivalence claim; socket-close cancellation is gate H2. |
| USER_DATA envelope and fragmented SZL/block-list assembly: [Management](../LeanS7/Management.lean), [UserDataAssembly](../LeanS7/UserDataAssembly.lean) | [31 service/correlation conversations](../integration/userdata_assurance.py), completion guards, fragment/byte bounds, zero/repeated/wrapped opaque tokens | Actual decoder correlation, supported transport/ACK shapes, sequential bounded payload reads and exact extent; bounded ordered assembly and identity helper contracts | [Native/Wireshark source cross-check](../reports/userdata-evidence-2026-09-24.md), management/sequence corpora and stdlib consumers | Retain the documented service-scoped profile. Generic opaque-payload continuation fixtures are not a model of every service's request method. |
| Typed SZL information: order code, CPU/CP information, protection/state, SZL list | Minimal/truncated/metadata-tampered public structures, emulator and fragmented-peer tests | Actual successful typed parsers enforce public SZL record extent; this is not a proof of every field's semantic interpretation | [Native field-offset comparisons](../reports/advanced-decoder-evidence-2026-09-24.md) | Record supported SZL identifiers/layouts; firmware-specific availability and field meaning remain H1. |
| Diagnostic buffer: [Diagnostic](../LeanS7/Diagnostic.lean), `Client.readDiagnosticBuffer` (SZL 0x00A0, index 0) | Unit tests; [differential fuzzer](../integration/diagnostic_fuzz.py) against python-snap7 with gijzelaerr/python-snap7#1041: on 2026-12-16, 8,020 payloads over seeds 1–4, no accepted payload read differently; python-snap7 also accepts bytes after the announced records, which the strict SZL decoder refuses. Writing this model found that python-snap7 parsed the partial-list header as a record and read the time stamp from the wrong bytes (#1041) | Every well-formed entry list reads back from its records (`Diagnostic.decodeEntries_encodeEntries`), every accepted record list is exactly the encoding of its entries (`Diagnostic.decodeEntries_canonical`), and an accepted buffer holds exactly its announced number of 20-byte records (`Diagnostic.parseDiagnosticBuffer_spec`) | The record layout from Siemens's SZL-ID W#16#xyA0 documentation (event ID, ten bytes of information, DATE_AND_TIME) | No real CPU's diagnostic buffer has been read yet (the lab's CPU 315-2 DP answers SZL 0x00A0); the time stamp is kept as its eight bytes, and the meaning of event IDs and information is not modelled. |
| python-snap7's read optimizer: [Optimizer](../LeanS7/Optimizer.lean), a model of `snap7/optimizer.py` (sort, merge, split, packetize, extract) that read_multi_vars, read_tags and ha-s7 use; not used by the client | [Differential test](../integration/optimizer_fuzz.py) against python-snap7: on 2026-12-16, 12,000 random item lists over seeds 1–4 (overlapping, nested, touching and distant items in six areas, with random gaps, block limits, PDU sizes and item limits) gave identical plans, and extract_results returned each item's own bytes | Every item is read exactly once: the packets, in order, hold the sorted items (`Optimizer.plan_items`), a permutation of the request (`Optimizer.plan_items_perm`); no packet is empty, none holds more than the item limit, and every packet of two or more blocks fits the PDU in both directions (`Optimizer.plan_fits`); an item inside its block gets exactly its length back (`Optimizer.extract_length`) | python-snap7's own cost formulas (14 + 12 per address in the request, 14 + 4 + the even-rounded length per block in the reply) | A single block larger than the PDU is sent alone, as python-snap7 does, since an item is never torn; that each item lies inside its block is checked by the differential test, not proved. |
| PLC clocks, CPU start/stop and password sessions | [Clock campaign](../integration/clock_assurance.py), management request vectors, emulator services, positive/negative null-ACK peers | Clock encode/decode for validated 1990–2089 values, ten-byte size and selected malformed BCD rejection; USER_DATA envelope contracts | Values/management corpus oracles; native ACK source comparison | Document date range and weekday policy. Timezone, authorization and CPU state changes require H1; no destructive-service operational claim. |
| Block directory and metadata: [Advanced](../LeanS7/Advanced.lean), list/count/info Client operations | Seven-type permutations, duplicate/unknown type records, opaque fields, every block-info prefix and trailing bytes | Block-code round trips/injectivity, decoder extents/alignment and selected date positions/sizes | [Advanced decoder source audit](../reports/advanced-decoder-evidence-2026-09-24.md), S7/management corpus consumers | Gate L1: preserve outer `blockType`, expose distinct `subBlockType`, correlate the returned number and document typed-client versus low-level number limits. Do not assume all controllers return a matching outer type or invent reserved-field constants. |
| Block upload/download and delete: [Upload](../LeanS7/Upload.lean), [Download](../LeanS7/Download.lean), Client transfer operations | Emulator uploads; PLC-driven scripted download at PDU240/480; early/extra fragment, interrupted transfer, cleanup and deadline controls | Bounded ordered upload accumulation, declared-size completion, download phase/prefix/progress and actual fragment encoding budget | Literal request/response vectors and peers independent of emulator; [real S7-300 PLC-driven download conversation replayed byte for byte](../reports/real-s7-300-captures-2026-10-07.md) and a real single-fragment block upload of one device; [a 12-fragment upload from a physical S7-300](../reports/real-s7-300-block-upload-2026-12-02.md) at PDU 240 by s7-lean and python-snap7, with identical bytes, and its control PDUs pinned in [RealS7300UploadTests](../LeanS7/RealS7300UploadTests.lean) (no PDU 480, no separate MC7 upload) | Preserve MC7/full-upload distinction and conservative mutation replay. Remote installation/deletion and firmware behavior require H1. |
| Compression, RAM-to-ROM copy, force-table reads and process-image overrides | Emulator/control vectors, exhaustive force bit/value tests and public SZL metadata checks | Actual force-table identifier/alignment/extent contracts and bit-update properties; not persistent CPU-force semantics | Native format comparisons and independent wire peers/oracles where represented | `forceBit`/`cancelForceBit` are process-image writes, not persistent force-table operations. Maintenance/scan-cycle behavior requires H1. |
| Validated raw exchange | Reference mismatch, packet validity, conservative retry and terminal-failure tests | Reuses framing/correlation/replay helpers; no semantic theorem for arbitrary raw service payloads | Scripted peer checks | Caller owns service payload interpretation; the escape hatch does not enlarge the supported service profile. |
| Standard-access (non-optimized) DB layout: [DbLayout](../LeanS7/DbLayout.lean), a pure model of where STEP 7 places DB members (BOOL bit packing, byte/word alignment, STRING/WSTRING, arrays, structs/UDTs); not used by the client | [Ground-truth check](../LeanS7/DbLayoutConformance.lean): every leaf (path, byte, bit, size) and the size of all 31 standard DBs of the public s7-ground-truth project, 589 leaves, exported by [db_layout_ground_truth.py](../integration/db_layout_ground_truth.py) into a committed JSON | For every declaration: leaves are ordered and pairwise disjoint in bit addresses (`DbLayout.layoutDb_disjoint`), lie inside the DB (`DbLayout.layoutDb_inside`), and exactly the BOOLs carry a bit, in 0..7 (`DbLayout.layoutDb_bits`). For well-formed declarations, every leaf other than BOOL and the one-byte types starts on an even byte (`DbLayout.layoutDb_aligned`). Moving a member moves its leaves and nothing else (`DbLayout.layoutTy_shifted`); a struct is its members' own layout shifted to an even start (`DbLayout.layoutTy_struct`); array element k starts at start + k × element size, or + k × the even-rounded struct size (`DbLayout.layoutTy_elemArray`, `DbLayout.layoutTy_structArray`); BOOL arrays start every row at bit 0 and continue a row bit by bit (`DbLayout.layoutTy_boolArray`), as do BOOL members, and a non-BOOL member closes the byte (`DbLayout.layoutFields_bool_bool`, `DbLayout.layoutFields_bool_then_elem`, `DbLayout.layoutFields_elem_then_bool`) | [Every standard DB was read from a PLC of a target it requires](../reports/ground-truth-layout-2026-12-05.md): on S7-1500s (FW V1.8, V2.9, V3.0) and a CPU 1211C FW V4.5, s7commplus browsed the offsets and python-snap7 read the values there (for array elements, s7commplus derived the offsets from the array's reported base); on a CPU 1215C FW V4.0 (the 5 V4.0 variants) and a CPU 315-2 DP (the 11 S7-300 DBs), python-snap7 read every value at its expected offset, which pins a leaf's offset only where its value differs from its surroundings (16 and 42 of those leaves are all zeros). Every offset matched; the one value that differs, `StrEscapes`, is a start value, not a layout difference | Standard access only: optimized DBs have no fixed layout and are not modelled. Instance DBs, arrays of arrays and arrays of odd-sized word-aligned elements (whose layout the reference model refuses) are outside the model's checked scope. The proofs are about the model; agreement with PLCs rests on the ground-truth data above. |
| Tag addresses: [TagAddress](../LeanS7/TagAddress.lean), the PLC4X and nodeS7 address strings python-snap7's tag parser accepts (and ha-s7 passes in), parsed to area, DB, offset, bit, datatype and count, and rendered back as PLC4X; not used by the client | Unit tests on the same strings as python-snap7's; [differential fuzzer](../integration/tag_address_fuzz.py) against python-snap7 with gijzelaerr/python-snap7#1036: on 2026-12-14, about 100,000 mutated addresses over seeds 1–8 in strict and lenient mode, no disagreement on ASCII input | Every well-formed tag reads back from its PLC4X text (`TagAddress.parsePlc4x_renderPlc4x`), so two well-formed tags never share one (`TagAddress.renderPlc4x_injective`); a number in an address is exactly a non-empty run of ASCII digits (`TagAddress.parseNumber_ok_iff`); a strictly parsed tag has a known size (`TagAddress.parseTag_strict_size`) | python-snap7 itself, through the fuzzer; writing this model found the signed, separated and spaced numbers, zero array counts and dropped bit indexes that #1036 fixed | ASCII input only: python-snap7 also upper-cases and strips non-ASCII text. No round-trip theorem for nodeS7 rendering, which python-snap7 cannot do for arrays. The proofs are about the Lean parser; python-snap7's agreement rests on the fuzzer. |
| LOGO! VM addresses: [Logo](../LeanS7/Logo.lean), the `V10.3`, `V10`, `VW20` and `VD30` addresses python-snap7's LOGO! client accepts, parsed to kind and start, with the DB 1 range it reads and the value it returns; not used by the client | Unit tests on the same strings as python-snap7's; [differential fuzzer](../integration/logo_address_fuzz.py) against python-snap7 with gijzelaerr/python-snap7#1038, which compares the parse, the range `Logo.read()` asks for and the value it returns: on 2026-12-14, 15,652 mutated addresses over seeds 1–4 (Unicode digits, spaces and underscores included), no disagreement | Every address with a bit start below 80000 reads back from its text (`Logo.parseVm_renderVm`), so two never share one (`Logo.renderVm_injective`); an accepted address reads 1, 2 or 4 bytes, and a bit address a byte below 10000 (`Logo.parseVm_access_size`) | python-snap7 itself, through the fuzzer; writing this model found the trailing text, underscores, spaces and non-ASCII digits that #1038 refuses | Reads only: the writes' value packing is not modelled. Numbers of more than 4300 digits, which Python's `int()` refuses, are accepted here. The proofs are about the Lean parser; python-snap7's agreement rests on the fuzzer. |
| Partner BSEND: [Partner](../LeanS7/Partner.lean), the BSEND data frames (first and following data units, R-ID, block length) and acknowledgements python-snap7's `Partner` sends and receives; USEND is not modelled; not used by the client | Golden frames from python-snap7's own builders; [differential fuzzer](../integration/partner_fuzz.py) against `_parse_partner_data_pdu` and `_parse_partner_ack`: on 2026-12-14, 28,872 frames over seeds 1–4, no frame read differently. python-snap7 accepts frames the strict decoder refuses: a data block length that disagrees with the S7 header, trailing bytes, a return code other than 0xFF, a transport size other than 0x09, a last-unit flag above 1 (read as "more follows") and a non-zero reserved byte in the variable specification; it refuses an empty following data unit, which its sender never produces | Every well-formed data unit reads back from its frame (`Partner.decodeBsend_encodeBsend`) and every accepted frame is the encoding of what it returns (`Partner.decodeBsend_canonical`); the same for acknowledgements (`Partner.decodeAck_encodeAck`, `Partner.decodeAck_canonical`) | python-snap7 itself, through the fuzzer and its builders | No capture from a real controller yet, so whether a PLC ever sends what python-snap7 tolerates is unknown; the fragment sequence (sequence numbers from acknowledgements, reassembly to the announced length) is not modelled. |

## Decoder extent and rejection inventory

Every decoder reachable from a public `Client` operation, with the checked theorem
that states what a *successful* decode implies. "Contract" theorems prove
correlation (PDU reference), exact parameter/data extents and no trailing bytes;
none claims anything about field semantics. This inventory is checked by
`lake exe s7-lean-axioms`, which fails if a named theorem disappears or depends on
anything beyond `propext`, `Classical.choice` and `Quot.sound`.

| Decoder | Checked theorem | Module |
| --- | --- | --- |
| TPKT, COTP data/disconnect | `TPKT.decode_encode`, `COTP.decodeData_encodeData`, `COTP.decodeDisconnectRequest_encodeDisconnectRequest` | [Assurance](../LeanS7/Assurance.lean) |
| S7 job/response, PDU reference, area reads, multi-item read/write, USER_DATA | Round trips, `decodeAreaRead`/`decodeAreaReadMany`/`decodeAreaWriteMany` extent and count contracts, USER_DATA correlation | [Assurance](../LeanS7/Assurance.lean), [MultiResponseAssurance](../LeanS7/MultiResponseAssurance.lean), [UserDataDecoderAssurance](../LeanS7/UserDataDecoderAssurance.lean), [Value](../LeanS7/Value.lean), [AdvancedDecoderAssurance](../LeanS7/AdvancedDecoderAssurance.lean) |
| Setup communication | `decodeSetupCommunication_contract` (reference, 8 parameter bytes, PDU length ≥ 240) | [ResponseDecoderAssurance](../LeanS7/ResponseDecoderAssurance.lean) |
| DB write acknowledgement | `decodeDbWrite_contract` | ResponseDecoderAssurance |
| Block upload start/fragment/end | `decodeStartUpload_contract`, `decodeUploadFragment_contract` (data section = 4-byte header + fragment), `decodeEndUpload_contract` | ResponseDecoderAssurance |
| Download request acknowledgement | `decodeRequestDownloadAck_contract` | ResponseDecoderAssurance |
| CPU control | `decodePlcControl_contract` | ResponseDecoderAssurance |
| SZL envelope and first fragment | `decodeSzl_contract` (identity preserved, data = record length × count), `decodeSzlFirst_extent` | ResponseDecoderAssurance |
| Typed SZL parsers, block counts/entries/info, force table | Extent/alignment contracts | [AdvancedDecoderAssurance](../LeanS7/AdvancedDecoderAssurance.lean) |
| Clock | Round trip, ten-byte size, malformed-BCD rejection | [ClockCodecAssurance](../LeanS7/ClockCodecAssurance.lean) |
| Typed values, STRING/WSTRING, REAL/LREAL | Surrounded round trips; floats at the bit level (`getReal_putReal_surrounded_bits`, `getLReal_putLReal_surrounded_bits`); NaN equality stays out of scope | [ValueCodecAssurance](../LeanS7/ValueCodecAssurance.lean), [ValueDecoderAssurance](../LeanS7/ValueDecoderAssurance.lean) |
| `decodeDbRead` | `decodeDbRead_reduces`: a successful DB read is a successful `decodeAreaRead` of the data-block area, so its reference, extent and payload-size contracts apply | [ResponseDecoderAssurance](../LeanS7/ResponseDecoderAssurance.lean) |
| Canonical form (see [the plan](plans/canonical-decoding.md)) | `COTP.decodeData_canonical`, `COTP.decodeConnectionConfirm_canonical` and `COTP.decodeParameters_canonical`: every accepted data TPDU, connection confirmation and TLV variable part is exactly the encoding of the decoded value (`encodeData`, `encodeConnectionConfirm`, `encodeParameters`); duplicate TLV resolution happens afterwards, in `findLastParameter`. `TPKT.decode_canonical`: re-encoding an accepted frame reproduces the input with only the reserved byte (offset 1) cleared. `S7.decodeJob_canonical` and `S7.decodeResponse_canonical`: re-encoding an accepted job or ACK/ACK_DATA response reproduces the input with only the reserved word (offsets 2–3) cleared. Responses re-encode through `encodeResponse`, of which `encodeAckData` is the error-free ACK_DATA case (`encodeAckData_eq_encodeResponse`). For complete packets, `Protocol.decodeJob_canonical` and `Protocol.decodeResponse_canonical`: re-encoding an accepted TPKT/COTP/S7 packet reproduces it with only byte 1 (TPKT reserved) and bytes 9–10 (S7 reserved) cleared; `Protocol.encodeAckData_eq_encodeResponse` pins the composed response encoder. Request-context decoders pin the exact parameter and data bytes: `S7.decodeDbWrite_canonical`, `S7.decodeDbRead_canonical` and `S7.decodeAreaWriteMany_canonical` (fully determined by the result), `S7.decodeAreaRead_canonical` (the transport size is the only choice, for counters and timers), and `S7.decodeSetupCommunication_canonical` (parameter byte 1 and the data section are not read). `S7.decodeAreaReadMany_canonical`: the data section is exactly the items' `ReadItemBytes` in request order; a failed item fixes only its return code, and padding after odd payloads may hold any value. Once the PLC reports no error, these decoders accept only ACK_DATA (`S7.validateResponse_ackData`; a plain-ACK refusal is still reported as the PLC error). `COTP.decodeDisconnectRequest_canonical`: every accepted disconnect request is exactly `encodeDisconnectRequest` of the decoded value. `S7.decodeUserDataResponse_canonical`: re-encoding an accepted USER_DATA response through `encodeUserDataResponse` reproduces it with only the reserved word (offsets 2–3) cleared. `S7.decodePlcDateTime_canonical`: re-encoding an accepted clock payload reproduces it with bytes 0–1 replaced by `00 19`. `S7.decodePduReference_canonical` characterises the correlation prefix reader: it reads only the protocol ID and the reference at offsets 4–5. `Value.decodeString_canonical` and `Value.decodeWString_canonical`: re-encoding a decoded STRING or WSTRING with the capacity from its header reproduces the header and the active characters or UTF-16 units exactly; the unused capacity is the only ignored input, and the encoder writes zeros there. `S7.decodeForceTable_canonical`: an accepted force table holds exactly one eight-byte entry per decoded entry, and each entry satisfies `ForceEntryBytes` (bytes 0–4 exact, byte 5 up to zero/non-zero, bytes 6–7 unread). | [COTP](../LeanS7/COTP.lean), [TPKT](../LeanS7/TPKT.lean), [S7](../LeanS7/S7.lean), [Protocol](../LeanS7/Protocol.lean), [CanonicalResponseAssurance](../LeanS7/CanonicalResponseAssurance.lean), [Management](../LeanS7/Management.lean), [UserDataDecoderAssurance](../LeanS7/UserDataDecoderAssurance.lean) |
| COTP connection confirm and variable-part TLV parameters | `COTP.decodeConnectionConfirm_extent` (seven fixed bytes plus the retained parameters, matching length indicator), `COTP.decodeParameters_extent` (TLV headers and values account for every input byte) | [COTP](../LeanS7/COTP.lean) |
| Request encoders (what the client sends) | Every job request decodes back through `decodeJob` to its reference and exact parameters, with its exact size (`S7.encodePlcStop_spec`, `S7.encodeStartUpload_spec`, `S7.encodeRequestDownload_spec` and the other `…_spec` theorems); every USER_DATA request decodes back through the new request decoder `decodeUserDataRequest` (`S7.decodeUserDataRequest_encodeUserDataHeader`, `S7.encodeReadSzl_spec`, `S7.encodeGetBlockInfo_spec`, `S7.encodeSetClock_spec` and others). The DB shorthands are the area encoders (`S7.encodeDbRead_eq`, `S7.encodeDbWrite_eq`). The sections are python-snap7's layouts, pinned byte for byte by the corpus, not by the theorems. `encodePassword` has known-answer tests only | [RequestEncoderAssurance](../LeanS7/RequestEncoderAssurance.lean) |

## Canonical encoding

Canonical encoding means that re-encoding the value a decoder returns gives back
exactly the bytes it accepted, so no two different inputs decode to the same value.
The theorems are in [CanonicalEncodingAssurance](../LeanS7/CanonicalEncodingAssurance.lean),
on top of the canonical-form theorems listed above. No decoder was changed to get
them: where a decoder accepts non-canonical input, the module proves canonicity on a
stated subset and gives a kernel-checked witness of two distinct accepted inputs
that decode equal.

**Proved canonical (exact re-encoding, so injective):**

- COTP data TPDU, connection confirm, disconnect request and TLV variable part:
  `COTP.decodeData_injective`, `COTP.decodeConnectionConfirm_injective`,
  `COTP.decodeDisconnectRequest_injective`, `COTP.decodeParameters_injective`.
- Integer value fields (BYTE/WORD/DWORD/LWORD, SINT/INT/DINT/LINT): the field bytes
  are exactly the `put…` encoding of the value, `Value.getUInt8_canonical` through
  `Value.getInt64_canonical`. REAL/LREAL only at the bit level
  (`Value.getReal_canonical_bits`, `Value.getLReal_canonical_bits`): core Lean leaves
  `toBits (ofBits b) = b` opaque, so whether `putReal` reproduces a NaN payload is
  not claimed.
- Response decoders whose section bytes are fully determined by the result:
  `S7.decodeDbWrite_canonical`, `S7.decodeDbRead_canonical`,
  `S7.decodeAreaWriteMany_canonical`, `S7.decodeEndUpload_canonical`,
  `S7.decodeRequestDownloadAck_canonical`, `S7.decodeUploadFragment_canonical`,
  `S7.decodeSzlFirst_canonical` and `S7.decodeSzl_canonical`.
- PDU type of job responses: `validateResponse` requires ACK_DATA (type 3) once the
  error class and code are clear, so every decoder built on it fixes the PDU type
  (`S7.validateResponse_ackData`, `S7.decodeDbWrite_ackData` through
  `S7.decodeRequestDownloadAck_ackData`, `S7.decodeAreaReadMany_ackData`,
  `S7.decodeAreaWriteMany_ackData`). PLC control is deliberately lenient: it uses
  `validateAcknowledgement`, which skips only the PDU type check, so a command that has
  already run is never reported as failed for an untested reply type
  (`S7.decodePlcControl_accepts_ack`). A plain ACK (type 2) is checked after the error
  status, so a refusal keeps surfacing as the PLC error (`S7.decodeDbWrite_ack_refusal`),
  and an error-free ACK is rejected at offset 1 (`S7.validateResponse_rejects_pduType`,
  `S7.decodeDbWrite_rejects_ack`). With the fully determined forms above, the
  decoders are injective on PDUs with a zero reserved word:
  `S7.decodeResponse_ackData_injective`, `S7.decodeDbWrite_injective`,
  `S7.decodeDbRead_injective`, `S7.decodeAreaWriteMany_injective`,
  `S7.decodeEndUpload_injective`, `S7.decodeRequestDownloadAck_injective` and
  `S7.decodeUploadFragment_injective`. This follows the wire evidence in
  [this report](../reports/response-pdu-type-2026-12-04.md): every public real-controller
  capture, python-snap7's emulator (3.0.0, 3.5.0) and native Snap7's server send
  ACK_DATA for every error-free reply to these jobs, and a plain ACK only for a refusal
  without parameters.

**Canonical on a stated subset** (`…_canonical_iff`: re-encoding reproduces the input
exactly when the ignored bytes hold what the encoder writes):

- `TPKT.decode_canonical_iff`: bytes 0–1 are `03 00`; `TPKT.decode_injective`.
- `S7.decodeJob_canonical_iff`, `S7.decodeResponse_canonical_iff`: bytes 0–3 are
  the protocol ID, the PDU type and a zero reserved word; `S7.decodeJob_injective`,
  `S7.decodeResponse_injective`.
- `Protocol.decodeJob_canonical_iff`, `Protocol.decodeResponse_canonical_iff`: bytes
  0–1 are `03 00` and bytes 7–10 are `32`, the PDU type and `00 00`.
- `S7.decodeUserDataResponse_canonical_iff` (reserved word zero),
  `S7.decodePlcDateTime_canonical_iff` (bytes 0–1 are `00 19`),
  `S7.decodeSetupCommunication_canonical_iff` (parameter byte 1 is zero; the data
  section is never read), `Value.decodeString_canonical_iff` and
  `Value.decodeWString_canonical_iff` (unused capacity is zero).

**Accept non-canonical input** (each with a `…_not_injective` witness):

| Decoder | Ignored or ambiguous input | Witness |
| --- | --- | --- |
| `TPKT.decode` | reserved byte 1 | `TPKT.decode_not_injective` |
| `S7.decodeJob`, `S7.decodeResponse`, `Protocol.decodeJob`/`decodeResponse` | S7 reserved word (and the TPKT reserved byte) | `S7.decodeJob_not_injective`, `S7.decodeResponse_not_injective`, `Protocol.decodeJob_not_injective` |
| `S7.decodeSetupCommunication` | parameter byte 1, the whole data section | `S7.decodeSetupCommunication_not_injective` |
| `S7.decodeAreaRead` (counters, timers) | transport size 0x09 with a byte length or 0x04 with a bit length | `S7.decodeAreaRead_counter_not_injective` |
| `S7.decodeAreaReadMany` | fill byte after an odd item; transport size, length and payload of a failed item | `S7.decodeAreaReadMany_padding_not_injective`, `S7.decodeAreaReadMany_failure_not_injective` |
| `S7.decodeStartUpload` | parameter bytes 1–6 (and 8–10 in the 16-byte form) | `S7.decodeStartUpload_not_injective` |
| `S7.decodePlcControl` | an optional second parameter byte | `S7.decodePlcControl_not_injective` |
| `S7.decodeUserDataResponse` | reserved word | `S7.decodeUserDataResponse_not_injective` |
| `S7.decodePlcDateTime` | bytes 0–1 | `S7.decodePlcDateTime_not_injective` |
| `S7.decodePduReference` | PDU type, reserved word, everything after offset 6 | `S7.decodePduReference_not_injective` |
| `S7.decodeBlockCounts` | order of the seven entries | `S7.decodeBlockCounts_not_injective` |
| `S7.decodeBlockInfo` | unread bytes; NUL or space padding of name fields | `S7.decodeBlockInfo_not_injective` |
| `S7.parseCpuState` | every status other than 0x04 and 0x08 maps to `unknown` | `S7.parseCpuState_not_injective` |
| `S7.decodeForceTable` | value byte beyond zero/non-zero; last word of each entry | `S7.decodeForceTable_not_injective` |
| `Value.decodeString`, `Value.decodeWString` | unused capacity | `Value.decodeString_not_injective`, `Value.decodeWString_not_injective` |
| `Value.getBit` | the other seven bits | `Value.getBit_not_injective` |
| `Value.counterValue`, `Value.timerMilliseconds` | bits 12–15; equal durations in different time bases | `Value.counterValue_not_injective`, `Value.timerMilliseconds_not_injective` |
| COTP TPDU-size negotiation | `decodeConnectionConfirm` is strict, but `findLastParameter` makes parameter order and duplicates irrelevant to the negotiated size | `COTP.negotiatedTpduSizeExponent_not_injective` |

Not covered: `decodeBlockEntries` (likely canonical, not proved), the typed SZL
parsers other than CPU state (`parseOrderCode`, `parseCpuInfo`, `parseCpInfo`,
`parseProtection`, which read fixed offsets and leave other bytes unread), and the
request encoders, for which the client has no decoder.

## Finite local-profile exit gates

The remaining work is a bounded closure checklist. A newly discovered defect may
reopen a gate, but extra seeds or unrelated services do not automatically expand
the milestone. Every gate needs a concrete recorded check and owner acceptance.

| Gate | Required result | Current baseline |
| --- | --- | --- |
| L1 — metadata semantics | Preserve outer `BlockInfo.blockType`; expose offset-11 subtype separately; reject a mismatched returned block number. Typed `Client.getBlockInfo` supports numbers 0–65535 and preflights larger values; low-level five-digit request encoding retains 0–99999. Tests must cover valid, mismatched and boundary values; update portable expectations if their schema changes. Outer/subtype matching is not a universal supported invariant. | Locally validated: [policy, native request-layout fix and evidence](../reports/block-management-2026-09-24.md), three checked contracts, 28 assembled request goldens, exhaustive subtype controls and five live identity/preflight peers. Final combined checks pass. Accepted by the owner on 2026-10-07. |
| L2 — model/live coverage | Maintain a mapping from generated pure events to observable live Client outcomes for success, correlated/malformed replies, per-item/global rejection, transport loss, failed COTP/setup reconnect, exhausted allowance, duplicate writes and terminal closure. Exercise missing supported combinations with replayable bounded peers; document model-only events and unsupported equivalence claims. | Locally validated: [selected-rule coverage mapping](../reports/live-coverage-2026-09-24.md) records model/client differences; 16 new seeded mixed histories cover successful stale filtering, rejection reuse, reference wrap and terminal no-resurrection. Fixed 75 and seeded 32 reconnect peers also pass combined checks. Accepted by the owner on 2026-10-07. No full IO equivalence is claimed. |
| L3 — reproducible local validation | Clean-build all four targets; run all Lean tests and the full pinned emulator/peer integration suite; reproduce all eight checked-in corpora exactly; check Python lint/format, workflows and whitespace. Inspect claimed theorem dependencies without admissions or added proof axioms. | Passed on the final integrated changes: 163 clean build jobs, all native/full integration tests, eight exact corpus comparisons, 1,024 pure fuzz histories / 23,730 events, Ruff and actionlint; three new contracts/core have standard axioms only. See [validation record](../reports/classic-progress-2026-09-23.md#completion-closure--2026-09-24-locally-validated). The theorem-dependency inspection is now automated by `lake exe s7-lean-axioms` (1,388 theorems), and the integration suite also passes on Windows. Accepted by the owner on 2026-10-07. |
| L4 — supported-profile and release handoff | Document installation/build/use, public operation groups, structured errors, replay/write uncertainty, supported service/value limits, fixture/proof evidence distinctions and hardware/runtime exclusions. Record the tested toolchain/platform/dependencies; verify an isolated downstream Lake consumer using only public library imports. Verify publication and platform checks separately after authorized publication. | Local handoff validated: [supported profile and release gates](RELEASE.md), README usage and [offline external Lake consumer](../integration/package_smoke.py) pass combined checks. Accepted by the owner on 2026-10-07. Version 0.1.1 was published after its exact-revision CI passed; 0.2.0 was published after its exact-revision main, tag and resource-soak CI passed on Linux and macOS (see [the notes](releases/0.2.0.md) and [readiness record](../reports/release-readiness-0.2.0-2026-10-07.md)). |

These gates deliberately do not require exhaustive fuzzing, a proof of all IO, a
new server, or changes to python-snap7. Packaging must not pull corpus/JSON/fuzz
tool dependencies into the ordinary client; the
[import-boundary guard](../integration/import_boundaries.py) checks that separation.

## Explicit external and runtime boundaries

| Gate | Evidence needed before changing the claim | Current state |
| --- | --- | --- |
| H1 — controller-qualified service profile | Known adjacent counter/timer captures or a lab controller for index semantics; named CPU/firmware tests for read/write, management layouts and service availability; controlled authorization/CPU-control/clock/block-transfer/delete/maintenance/process-image tests. Record request/response captures and outcomes without assuming remote mutation from ACK absence. | s7-lean has been run against four physical S7-1200/1500 controllers (CPU 1211C V4.7, CPU 1511-1 PN V2.9, two CPU 1512SP F-1 PN at V2.6 and V4.1) in [this report](../reports/real-controllers-2026-11-28.md): CPU state, order code (after the firmware-version fix recorded there), DB/M/I/Q reads, DB writes with read-back, multi-request reads, and per-item refusals behave as expected on all four, and CPU information on the three S7-1500s; 20 of the captured PDUs are pinned as offline regression vectors in [RealControllerTests](../LeanS7/RealControllerTests.lean). All four refuse clock and block services, the CPU 1211C refuses CPU information (SZL 0x001C), the three S7-1500s refuse protection information, and the CPU 1511 refuses counters and timers, so these remain unqualified; M/I/Q writes were not tested. Counter/timer addressing was read on one S7-300 (CPU 315-2 DP, FW V2.0.8) with python-snap7 3.6.0 in [this report](../reports/real-s7-300-counters-timers-2026-12-01.md): address `n` returned counter or timer `n`, odd numbers included, numbers 0 to 255 exist, and a three-request read advanced by elements; s7-lean's model was changed to match (#53), and 16 of those PDUs are pinned in [RealS7300CounterTimerTests](../LeanS7/RealS7300CounterTimerTests.lean). That is one CPU and firmware, reads only, at PDU 240; `s7-lean-cli read c` and `read t` then read the same 256 counters and timers on it, and three S7-1500s refused all counter/timer reads. A [second run](../reports/real-s7-1200-v4.0-2026-12-01.md) on a CPU 1215C V4.0 and an S7-300 CPU 315-2 DP V2.0.8 records each CPU's read-only service profile. On the CPU 315-2 DP, s7-lean's `state`, `clock` and `blocks list` worked. The CPU 1215C refuses clock and block services under another USER_DATA function group than the request's. s7-lean now reports such a refusal as a PLC refusal; `userDataGroupMismatchError_refusal` limits that to complete, error-carrying replies without data, and the captured replies are pinned as regression vectors in RealControllerTests. That report does not cover any other S7-300/400 service. A [third run](../reports/real-controllers-2026-12-06.md) adds, on the same CPU 315-2 DP, the order code, block information, DB/M/I/Q reads that match python-snap7, a multi-request read at PDU 240 and typed reads, and the read-only profile of a CPU 1512SP F-1 PN at FW V1.8.4; the CPU 315-2 DP refuses CPU information (0xD401), and its CP and protection information remain unread by s7-lean. s7-lean also [uploaded two logic blocks](../reports/real-s7-300-block-upload-2026-12-02.md) from the CPU 315-2 DP. Synthetic packets, emulator results, source reviews and independently written test oracles do not satisfy this gate. Captures qualify only the behavior they actually show. Six public captures of real controllers (SZL, clock, block lists, a block download and complete uploads, CPU-control jobs, variable reads) are replayed through the Lean codecs in [this report](../reports/real-s7-300-captures-2026-10-07.md): all 351 checks agree, which qualifies exactly those conversations and nothing about other CPUs or firmware. Twenty-two of the captured PDUs are also pinned as offline regression vectors in [RealDeviceTests](../LeanS7/RealDeviceTests.lean). |
| H2 — hard native cancellation | A usable cancellable-send/immediate-close runtime primitive, implementation using it, and deterministic stuck-send/cleanup tests. | Implemented (#99, issue #26). Accepted by the owner on 2026-12-09. Lean 4.37.0-rc1 (the pinned toolchain) added `Std.Async.TCP.Socket.Client.close`, which cancels pending reads, writes, connects and shutdowns. [Transport](../LeanS7/Transport.lean) bounds every send by its deadline and closes the socket when a send, setup step or TCP connect fails or runs out of time, and `disconnect` closes the socket in every case after its budgeted disconnect request and graceful shutdown. [HardCloseTests](../LeanS7/HardCloseTests.lean) runs against a loopback peer that never reads: a budgeted send times out on time and leaves the socket closed, `close` cancels a send without a budget, and a budgeted `disconnect` ends a connection whose send is stuck. Not covered: DNS lookups, which are abandoned rather than cancelled, and the total duration of several reconnect attempts. |

Cross-testing an independently implemented endpoint is valuable additional
interoperability evidence, but does not waive H1. The
[official native-server profile](../reports/native-interop-2026-09-24.md) now passes
locally at PDU240/480 for selected memory, metadata and CPU-state operations;
uncovered services do not inherit that result. Source-only comparisons and
standard-library corpus oracles must not be relabeled as native-client execution
or real-controller captures.

## Evidence and update discipline

- [Corpus schema and limits](../conformance/v1/README.md): TPKT, COTP-data, S7,
  operations, values, primitive conversations, active sessions and management.
- [Progress and local validation record](../reports/classic-progress-2026-09-23.md).
- [Seeded fuzz coverage and replay limits](../reports/session-fuzz-2026-09-24.md).
- [0.1.0 release-readiness record](../reports/release-readiness-2026-09-24.md) and
  [release notes](releases/0.1.0.md). Hosted results are revision-specific.
- [USER_DATA supported profile](../reports/userdata-evidence-2026-09-24.md),
  [advanced decoder audit](../reports/advanced-decoder-evidence-2026-09-24.md) and
  [counter/timer addressing evidence](../reports/addressing-evidence-2026-09-09.md), and the
  [S7-300 counter/timer run](../reports/real-s7-300-counters-timers-2026-12-01.md).

Update a gate only with linked implementation/evidence and the exact remaining
limitations. Keep earlier reports as dated evidence rather than rewriting their
historical observations. A merged commit, passing CI, or additional proof is not
alone owner acceptance of the completeness milestone.
