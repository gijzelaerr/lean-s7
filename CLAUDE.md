# s7-lean repository guidance

## Project

s7-lean is an independent, exploratory Lean 4 implementation of Siemens classic
S7 communication over ISO-on-TCP. Its primary goals are to build practical
experience with Lean and formal proofs, and to determine how an executable
specification and machine-checked protocol properties can improve python-snap7
and other S7 implementations. A usable client is an important validation vehicle,
not the sole outcome. It does not preserve the python-snap7 API and does not
require Python at runtime.

The toolchain is pinned in `lean-toolchain`. Do not upgrade it incidentally.

## Architecture

- `LeanS7/Binary.lean`: bounded binary readers and writers.
- `LeanS7/TPKT.lean`: RFC 1006 framing and framing properties.
- `LeanS7/COTP.lean`: ISO 8073 connection and data TPDUs.
- `LeanS7/S7.lean`: classic S7 PDU codecs and validation.
- `LeanS7/Protocol.lean`: composed TPKT/COTP/S7 framing and stack-level proofs.
- `LeanS7/Chunking.lean`: proved transfer chunk plans and coverage bounds.
- `LeanS7/MultiValidation.lean`: whole logical-range/write-request validation before IO.
- `LeanS7/IOPlan.lean`: monad-generic chunk loops that the client's area and multi-item
  reads/writes run in IO, and the retry loop of `exchangeWithRetries`.
- `LeanS7/IOPlanAssurance.lean`: proofs that those loops issue exactly the planned chunk requests, and that the
  multi-item batching loop (`batchLoop`) sends every item once, in order, and that the retry loop (`retryLoop`)
  makes one attempt plus at most its budget in reconnecting retries.
- `LeanS7/BatchLoopAssurance.lean`: the batching loop with the client's planners fits every batch in the negotiated PDU.
- `LeanS7/BatchEncoderAssurance.lean`: actual multi-item encoder sizes and planner correspondence.
- `LeanS7/RetryPolicy.lean`: conservative operation-aware replay policy.
- `LeanS7/WriteProgress.lean`: structured acknowledged/rejected/uncertain wire writes.
- `LeanS7/ValueCodecAssurance.lean`: actual surrounded value-codec round-trip proofs.
- `LeanS7/Diagnostic.lean`: diagnostic buffer (SZL 0x00A0) records as python-snap7 reads them, with
  round-trip and canonical-form proofs; used by `Client.readDiagnosticBuffer`.
- `LeanS7/Optimizer.lean`: python-snap7's read optimizer (sort, merge, split, packetize) with
  item-coverage and PDU-fit proofs; not used by the client.
- `LeanS7/DateTime.lean`: DATE, TOD, LTOD, LDT, TIME, LTIME, S5TIME, DT, DTL, CHAR and WCHAR values with
  round-trip and canonical-form proofs; not used by the client.
- `LeanS7/Routing.lean`: routed connection requests (S7 subnet ID and target address in 28-byte TSAPs, libnodave's
  layout) with round-trip proofs; `ClientConfig.route` sends them.
- `LeanS7/TagValue.lean`: the values in a tag's bytes as python-snap7's `decode_tag`/`encode_tag` read and
  write them (BOOL arrays bit by bit, STRING, FSTRING and WSTRING), with round-trip, exact-size and
  kept-bits proofs; used by `Client.readTag`, `Client.readTags` and `Client.writeTag`.
- `LeanS7/DbSpec.lean`: python-snap7's DB specification text (`parse_specification`) and where `Row.get_value`
  reads each entry, with round trips from entries and from `DbLayout` leaves; not used by the client.
- `LeanS7/RequestEncoderAssurance.lean`: every request encoder decodes back through `decodeJob` or
  `decodeUserDataRequest` to its exact sections and size.
- `LeanS7/SequenceConformance.lean`: mixed multi-item and USER_DATA conversation vectors.
- `LeanS7/Download.lean`: PLC-driven download phases and fragment-prefix proofs.
- `LeanS7/Upload.lean`: upload phases, bounded accumulation, and completion proofs.
- `LeanS7/UserDataAssembly.lean`: bounded SZL/USER_DATA fragment assembly and order proofs.
- `LeanS7/Lifecycle.lean`: client state machine and legal-transition proofs.
- `LeanS7/Management.lean`: USER_DATA, SZL, clock, security, and CPU-control codecs.
- `LeanS7/Advanced.lean`: block discovery, transfer, maintenance, and force-table codecs.
- `LeanS7/Value.lean`: typed DB values, bits, STRING, and WSTRING codecs.
- `LeanS7/TagAddress.lean`: PLC4X and nodeS7 tag-address parsing and PLC4X rendering, with
  the round-trip proof; not used by the client.
- `LeanS7/TagRender.lean`: nodeS7 tag text as python-snap7's `_render_nodes7` writes it, with the round trip
  on the tags nodeS7 can name; not used by the client.
- `LeanS7/Logo.lean`: LOGO! VM addresses (`V10.3`, `VW20`) as python-snap7's LOGO! client
  parses them, their DB 1 ranges, read values and written bytes, with round-trip proofs; not used by the client.
- `LeanS7/Partner.lean`: partner (peer-to-peer) BSEND and USEND data frames and acknowledgements as
  python-snap7's `Partner` builds them, with round-trip and canonical-form proofs; not used by the client.
- `LeanS7/PartnerSequence.lean`: how `Partner.b_send` splits a block and `_b_recv_loop` acknowledges and
  reassembles it, with PDU-fit and reassembly proofs; not used by the client.
- `LeanS7/Ppi.lean`: S7-200 PPI serial frames (SD1, SD2, SD3, SC) as python-snap7's `snap7.ppi` writes,
  decodes and reads them from a byte stream, with round-trip and canonical-form proofs; not used by the client.
- `LeanS7/PpiExchange.lean`: `PPITransport.exchange` (acknowledge, poll, retries) on a byte stream and the S7-200
  requests `PPIClient.read_area`/`write_area` send, with reply, write-bound and frame-fit proofs; not used by the client.
- `LeanS7/Discovery.lean`: PROFINET DCP Identify requests and responses as python-snap7's discovery sends and reads
  them through pnio-dcp, and its `Device`, with round-trip and canonical-form proofs; not used by the client.
- `LeanS7/Server.lean`: python-snap7's server emulator (`Server._process_request`) for setup, read var, write var,
  USER_DATA, PLC control, upload and download jobs, with read-after-write, isolation, framing and download proofs; not used
  by the client.
- `LeanS7/ServerSession.lean`: the server's ISO connection (`_handle_client`: COTP connection request and confirmation,
  data-frame reassembly, disconnect) on the bytes one client sends, with reassembly and confirmation proofs.
- `LeanS7/SzlRecords.lean`: python-snap7's typed SZL getters (`snap7.szl`: CPU info, CPU state, CP info, order code,
  protection) with read-back, firmware-record and server-agreement proofs; not used by the client.
- `LeanS7/Transport.lean`: TCP, TPKT, and COTP IO.
- `LeanS7/Client.lean`: client lifecycle and public operations.
- `CliMain.lean`: read-only-by-default command-line tool; nothing imports it. `docs/CLI.md` is
  its written contract for ports: change both together.
- `DecodeMain.lean`: stdin/stdout decoder oracle for differential fuzzing and the uniform
  `conformance/v1/decode.json` corpus (`integration/conformance.py`); nothing imports it.
- `Tests.lean`: deterministic unit and golden-packet tests.
- `tla/`: TLA+ models of python-snap7's write replay, async client, block transfers and BSEND receive, checked
  by `python3 tla/check.py tla2tools.jar` (TLC 1.7.4); `tla/trace/` replays each counterexample against python-snap7.
- `integration/run.py`: end-to-end tests against a pinned python-snap7
  emulator on a dynamic localhost port.

Keep pure protocol codecs separate from IO. Validate lengths, discriminators,
references, negotiated limits, and return codes before exposing payload data.
Do not use panicking ByteArray indexing in packet decoders.

## Required checks

Run the complete local check before every commit:

```console
lake clean
lake build s7-lean s7-lean-tests s7-lean-conformance s7-lean-fuzz s7-lean-axioms s7-lean-cli s7-lean-decode
lake exe s7-lean-tests
lake exe s7-lean-axioms
python -m pip install "python-snap7==3.0.0"
python integration/run.py
python integration/cli_smoke.py
python integration/python_snap7_consumer.py
# also, in a separate virtualenv with python-snap7==3.8.0 (CI does this)
python integration/python_snap7_consumer.py
python integration/corpus_package.py --check
python integration/conformance.py verify
python integration/corpus_package.py --verify-package
```

`integration/run.py` also runs on Windows; the resource-stress and scalability steps, which need Linux/macOS process metrics, are skipped there with a message.

Also run Python lint and formatting checks on integration harness changes.
For changes affecting independent endpoint testing, also run:

```console
python integration/native_snap7_build.py
python integration/native_snap7.py --library .lake/native-snap7/libsnap7.dylib
python integration/native_client_requests.py --library .lake/native-snap7/libsnap7.dylib --check
python integration/native_client_chunks.py --library .lake/native-snap7/libsnap7.dylib --check
```

For wire-format changes, the optional `python integration/real_captures.py` replays public real S7-300 captures
(needs network once and `lake build s7-lean-decode`); all s7-lean checks must stay green.

For changes to a model of python-snap7 behaviour, run every differential fuzzer with
`PYTHONPATH=<python-snap7 master checkout> python integration/fuzz_all.py --seed N` (needs
`lake build s7-lean-decode` and `pip install pnio-dcp`); each must keep reporting no unexplained
disagreement. CI runs it with seed 1 against the python-snap7 commit `ci.yml` pins, and `.github/workflows/fuzz.yml` runs three new seeds every
night against python-snap7 master.

For changes affecting the conformance corpus or wire formats, also run the optional
`python integration/wireshark_corpus.py` (needs `tshark` 4.6.x) and review any baseline change.

Use `libsnap7.so` on Linux and `snap7.dll` on Windows (built with the Visual Studio
C++ tools). This downloads a pinned official native Snap7 test
dependency; it is not linked into the client and contacts localhost only.
GitHub Actions is a final platform check, not a substitute for local testing.

## Compatibility strategy

Use several independent layers of evidence:

1. Lean unit tests and proofs for local invariants.
2. Golden wire vectors derived from protocol documentation and captures.
3. End-to-end behavior against the python-snap7 emulator.
4. Cross-tests against other implementations and Wireshark where useful.
5. Explicit real-PLC validation before claiming production compatibility.

Do not treat python-snap7 behavior alone as the protocol specification.

The long-term shared artifact should be a versioned, language-neutral
conformance corpus generated from the Lean model. It should describe structured
inputs, expected wire bytes, decoded values, and expected failures so that
python-snap7 and independent S7 implementations can consume the same cases.

Prioritize proofs at pure protocol boundaries:

- bounded and total decoding of untrusted packets
- encode/decode round trips and exact encoded lengths
- adherence to negotiated PDU limits
- complete, non-overlapping chunk coverage
- order-preserving multi-item batching within count and size limits
- request/response correlation and legal connection-state transitions

Writing implementation code in Lean is not sufficient evidence for a formal
claim. Describe a property as verified only when the corresponding theorem is
present and checked. Likewise, conformance testing Python against a proved Lean
model provides strong assurance but is not a formal proof of the Python source.

## Contributions

- Keep related client work in one coherent branch or pull request.
- Track substantial missing capabilities with focused GitHub issues.
- Run all checks locally before committing or pushing.
- Never force-push or rebase a published branch unless explicitly requested.
- Never attribute commits or pull requests to Codex, Claude, OpenAI,
  Anthropic, an AI assistant, or any other agentic programming agent or tool.
  Do not mention them in commit messages, commit trailers, pull-request titles,
  or pull-request descriptions, and do not add co-author trailers, generated-by
  text, or AI signatures. Always use
  `Gijs Molenaar <gijsmolenaar@gmail.com>` as the Git author and committer, and
  inspect full commit metadata before every push.
- This library can control industrial equipment. Use conservative defaults,
  reject malformed or ambiguous packets, and do not imply safety certification.
