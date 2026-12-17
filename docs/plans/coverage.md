# Plan: full coverage of python-snap7

Status (2026-12-16, end of day): phases 1 to 3 and 5 to 7 are done in s7-lean; phase 4's
python-snap7 side (running the newer fuzz kinds in python-snap7's CI) is open. Every
python-snap7 module has a Lean model fuzzed against it, 175 of 177 codecs are stated in a
theorem (the two left are listed in [COVERAGE.md](../COVERAGE.md) with reasons), every client
loop is total with its order and bound theorems, the port corpus holds every oracle kind
(corpus 1.5.0), and TLA+ models cover replay, the async request path, transfers and BSEND
receive. "Where s7-lean stands" below keeps the starting estimate; "The boundary" at the end
names what is not proved. The baseline was s7-lean d3ceda7 and python-snap7 e3b8911.

This plan follows s7commplus-lean's `docs/plans/coverage.md`, which took s7commplus-lean
to full coverage of the Python s7commplus package. It widens the
[completeness contract](../COMPLETENESS.md), whose scope leaves python-snap7 parity and
a server out, to everything python-snap7 ships.

## Where s7-lean stands

About 60% of the bar below, by judgement from a scan of the code, not a measurement;
phase 1 makes the codec part measurable.

| Part | Estimate | Basis |
| --- | --- | --- |
| Surface: python-snap7 `Client` operations | about 85% | About 40 of 47 distinct operations modelled (typed `db_read_*` wrappers and `as_*` variants folded in) |
| Surface: the whole library | about 60% | The surface table below |
| Proof: decoders | about 95% | Every response decoder has an extent contract and a canonical-form theorem; the nodeS7 and `DbLayout` declaration parsers do not |
| Proof: request encoders | about 20% | About 30 of roughly 45 encoders appear in no theorem; byte equality with python-snap7 rests on the corpus |
| Implementation: Lean client IO | about 30% | `IOPlan` proves the chunk loops; the exchange, setup and every other operation are not proved |
| Concurrency and time (TLA+) | 0% | No models |

python-snap7's CI already holds python-snap7 to the model in part: the `lean-conformance`
job compares it with the conformance corpus, `tests/test_lean_properties.py` states
s7-lean theorems as Hypothesis properties, and the tag, LOGO!, partner and decoder
fuzzers in `integration/` compare it with the Lean decoders.

## What 100% means

Coverage is complete when all four hold:

1. **Surface.** Everything python-snap7 sends, parses or answers has a Lean model.
2. **Proof.** Every decoder has a round-trip theorem plus a canonical-form,
   proved-leniency or lossy characterisation; every encoder has a theorem and is
   byte-equal to python-snap7 on the corpus; every state machine has its safety
   theorems. Nothing depends on `sorry`, and the axiom audit allows only `propext`,
   `Classical.choice` and `Quot.sound`.
3. **Implementation.** The Lean client's IO is proved to send exactly the planned
   requests through the proved codecs, as `IOPlan` does for the chunk loops.
   python-snap7 runs the corpus and a fuzz kind for every decoder in CI.
4. **Named trust boundaries.** What is not proved is listed by name with its evidence:
   sockets and serial ports, controller behaviour (captures) and anything else left over.

Hardware gate H1 in [COMPLETENESS.md](../COMPLETENESS.md) is evidence, not proof, and
stays outside this definition.

## Gaps: protocol surface not modelled

| python-snap7 | Lean today | What it takes | Size |
| --- | --- | --- | --- |
| `read_diagnostic_buffer` (SZL 0x00A0) | Done: `Diagnostic`, `Client.readDiagnosticBuffer`, `integration/diagnostic_fuzz.py`; found two python-snap7 bugs (gijzelaerr/python-snap7#1041) | | done |
| `connect_routed` (routing TSAPs, subnet) | Done: `Routing`, `ClientConfig.route`, `integration/routing_fuzz.py`, `integration/routing.py`; python-snap7 sent routing in the wrong COTP parameters (fixed in python-snap7, libnodave's layout) | Hardware check through a routing CPU | done |
| DATE, TOD, LTOD, DT, LDT, DTL, TIME, LTIME, S5TIME, CHAR, WCHAR and fixed strings (`util/getters.py`, `util/setters.py`) | Done except fixed strings: `DateTime`, `integration/value_fuzz.py` (52,800 values, none read differently) | Fixed strings | done |
| `read_tag`, `write_tag`, `read_tags` | Done: `TagValue` (every fixed-size type and STRING, FSTRING, WSTRING), `Client.readTag`, `Client.readTags`, `Client.writeTag`, `integration/tag_operations.py`, `integration/tag_value_fuzz.py` (23,200 tags, none read or written differently); found python-snap7's BOOL-array bug (gijzelaerr/python-snap7#1043) | | done |
| `optimizer.py` (sort, merge, split, packetize, extract), used by `read_tags` and ha-s7 | Done: `Optimizer` (`plan_items`, `plan_fits`), `integration/optimizer_fuzz.py`: 12,000 plans identical to python-snap7's | | done |
| nodeS7 tag rendering | Done: `TagRender.renderNodeS7`, round trip on the tags nodeS7 can name, fuzzed against `_render_nodes7` | Round trip on the subset python-snap7 can render | 1 PR |
| `util/db.py` layout specification (`parse_specification`, `DB`, `Row`) | Done: `DbSpec` parses the text and gives `Row.get_value`'s offsets; `DbLayout` leaves written as a specification read back at their STEP 7 offsets; fuzzed against python-snap7 | Parse the specification into `DbLayout` declarations; fuzz against python-snap7 | 1 PR |
| LOGO! writes | Done: `Logo.encodeVm` with size, round-trip, canonical and kept-bits theorems, fuzzed against `Logo.write()` | Value packing for bit, byte, word and double-word writes | 1 PR |
| Partner USEND and the BSEND fragment sequence | Done: USEND codecs with round-trip and canonical theorems; `PartnerSequence` splitting, PDU fit and reassembly theorems; both fuzzed | USEND frames; sequence numbers and reassembly to the announced length | 2 PRs |
| PPI (S7-200 serial, `ppi.py`) | Done: `Ppi` SD1/SD2/SD3/SC codecs and the stream reader with round-trip and canonical theorems; `PpiExchange` the acknowledge/poll exchange and the S7-200 read and write requests, with reply-provenance, write-bound and frame-fit theorems; both fuzzed | Frame codecs and checksum; serial IO stays a trust boundary | 2 PRs |
| Discovery (`discovery.py`, PN-DCP) | Done: `Discovery` DCP frames and blocks with round-trip and canonical theorems, the Identify request pnio-dcp sends, strict Identify responses and python-snap7\'s `Device`; fuzzed against pnio-dcp | Identify request and response codecs with round-trip and canonical theorems; raw-socket IO stays a trust boundary | 2 PRs |
| Server (`snap7/server`) | Done: `Server` setup, read var, write var, USER_DATA, PLC control, upload and download with read-after-write, isolation, framing, reply and download theorems, and `ServerSession` (COTP connection, reassembly, disconnect); fuzzed against `Server._process_request` in whole conversations and `_handle_client` on whole byte streams | A pure job handler: decode each request, answer from registered areas and CPU state; prove every reply is accepted by the client's decoders and a read returns what the last write stored | 4 PRs |
| `AsyncClient` and the `as_*` callbacks | `Correlation.Gate` models serialization | TLA+, below | see TLA+ |

## Gaps: proofs missing in existing modules

| Gap | What to prove | Size |
| --- | --- | --- |
| No codec coverage check | Port s7commplus-lean's check to `s7-lean-axioms` and add `docs/COVERAGE.md`: every `decode*`, `encode*` and `parse*` appears in a theorem or is listed with a reason | 1 PR |
| Request encoders in no theorem (`encodeReadSzl`, `encodePlcStop`, `encodeSetClock`, `encodeStartUpload`, `encodeDeleteBlock`, `encodeSetPassword`, `encodeConnectionRequest` and about 23 more) | Each decodes back through the job decoder to its parameters, with its exact length | done, except `encodePassword` |
| Typed SZL records | Field meaning, not only extent, where a public layout fixes it | done: `LeanS7.SzlRecords` models python-snap7's five typed getters |

## Gaps: implementations

**The Lean client.** Prove, per public operation, that the frames sent are the pure
encoders' output in order, that every reply goes through a proved decoder, and that an
error stops the operation without a further send: the per-chunk exchange
(`exchangeWithRetries`), `connect` and setup, the USER_DATA operations, upload and
download. The batching loops `readMultiLoop` and `writeMultiLoop` are now the total
`IOPlan.batchLoop`, with its order, coverage and PDU-fit theorems, the retry loop of
`exchangeWithRetries` is the total `IOPlan.retryLoop` (one attempt plus at most the budget
in reconnecting retries), and every client loop is total. About 3 PRs.

**python-snap7.** A fuzz kind for every decoder, request bytes for every operation in the
corpus, and corpus entries for the new surface as it lands. About 2 PRs in python-snap7.

## TLA+

| Behaviour | Property |
| --- | --- |
| python-snap7 `AsyncClient` lock and reconnect | No reply reaches the wrong task; no request runs on a closed connection |
| Retry and replay with a lost write acknowledgement | A non-idempotent request is never replayed; the uncertainty is reported |
| Upload and download with abort or disconnect | Every path ends closed or ended; no fragment is sent after an abort |
| Partner BSEND sequence | No data unit is lost or duplicated; reassembly matches the announced length |

Trace validation of each model against python-snap7's tests, as s7commplus-lean's
`tla/trace/resubscribe.py` does for s7commplus, found two s7commplus bugs that the models
alone did not, so it is the default here.

Done: [tla/](../../tla/README.md) has the four models (`Replay`, `AsyncClient`, `Transfer`,
`Partner`), checked by TLC in CI. Their events are socket timing that no python-snap7 object
records, so instead of trace validation each counterexample is replayed against python-snap7
itself (`tla/trace/`). All four found python-snap7 behaviour: a replayed write overwriting a
later one, cancelled requests making a later one fail, a failed transfer left open on a live
connection, and a BSEND block acknowledged before its length is checked.

## Phases

1. **Measure it** (1 PR). The codec coverage check and `docs/COVERAGE.md`.
2. **Close proof gaps in existing modules** (3 to 4 PRs).
3. **Model the missing surface** (about 18 PRs), likely bugs first: the optimizer, tag
   operations, date and time values, the diagnostic buffer, routed connect, nodeS7
   rendering, the DB specification, LOGO! writes, Partner USEND and sequencing, then PPI,
   discovery and the server.
4. **Hold python-snap7 to the model** (about 2 PRs in python-snap7), as each codec lands.
5. **Prove the Lean client's IO** (about 4 PRs).
6. **TLA+ for concurrency and time** (about 3 PRs), in parallel with phases 3 to 5.
7. **Declare the boundary.** Every row of COMPLETENESS.md proved, or a named trust
   boundary with its evidence. That is the 100% point.

About 34 PRs in s7-lean and 2 in python-snap7.

## Decisions

1. **Scope.** Decided 2026-12-16: everything python-snap7 ships, including PPI frame
   codecs, PN-DCP discovery codecs and the server's job handling. Upload and download
   stay in. Serial and raw-socket IO are trust boundaries.
2. **Definition of 100%.** Proposed: the four parts above, hardware gates separate.
3. **TLA+.** Proposed: models in `tla/` of this repository, TLC in CI, trace validation
   from python-snap7's tests.
4. **This plan in the repository.** Yes, this file.

## The boundary

Phase 7: what is proved, and what is not and stands on named evidence instead.

| Part | State | Not proved, and the evidence instead |
| --- | --- | --- |
| Surface | Every python-snap7 module has a Lean model: client operations, values, tags, optimizer, DB specification, LOGO!, partner, PPI, discovery, server, SZL records | Serial ports and raw sockets (PPI, PN-DCP) are IO, outside the model |
| Proof: codecs | 175 of 177 `decode*`/`encode*`/`parse*` codecs stated in a theorem; only `propext`, `Classical.choice` and `Quot.sound` | `encodePassword` (its XOR loops; known-answer tests) and `parseDialect` (dialect dispatch; the tag fuzzer), as COVERAGE.md lists |
| Proof: python-snap7 parity | Every model is fuzzed against python-snap7 (or pnio-dcp) with accept-different 0 or every difference explained in COMPLETENESS.md | Fuzzing is evidence, not proof; the fuzzers run locally, not in python-snap7's CI (phase 4) |
| Implementation: Lean client | The chunk, batching, retry and fragment loops are total, monad-generic and proved on a recording monad (`IOPlan`, `BatchLoopAssurance`) | The exchange inside each loop (encoding, sockets, timeouts), connect and setup, and that IO behaves like the recording model; covered by the emulator runs (`integration/run.py`) and the CPU 315-2 DP reports |
| Concurrency and faults | TLA+ models checked by TLC in CI ([tla/](../../tla/README.md)) | The models are abstractions, not refinements of the code; their counterexamples are replayed against python-snap7 once, not trace-validated |
| Controllers | | Hardware gate H1: one CPU 315-2 DP and the lab's captures; no claim beyond them |

Open items: python-snap7 running every fuzzer and corpus 1.5.0 in its CI (phase 4). This
repository runs every fuzzer against a pinned python-snap7 in CI and against python-snap7
master every night (`integration/fuzz_all.py`, `.github/workflows/fuzz.yml`). The four
python-snap7 behaviours the TLA+ models found are fixed in gijzelaerr/python-snap7#1044 to
#1047, and the five server bugs the server model found in #1049.
