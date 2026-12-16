# Proof coverage

What s7-lean proves and what it does not, in a form CI checks. The
[completeness contract](COMPLETENESS.md) says which features the client offers and how far
each is verified; this file tracks the proof gaps, so that they can only shrink. The
[coverage plan](plans/coverage.md) orders the work.

`lake exe s7-lean-axioms` prints the codec coverage and fails when:

- a codec (a definition whose name starts with `decode`, `encode` or `parse`, outside the
  conformance-corpus generator `LeanS7.Conformance`) appears in the statement of no project
  theorem and is not listed below;
- a codec listed below now appears in a theorem: take it off the list;
- a name listed below is not a definition.

"Appears in a theorem" is a floor, not a guarantee: a decoder must still have the
round-trip and canonical-form (or leniency, or lossy) theorems the repository's rules ask
for. The list below is the work left at that floor.

## Codecs without a theorem

Request encoders. Their bytes are pinned by the conformance corpus, golden packets and the
native-client request comparisons, not by a theorem (plan phase 2):

- `LeanS7.S7.encodeDbRead`, `LeanS7.S7.encodeDbWrite`
- `LeanS7.S7.encodeReadSzl`, `LeanS7.S7.encodeReadSzlContinuation`,
  `LeanS7.S7.encodeUserDataContinuation`
- `LeanS7.S7.encodeReadClock`, `LeanS7.S7.encodeSetClock`
- `LeanS7.S7.encodePlcStop`, `LeanS7.S7.encodePlcHotStart`, `LeanS7.S7.encodePlcColdStart`
- `LeanS7.S7.encodePassword`, `LeanS7.S7.encodeSetPassword`, `LeanS7.S7.encodeClearPassword`
- `LeanS7.S7.encodeListBlocks`, `LeanS7.S7.encodeListBlocksOfType`, `LeanS7.S7.encodeGetBlockInfo`
- `LeanS7.S7.encodeStartUpload`, `LeanS7.S7.encodeUpload`, `LeanS7.S7.encodeEndUpload`
- `LeanS7.S7.encodeRequestDownload`, `LeanS7.S7.encodeDownloadEndedResponse`,
  `LeanS7.S7.encodeInsertBlock`, `LeanS7.S7.encodeDeleteBlock`
- `LeanS7.S7.encodeCompress`, `LeanS7.S7.encodeCopyRamToRom`

Tag and LOGO! parsing outside the proved PLC4X and address round trips; the differential
fuzzers against python-snap7 stand in:

- `LeanS7.TagAddress.parseNodeS7`, `LeanS7.TagAddress.parseNodeS7Upper`,
  `LeanS7.TagAddress.parseDialect`
- `LeanS7.Logo.decodeVm`, the value a LOGO! read returns

## Trust boundaries

What is not proved, by design or for now, and the evidence that stands in for a proof.

| Boundary | Modules | Evidence instead |
| --- | --- | --- |
| The client's IO beyond the chunk loops: the per-chunk exchange, connection setup, USER_DATA operations, transfers and the `partial` batching loops | `Client`, `Transport` | `IOPlan` proves the area and multi-item chunk loops on a recording exchange; everything else reads controller bytes only through the proved decoders; `integration/run.py`, the scripted peers and runs on real controllers |
| Controller behaviour | Counter/timer addressing, SZL field meaning, service availability | The captures and hardware runs cited in COMPLETENESS.md (gate H1) |
| TCP and sockets | Lean's `Std.Async.TCP` | Out of this repository's scope; deadline and close behaviour are tested (gate H2) |
