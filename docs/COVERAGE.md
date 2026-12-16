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

The session-password encoder: its XOR chain runs in two `for` loops, which the toolchain
gives no lemmas for. Known-answer tests in `Tests.lean` and the native-client request
comparisons (`NativeRequestTests`) stand in:

- `LeanS7.S7.encodePassword`

Dialect dispatch, outside the proved PLC4X and nodeS7 round trips; the differential fuzzer
against python-snap7 stands in:

- `LeanS7.TagAddress.parseDialect`

## Trust boundaries

What is not proved, by design or for now, and the evidence that stands in for a proof.

| Boundary | Modules | Evidence instead |
| --- | --- | --- |
| The client's IO beyond its loops: the exchange inside each loop, connection setup, and the single-request USER_DATA operations | `Client`, `Transport` | `IOPlan` proves the area and multi-item chunk loops, the multi-item batching loop and the retry loop on a recording exchange, and every client loop (SZL, USER_DATA, upload and download fragments included) is total; everything else reads controller bytes only through the proved decoders; `integration/run.py`, the scripted peers and runs on real controllers |
| Controller behaviour | Counter/timer addressing, SZL field meaning, service availability | The captures and hardware runs cited in COMPLETENESS.md (gate H1) |
| TCP and sockets | Lean's `Std.Async.TCP` | Out of this repository's scope; deadline and close behaviour are tested (gate H2) |
