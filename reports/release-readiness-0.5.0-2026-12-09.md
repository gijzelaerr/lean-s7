# Classic S7 0.5.0 readiness — 2026-12-09

Version 0.5.0 was prepared, tagged and **published on 2026-12-09**. `docs/RELEASE.md`
requires the repository owner to approve the version, tag and publication. The owner
asked on 2026-12-09 for new releases of all libraries to be published, which approved
version 0.5.0 and the `v0.5.0` tag on commit `27eb901`. Versions 0.1.0 to 0.4.0 and
their tags are untouched.

The owner accepted gate H2 on 2026-12-09 by asking for issue #26 to be fixed and merging
#99; `docs/COMPLETENESS.md` records that. No other gate changes state in this release.

## What changed since 0.4.0

Seventeen changes were merged since `v0.4.0` (#83–#99). Behaviour changes in production
code, each merged on its own:

- Sends take an absolute deadline, and a send, setup step or TCP connect that fails or
  runs out of time closes the socket, which cancels the pending native operation through
  `Std.Async.TCP.Socket.Client.close` of the pinned Lean 4.37.0-rc1; `disconnect` always
  ends by closing the socket (#99, gate H2, issue #26).
- Error-free job responses must be ACK_DATA; PLC-control replies stay lenient (#94).
- USER_DATA refusals sent under another function group are reported as PLC refusals
  (#86).
- Counters and timers are addressed by number, and long counter/timer reads are chunked
  by elements over several requests; multi-request counter/timer writes are still
  rejected (#85, issue #53).
- `lean-s7-cli` gains `read c|t` (#85), and `info` prints each part on its own (#97).

New proofs and models: the chunk loops as monad-generic plans proved to issue exactly the
planned requests (#90), the standard-access DB layout model checked against 589 leaves in
31 PLC-confirmed DBs (#91, #96), and canonical-encoding subsets with non-canonical
witnesses (#92). The S7comm Plus VLQ codecs of #93 moved to lean-s7commplus (#95).
Everything else is controller evidence and reports (#84, #87, #88, #89, #96, #97, #98) and
the 0.4.0 publication record (#83). See [the release notes](../docs/releases/0.5.0.md),
including the removed `S7.EncodeError.misalignedAddress` and `MultiValidation.readFits`.

## Corpus

Conformance corpus 1.2.0 was introduced by #85 and #86 and has not been tagged or
published; the latest published corpus is 1.1.2 (`corpus-v1-1.1.2`). This change keeps
1.2.0 and only sets its `lean_s7_version` to 0.5.0, so the first published 1.2.0 records
this version. Unlike 1.1.2, 1.2.0 changes content: `s7.json` gains four counter/timer
address cases and `management.json` six foreign-group USER_DATA decoder cases (186
decoder cases in all). The change since 1.1.2 is additive: no line of the eight JSON files
was removed, so existing case ids and bytes are unchanged.

## Local validation of the candidate (Windows 11, Lean 4.37.0-rc1)

Run on the candidate working tree (base `a50d92e` plus the version, notes and corpus
provenance edits in this change), with Python 3.13.16 virtual environments created by
`uv` outside the checkout, one for python-snap7 3.0.0 and one for 3.5.0:

- `lake clean`, then a build of all seven targets (`lean-s7`, `lean-s7-tests`,
  `lean-s7-conformance`, `lean-s7-fuzz`, `lean-s7-axioms`, `lean-s7-cli`,
  `lean-s7-decode`): 310 jobs, no warnings.
- `lake exe lean-s7-tests` passes, including the real-controller, S7-300 counter/timer and
  upload vectors, the hard-close tests and the DB layout ground truth (589 leaves in 31
  standard DBs, all PLC-confirmed). `lake exe lean-s7-axioms`: 2,659 theorems, 138
  documented theorem names resolved, 0 failures.
- All eight corpora reproduce exactly (`lake exe lean-s7-conformance <name>` compared with
  each checked-in file, as CI does). `corpus_package.py --check` and `--verify-package`
  pass; the archive `lean-s7-conformance-v1-1.2.0.tar.gz` (33,194 bytes) is reproducible.
  `corpus_package.py --write` changes only `lean_s7_version` in `MANIFEST.json`.
- The full pinned emulator, fault and peer integration suite (`integration/run.py`,
  python-snap7 3.0.0) passes on Windows, including the import-boundary guard for six
  public/executable roots and the external Lake package smoke test. The resource-stress
  and scalability steps are skipped on Windows (no process metrics).
- The CLI smoke test passes. The python-snap7 consumer runs against 3.0.0 (590 cases:
  95 agree, 302 gap, 52 ambiguity, 141 disagree) and 3.5.0 (590 cases: 429 agree, 85 gap,
  14 ambiguity, 62 disagree) and matches the recorded baselines.
- Ruff 0.16.8 (the version CI pins) lint and format pass on `integration/` (54 files);
  `git diff --check` is clean. This change does not touch `integration/`.
- The official native Snap7 endpoint cross-tests pass at PDU 240 and 480 (revision
  `30f37da`, built locally with Visual Studio; library SHA-256 `4b376292…`); the native
  client's request golden vectors (60) and chunk sequences (14) match.
- The optional real-capture replay: 351 of 351 lean-s7 checks agree on six public
  captures (taken from the local capture cache, digests verified by the script).
- The optional differential fuzzer (`integration/python_snap7_fuzz.py`, python-snap7
  3.5.0, seed 1, 3,473 inputs from 23 accepted corpus cases) reports no
  accepted-but-different values; lean-s7 rejects 45 mutants that python-snap7 accepts
  (1 upload, 44 USER_DATA), and one seed already disagrees unmutated and is excluded.

Not run: the optional Wireshark corpus comparison (`integration/wireshark_corpus.py`),
because `tshark` 4.6.x is not installed on this machine and CI does not run it. #86
updated its baseline (`integration/wireshark_baseline.json`) for the foreign-group cases;
it has not been re-run on this release. The resource soak needs Linux or macOS and runs in CI on
the tag.

## CI evidence

Every change merged since 0.4.0 (#83–#99) passed CI (Linux, macOS and Windows) on its own
pull request before merging; only the Dependabot job was skipped.
That is not evidence for the tagged revision.

Exact-revision evidence for tag `v0.5.0` (commit `27eb901`), all green:

- [CI on the merge commit of `main`](https://github.com/gijzelaerr/lean-s7/actions/runs/48246160478), Linux, macOS and Windows;
- [CI on the tag](https://github.com/gijzelaerr/lean-s7/actions/runs/48246196113), Linux, macOS and Windows;
- [resource soak on the tag](https://github.com/gijzelaerr/lean-s7/actions/runs/48246288281), 32 rounds, Linux and macOS.

The release attachment `validation-0.5.0.json` records these runs and the local checks.
The release is at <https://github.com/gijzelaerr/lean-s7/releases/tag/v0.5.0>; corpus
1.2.0 is [`corpus-v1-1.2.0`](https://github.com/gijzelaerr/lean-s7/releases/tag/corpus-v1-1.2.0).

## Not covered

No controller-qualified profile: the controllers in the 2026-11-28, 2026-12-01 and
2026-12-06 reports and the replayed captures cover only the services and conversations
they contain (gate H1, issue #25). Still open and needing hardware: block upload at PDU
480 and a separate MC7 upload (#24), captures from other classic-S7 controllers (#59),
counter/timer writes across requests and CPU start/stop on a controller that accepts
them. DNS lookups are abandoned rather than cancelled, and the total duration of several
reconnect attempts is not bounded. No full IO/scheduler equivalence proof; the native
Snap7 and python-snap7 dependencies remain test-only. The pinned toolchain is a Lean
release candidate.
