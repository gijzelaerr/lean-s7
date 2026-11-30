# Classic S7 0.4.0 candidate readiness — 2026-11-30

Version 0.4.0 is prepared as a candidate. `docs/RELEASE.md` requires the repository
owner to approve the version, tag and publication. The owner asked on 2026-11-30 for
the 0.4.0 release to be cut, which approves the version and the `v0.4.0` tag. The tag
goes on the merge commit of this change once its CI passes. Versions 0.1.0 to 0.3.0 and
their tags are untouched.

## What changed since 0.3.0

The toolchain moves from Lean 4.33.1 to Lean 4.37.0-rc1, a release candidate (#76),
with proof adjustments for the new elaborator but no changed theorem statement. Two
behaviour changes in production code, each merged on its own:

- The order-code version is read from the SZL 0x0011 firmware record (index 0x0007),
  falling back to the last three bytes when there is none (#79, issue #78).
- `lean-s7-cli` adds a `--slot 1` hint when a connection fails and `--slot` is not 1
  (#80).

Everything else is tests (20 PDUs from four real S7-1200/1500 controllers as regression
vectors, #81), evidence harnesses (#74), the python-snap7 3.5.0 review (#75), the
required Windows CI job (#77), reports, the corpus provenance and the package version.
See [the release notes](../docs/releases/0.4.0.md).

## Corpus

Conformance corpus 1.1.2 was introduced by #76 to record the new toolchain and has not
been tagged or published; the latest published corpus is 1.1.1. This change therefore
keeps 1.1.2 and only sets its `lean_s7_version` to 0.4.0, so the first published 1.1.2
records both the toolchain and this version. It stays a provenance-only patch: the eight
corpus files are byte-identical to 1.1.0 and 1.1.1.

## Local validation of the candidate (Windows 11, Lean 4.37.0-rc1)

Run on the candidate working tree (base `cc5f3bf` plus the version, notes and corpus
provenance edits in this change), with Python 3.13 virtual environments for each pinned
python-snap7 version:

- `lake clean`, then a build of all seven targets (`lean-s7`, `lean-s7-tests`,
  `lean-s7-conformance`, `lean-s7-fuzz`, `lean-s7-axioms`, `lean-s7-cli`,
  `lean-s7-decode`): 286 jobs, no warnings.
- `lake exe lean-s7-tests` passes, including the real-device and real-controller
  vectors. `lake exe lean-s7-axioms`: 1,843 theorems, 50 documented theorem names
  resolved, 0 failures.
- All eight corpora reproduce exactly; the corpus manifest check, the package
  verification and the archive reproducibility check pass
  (`lean-s7-conformance-v1-1.1.2.tar.gz`, 32,432 bytes). `corpus_package.py --write`
  changes only `lean_s7_version` in `MANIFEST.json`.
- The full pinned emulator, fault and peer integration suite (`integration/run.py`,
  python-snap7 3.0.0) passes on Windows, including the import-boundary guard for six
  public/executable roots and the external Lake package smoke test. The resource-stress
  and scalability steps are skipped on Windows (no process metrics).
- The CLI smoke test passes. The python-snap7 consumer runs against 3.0.0 (580 cases:
  95 agree, 296 gap, 52 ambiguity, 137 disagree) and 3.5.0 (419 agree, 85 gap, 14
  ambiguity, 62 disagree) and matches the recorded baselines.
- Ruff 0.16.8 (the version CI pins) lint and format pass on `integration/`.
- The official native Snap7 endpoint cross-tests pass at PDU 240 and 480 (revision
  `30f37da`, built locally with Visual Studio; library SHA-256 `fabf2923…`); the native
  client's request golden vectors (60) and chunk sequences (14) match.
- The optional real-capture replay: 351 of 351 lean-s7 checks agree on six public
  captures.
- The optional differential fuzzer (`integration/python_snap7_fuzz.py`, python-snap7
  3.5.0, seed 1, 3,473 inputs) reports no accepted-but-different values.

Not run: the optional Wireshark corpus comparison (`integration/wireshark_corpus.py`),
because `tshark` 4.6.x is not installed on this machine; no wire format changed since
0.3.0. The resource soak needs Linux or macOS and runs in CI on the tag.

## CI evidence

Every change merged since 0.3.0 (#74–#81) passed CI on its own branch before merging.
That is not evidence for the tagged revision. The exact-revision evidence (CI on the
merge commit of `main` and on the tag, Linux, macOS and Windows, and the resource soak
on the tag, Linux and macOS) is recorded when the release is published, in the release
attachment `validation-0.4.0.json`.

## Not covered

No controller-qualified profile: the four S7-1200/1500 controllers in
[the 2026-11-28 report](real-controllers-2026-11-28.md) and the replayed captures cover
only the services and conversations they contain, and S7-300/400 hardware is still
needed for block upload (#24) and counter/timer chunking (#53). No counter/timer
addressing beyond one request (gate H1), no hard native cancellation (the Lean runtime
offers no send-cancel or force-close primitive), no multi-fragment upload evidence, no
full IO/scheduler equivalence proof, and the native Snap7 and python-snap7 dependencies
remain test-only. The pinned toolchain is a Lean release candidate.
