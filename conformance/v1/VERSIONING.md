# Conformance corpus versioning

The corpus has two version numbers.

- **Directory/schema generation (`v1`)**: every file carries `schema_version: 1`.
  This changes only with a breaking change, which starts a new `conformance/v2/`
  directory. `v1` stays published and consumable.
- **Corpus release (`MAJOR.MINOR.PATCH`, currently recorded as `corpus_version` in
  [`MANIFEST.json`](MANIFEST.json))**: the release consumers pin to. `MAJOR` is
  always the directory generation (`1.x.y` for `v1`).

Consumers should pin to a corpus release and verify the per-file SHA-256 values in
`MANIFEST.json`, not to a git revision of this repository. The manifest also records
the generating s7-lean version and the Lean toolchain; the exact git revision is
recorded in `PROVENANCE.json` inside each release archive.

## What is a compatible change (MINOR or PATCH)

A consumer written against `1.0.0` that ignores unknown fields and unknown cases
must keep passing against every `1.x.y`.

MINOR (bump `1.N.0`):

- adding cases to an existing array, or adding a new case array to a file;
- adding a new corpus file;
- adding optional fields to a case or expectation object (for example the
  `sub_block_type` field added to block-info expectations);
- tightening a case from "unspecified" to an exact expectation that all correct
  implementations already satisfy.

PATCH (bump `1.N.P`): changes that cannot alter any consumer's verdict: README or
VERSIONING edits, new provenance fields, or regenerating files with identical content.

## What is a breaking change (new `v2`)

Any of the following requires a new `conformance/v2/` directory and
`schema_version: 2` in the files it affects:

- removing or renaming a file, case array, field or case `id`;
- changing the type, unit or encoding of a field (for example byte arrays to hex
  strings, byte offsets to element offsets);
- changing an `accept` expectation to `reject`, or the opposite, or changing an
  accepted result value;
- renaming or merging normalized error categories that consumers compare
  against.

Case `id` values are stable within a corpus generation and are never reused for a
different case. A case that was wrong is not silently corrected in place: if it
asserted behavior that is incorrect per the protocol sources, the correction is a
breaking change unless no `1.x` consumer could have depended on it, and the release
notes say which case changed and why.

## Releasing

1. Regenerate each corpus file with `lake exe s7-lean-conformance [subcommand]` (see
   `MANIFEST.json` for the exact command per file) and keep CI's byte comparison
   green.
2. Decide MINOR, PATCH or "new `v2`" using the rules above and update
   `CORPUS_VERSION` in `integration/corpus_package.py`.
3. Run `python integration/corpus_package.py --write`, review the manifest diff and
   commit it.
4. After the commit is on the default branch, build the archive and attach it with
   its checksum to a GitHub release:

   ```console
   python integration/corpus_package.py --package dist
   gh release create corpus-v1-1.0.0 dist/lean-s7-conformance-v1-1.0.0.tar.gz \
     dist/lean-s7-conformance-v1-1.0.0.tar.gz.sha256 --title "Conformance corpus 1.0.0"
   ```

The packaging script uses only the Python standard library and is not part of the
Lean client's import graph (see `integration/import_boundaries.py`). Publishing a
PyPI or npm data package is optional and not provided.

## Corrections within a generation

- **1.1.0 — block-list follow-up method.** The 48 follow-up `request_pdu` values of
  the 16 `management.json` `continuation_cases` carried method `0x11` (request) at PDU
  byte 14; they now carry `0x12`, which is what the real engineering tool sends for SZL
  follow-ups (public S7-300 captures) and what the pinned native Snap7 sends for
  list-blocks-of-type follow-ups (`opListBlocksOfType`). Initial requests, all responses,
  all `decoder_cases` and every case `id` are unchanged. By the rules above a corrected
  expectation is a breaking change; it was released as a minor version because the
  affected bytes were wrong rather than a contract consumers could correctly depend on,
  and the only known consumers are this repository's own checks. A consumer that compares
  follow-up request bytes must update to 1.1.0; one that does not compare them is
  unaffected.
- **1.2.0 — counter/timer element step.** Four `s7.json` `address_cases` were added:
  `counter-odd-111`, `timer-odd-111`, `counter-element-step-247` and
  `timer-element-step-247`. No existing case changed. A CPU 315-2 DP showed that the
  address of a counter or timer is its number, odd numbers included, and that a long read
  advances by the elements transferred
  ([report](../../reports/real-s7-300-counters-timers-2026-12-01.md)). The existing
  `counter-next-chunk-478` and `timer-next-chunk-478` cases keep their ids and bytes: they
  are still correct encodings of number 478, but 478 is not the next chunk start (the
  element step gives 247), and their ids now describe the native Snap7 byte step that the
  controller showed to be wrong. For counter and timer cases `start_bytes` is the number;
  its values are unchanged.
- **1.2.0 — refusals under another function group.** Six `foreign-group-*`
  `decoder_cases` were added to `management.json`. No existing case changed. A CPU 1215C
  at FW V4.0 refuses clock and block services under a function group other than the
  request's ([report](../../reports/real-s7-1200-v4.0-2026-12-01.md)).

- **1.5.0 — server emulator fixes.** gijzelaerr/python-snap7#1049 fixed five bugs that the
  server model had copied, and the model now follows the fix. 37 `decode.json` cases of the
  kinds `serverjob` and `serversession` keep their ids and stay accepted, but their expected
  replies changed: a USER_DATA error reply now names the request's group, subfunction and
  sequence, carries the error code in the parameter error field and answers with return
  code 0x0A; setting the clock with century 0x20 is acknowledged; a delete-block job leaves
  the CPU state as it is; and block numbers and download sizes must be ASCII digits. Like
  1.1.0, this is released as a minor version: the old replies were emulator bugs, not a
  contract a consumer could correctly depend on, and the only consumers of these two kinds
  are this repository's and python-snap7's own checks. No other file changed.
- **1.6.0 — nodeS7 text only for tags nodeS7 can name.** gijzelaerr/python-snap7#1054 makes
  `_render_nodes7` refuse a tag whose nodeS7 text would not read back as the same tag (an
  array, an FSTRING, `STRING[020]`, a type without a nodeS7 typecode), and the oracle's
  `noderender` follows it. 16 `decode.json` cases of kind `noderender` keep their ids but
  are now expected to be rejected (`noderender-002` and its truncated, extended and mutated
  variants: a PLC4X address with the unknown type `S+TRING[20]`, which python-snap7 used to
  write as `DB1,S+TRING[20]10`). Released as a minor version like 1.5.0: the old text did not
  read back, and the only consumers of this kind are this repository's and python-snap7's own
  checks. No other file changed.

## Additions

- **1.3.0 — uniform oracle cases.** New file `decode.json`: 4826 cases of 34 kinds in
  one schema, checked through the line protocol of `DecodeMain.lean` so that ports to
  other languages need no per-file consumer (README, "Oracle cases"). It is generated by
  `python integration/conformance.py generate`, not by `s7-lean-conformance`. No other
  file changed.
- **1.4.0 — the whole python-snap7 surface.** `decode.json` gains 22 kinds (diagnostic
  buffer, typed SZL records, routing, date and time values, tag values, nodeS7 rendering,
  DB specifications, LOGO! writes, USEND, the BSEND receive loop, PPI, PN-DCP discovery,
  the read optimizer and the server emulator): 11319 cases of 56 kinds. Existing cases and
  ids are unchanged. No other file changed.
