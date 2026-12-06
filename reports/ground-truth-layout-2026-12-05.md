# Standard-access DB layouts read from real PLCs — 2026-12-05

`LeanS7.DbLayout` is checked against every leaf of the standard-access DBs of the
public [s7-ground-truth](https://github.com/gijzelaerr/s7-ground-truth) project
(`integration/db_layout_ground_truth.json`, checked by `LeanS7.DbLayoutConformance`).
Until now, only the 14 DBs of the S7-1500 set had been read from a PLC. The
16 S7-1200 FW V4.0 and S7-300 variant DBs came from the project's reference model
alone. This report records the reads of 2026-12-05 and 2026-12-06 that cover every
standard DB of the set, including the FW V1.8 variant added in s7-ground-truth #4.

## Method

The project's `check.py` ran read-only against six test PLCs, each loaded with the
ground-truth blocks for its CPU family. It reads every leaf with python-snap7 at the
absolute byte and bit offset that `expected_values.json` gives, over PUT/GET, and
compares the value with the expected start value. Where s7commplus can connect, it
also browses the DBs and compares the offsets the PLC reports with the expected ones.

- **Offsets browsed** (s7commplus) are a direct check of each leaf's byte and bit.
  For array elements, s7commplus derives the offset from the array's base and
  element size, as the browse result does not list elements.
- **Values read at the expected offset** (python-snap7 alone) confirm a leaf's
  position only as far as its expected bytes differ from what is around it. A
  misplaced leaf whose value is zero could still read zero. In the S7-1200 FW V4.0
  variants, 16 of 95 leaves have all-zero expected bytes; in the S7-300 set, 42 of
  190. The other leaves hold non-zero start values (boundary values, patterns,
  text). How far each one pins its offset depends on its neighbours, which this
  report does not measure: a value repeated next to itself, for example, would also
  read correctly one element off.

## Results

| Target (PLC) | Standard DBs / leaves of the target | How | Result |
| --- | --- | --- | --- |
| S7-1500 (CPU 1511-1 PN FW V2.9, CPU 1512SP F-1 PN FW V3.0) | 14 / 287 | offsets browsed, values read | all offsets match; values match except `GT_String_Std.StrEscapes` |
| S7-1500 FW V1.8 (CPU 1512SP F-1 PN FW V1.8) | 14 / 282, incl. `GT_SysTypes_V18_Std` (17 leaves) | offsets browsed, values read | all offsets match; values match except `StrEscapes` |
| S7-1200 FW V4.1+ (CPU 1211C FW V4.5) | 11 / 241 | offsets browsed, values read | all offsets match; values match except `StrEscapes` |
| S7-1200 FW V4.0 (CPU 1215C FW V4.0) | 11 / 226, incl. the 5 `_V40_Std` variants (95 leaves) | values read | 225 of 226 match; the other is `GT_String_V40_Std.StrEscapes` |
| S7-300 (CPU 315-2 DP FW V2.0.8) | 11 / 190, all `_300` variants | values read | 190 of 190 match |

On the S7-1500 FW V1.8, the variant system-type DBs keep their original names, so
`check.py --db-name` maps them (s7-ground-truth #5). s7commplus cannot set up a session
on the CPU 1215C FW V4.0, so that PLC has value reads only.

**`StrEscapes`** is a STRING[20] whose source start value is `'It$'s $$5, A$TB'`
(`It's $5, A<tab>B`). Every S7-1200 and S7-1500 holds `It's \x05, A<tab>B`: `$$5`
became the escape `$05` somewhere between the source and the PLC. The string sits at
its expected offset: the header and the other characters match, and the browsed
offsets match. The difference is in the start value the PLC holds, not in the
layout. The S7-300 holds the expected text.

## What changes

`integration/db_layout_ground_truth.py` now marks a block `plc_confirmed` when a PLC
of one of the targets it requires was read as above, and records how in
`plc_evidence`. All 31 standard DBs (589 leaves) are PLC-confirmed. The model itself
and the checked theorems are unchanged. This is evidence about one PLC per target and
firmware, read on two days. It is not a claim about other CPUs, firmware versions or
projects.
