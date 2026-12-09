# python-snap7 3.8.0 against the conformance corpus — 2026-12-09

Differential evidence from `python integration/python_snap7_consumer.py` against the
released python-snap7 3.8.0, with the adapter of [the 3.4.0 report](python-snap7-3.4.0-2026-11-08.md)
unchanged. The reviewed result is `integration/python_snap7_baseline-3.8.0.json`. Versions
3.6.0 and 3.7.0 were not reviewed separately.

| Result | 3.5.0 | 3.8.0 |
| --- | ---: | ---: |
| agree | 429 | 429 |
| gap | 85 | 85 |
| ambiguity | 14 | 14 |
| disagree | 62 | 62 |

## What 3.6.0 to 3.8.0 change

No case changes status, and no recorded detail changes: the 3.8.0 baseline is identical to
the 3.5.0 one, byte for byte. The 62 disagreements and 14 ambiguities are the cases
[the 3.3.1 report](python-snap7-3.3.1-2026-11-02.md) classifies, with the same
classification.

The changes since 3.5.0 touch behaviour that no corpus case exercises through the
consumer's adapter:

- request-side checks: 24-bit addresses refused before sending (gijzelaerr/python-snap7#1017),
  bit indexes outside 0–7 refused (gijzelaerr/python-snap7#1018), and counter, timer and
  `WordLen` handling in `read_multi_vars` and `write_multi_vars`
  (gijzelaerr/python-snap7#1019–#1021);
- client behaviour without new decoders: the `as_*` methods now contact the PLC
  (gijzelaerr/python-snap7#1014, #1015), the asynchronous send is bounded
  (gijzelaerr/python-snap7#1025), `disconnect()` no longer sends a COTP disconnect request
  (gijzelaerr/python-snap7#972, #987), and timeouts and partial frames are handled
  (gijzelaerr/python-snap7#1000, #1011);
- value getters and setters (gijzelaerr/python-snap7#1002, #1004–#1009) and SZL decoders
  for `get_cp_info()` and `get_protection()` (gijzelaerr/python-snap7#1010), none of which
  the adapter calls;
- server and U-SEND/U-RECV changes (gijzelaerr/python-snap7#992, #994, #998).

python-snap7's own `tests/test_lean_properties.py` (gijzelaerr/python-snap7#1016) now checks
chunk planning and the getters and setters against properties proved here, which covers
part of what this consumer does not.

The clock bug in the 3.3.1 report (an invalid last millisecond digit decoded as a plausible
time) has been fixed since 3.4.0 (gijzelaerr/python-snap7#966): `parse_get_clock_response`
rejects a ones digit above 9. The
six `clock-millisecond-low-bcd-10..15` cases stay recorded as ambiguity, with the adapter's
out-of-date detail, because the adapter is unchanged.

## Checks

All run on Windows with python-snap7 3.8.0 and lean-s7 at `4f83b6a`:

- **`python integration/python_snap7_consumer.py`:** 590 cases, matching the new baseline.
- **`python integration/python_snap7_fuzz.py`:** no accepted-but-different values.
- **`python integration/real_captures.py`:** exits 0. python-snap7 reports the same five
  block-info request notes as with 3.5.0.

CI and the local check list move to 3.8.0. It needs Python 3.11 or newer; the CI step runs
on Python 3.13.
