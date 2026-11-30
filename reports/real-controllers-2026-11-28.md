# lean-s7 against four physical S7-1200/1500 controllers — 2026-11-28

`lean-s7-cli` from `main` at `e86fdc1` was run against four physical Siemens controllers in a
remote lab, reached over a VPN with about 170 ms round trip. This is the first run of
lean-s7 itself against real hardware; the [earlier report](real-s7-300-captures-2026-10-07.md)
replays public captures of other tools.

| CPU | Order number | Firmware | Negotiated PDU |
| --- | --- | --- | ---: |
| CPU 1211C | 6ES7 211-1AE40-0XB0 | V4.7.4 | 240 |
| CPU 1511-1 PN | 6ES7 511-1AK01-0AB0 | V2.9.9 | 480 |
| CPU 1512SP F-1 PN | 6ES7 512-1SK01-0AB0 | V2.6.1 | 480 |
| CPU 1512SP F-1 PN | 6ES7 512-1SM03-0AB0 | V4.1.6 | 480 |

All four have PUT/GET enabled. The DBs used are non-optimized test DBs: DB1 is read-only test
data, DB2 is scratch space, and DB8 is an optimized-access DB. Every command used its own
connection with `--rack 0 --slot 1`. Requests and responses were captured. With the lab owner's
agreement, 20 of the captured PDUs are pinned as offline regression vectors in
[RealControllerTests](../LeanS7/RealControllerTests.lean): the setup exchange, the order-code
replies of all four CPUs, the CPU-state replies, the refused protection and clock requests, and
a DB read and write with their refusals. PDUs that carry a serial number or a station name are
left out.

This is hardware evidence for the listed services on these four CPUs and firmware versions only.
It is not a hardware-qualified profile in the sense of [docs/RELEASE.md](../docs/RELEASE.md): that
needs counter/timer addressing validated (gate H1 stays open) and the repository owner's approval.
It says nothing about S7-300/400, other firmware, or the services the CPUs refused.

## Result

| Command | 1211C V4.7 | 1511 V2.9 | 1512SP V2.6 | 1512SP V4.1 |
| --- | --- | --- | --- | --- |
| connect with the default `--slot 2` | TCP reset | TCP reset | TCP reset | TCP reset |
| `state` | `running` | `running` | `running` | `running` |
| `info`: order code | ok | wrong version¹ | wrong version¹ | wrong version¹ |
| `info`: CPU info (SZL 0x001C) | refused, 0xD401 | ok | ok | ok |
| `info`: CP info (SZL 0x0131) | not reached | all zero | all zero | all zero |
| `info`: protection (SZL 0x0232) | not reached | refused, 0xD401 | refused, 0xD401 | refused, 0xD401 |
| `clock`, `blocks list`, `blocks info db 1` | refused, 0x8104 | refused, 0x8104 | refused, 0x8104 | refused, 0x8104 |
| `read db 1 0 37`, `read m/i/q` | correct | correct | correct | correct |
| typed reads (`real`, `i32`, `bit:0`) | correct | correct | correct | correct |
| `read m 0 2000` (several requests) | ok | ok | ok | ok |
| `read db 8` (optimized), `read db 1 0 2000` (past the end) | item code 5 | item code 5 | item code 5 | item code 5 |
| `--allow-write write db 2` with `i16`, `i32`, hex | acknowledged, read back correctly | same | same | same |
| write past the DB end | item code 5 | item code 5 | item code 5 | item code 5 |
| restore DB2 from the saved bytes | byte for byte | byte for byte | byte for byte | byte for byte |

¹ `getOrderCode` took the version from the last record of SZL 0x0011, which on an S7-1500 is
the boot loader (index 0x0081), not the firmware (index 0x0007): it reported V2.2.1, V2.2.1 and
V4.2.3. The S7-1200 sends no boot-loader record, so its version was right. Issue #78; fixed in
the same change as this report, with the CPU 1511's five records as a test vector in
[AdvancedDecoderAssuranceTests](../LeanS7/AdvancedDecoderAssuranceTests.lean). With the fix,
`info` reports V2.9.9, V2.6.1 and V4.1.6.

`info` stops at the first refused SZL, so the S7-1200 row never reaches CP info or protection.

## Facts the controllers establish

1. **An S7-1200/1500 CPU sits in slot 1.** With `--slot 2` all four reset the TCP connection
   right after the COTP connection request, with no COTP refusal, so lean-s7 can only report
   `connection reset by peer`.
2. **Only a few SZL lists are served.** Over classic S7 (read with python-snap7 on the same
   CPUs), the CPU 1511 answers 0x0000, 0x0011, 0x001C, 0x0074, 0x0111, 0x0131, 0x0424 and
   0x0F11; the S7-1200 answers 0x0000, 0x0011, 0x0111, 0x0424 and 0x0F11. Everything else is
   refused with 0xD401, which lean-s7 reports as a failed USER_DATA request.
3. **SZL 0x0131 index 1 is answered with an all-zero record** on the S7-1500s. lean-s7 decodes
   it as zero PDU length, connections and rates; the CPU, not the decoder, sends zeros.
4. **Clock, block list and block info are not served** (0x8104, function not available). Block
   upload and download (issue #24) can't be tested on these CPUs.
5. **Counters and timers are refused** by the CPU 1511, even C0 and T0, with item code 5 (invalid address), so
   counter/timer index semantics (issue #53) still need an S7-300/400.
6. **Out-of-range and optimized-DB access fail per item with code 5**, for reads and writes
   (the write to the optimized DB, and a `u8` write to DB2, were tried on the CPU 1511 only);
   lean-s7 reports these as item failures and does not treat them as transport errors.
7. **Acknowledged writes took effect.** Each write was read back with a new connection, and
   restoring the saved 37 bytes made DB2 identical to its state before the test.

## Not covered

S7-300/400 controllers; counter/timer indexing; clock reads and writes; block transfer and
delete; CPU start/stop over classic S7; password sessions; protection levels other than "no
protection"; PDU sizes other than 240 and 480; and any service the CPUs refused.
