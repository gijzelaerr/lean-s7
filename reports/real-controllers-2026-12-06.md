# A CPU 315-2 DP and a CPU 1512SP F-1 PN at FW V1.8 — 2026-12-06

On 2026-12-06 `lean-s7-cli` from `main` (3639fae) ran its read-only commands against two
controllers in the same remote lab as the [2026-12-01 run](real-s7-1200-v4.0-2026-12-01.md),
with python-snap7 (`master` of that day) as the reference on the same CPUs. The S7 traffic
was captured.

| CPU | Order number | Firmware | Rack/slot | Negotiated PDU |
| --- | --- | --- | --- | ---: |
| CPU 315-2 DP | 6ES7 315-2AG10-0AB0 | V2.0.8 | 0/2 | 240 |
| CPU 1512SP F-1 PN | 6ES7 512-1SK01-0AB0 | V1.8.4 | 0/1 | — |

This is evidence for the listed services on these two CPUs and firmware versions only. It
does not qualify a profile in the sense of [docs/RELEASE.md](../docs/RELEASE.md). Nothing was
written.

## CPU 315-2 DP

| Command | lean-s7 | python-snap7 |
| --- | --- | --- |
| `state` | running | running |
| `clock` | read | read |
| `blocks list` | OB 1, DB 11, SDB 9, FC 2, SFC 63, FB 0, SFB 11 | — |
| `blocks info db 90` | sub block type 0x0A, language 5, MC7 size 46, load size 150 | — |
| `read db 90 0 16` | `02000000ffffffff3f00000061001407` | the same bytes |
| `read db 90 0 --as i16`, `read db 90 4 --as real` | 512; NaN (`ffffffff`) | — |
| `read m 0 16` | `491200000000000000005f0001000000` | the same bytes |
| `read i 0 4`, `read q 0 4` | zeros | — |
| `read m 0 1000` (several requests at PDU 240) | 1000 bytes | 1000 bytes |
| `read c 0 4`, `read t 0 4` | C0–C3 = 0, 1, 2, 3; T1–T3 = 990, 1990, 2990 ms | — |
| order code | 6ES7 315-2AG10-0AB0, V2.0.8 | the same |
| CPU information (SZL 0x001C) | refused, 0xD401 | refused, 0xD401 |
| CP information, protection | not read (see below) | CP: PDU 240, 16 connections, 187500 baud MPI and bus; protection read |

`info` stopped after the refused CPU information: lean-s7 closes its session after a refused
SZL read, by design (`NativeInteropTests`: "Each rejection closes the session"), and the CLI
read the remaining parts over the same, now closed, client. The CLI now prints each part on
its own and opens a new connection after a refusal. That could not be tried here: after this
run the CPU stopped accepting new S7 connections from either client, while still answering
ping. The cause is not known, so CP information and protection remain unread by lean-s7 on
this CPU.

## CPU 1512SP F-1 PN, FW V1.8.4

| Command | lean-s7 | python-snap7 |
| --- | --- | --- |
| `state` | running | running |
| order code, CPU information | read (module type `CPU 1512SP F-1 PN`) | the same |
| CP information | read, every field 0 | every field 0 |
| protection | refused, 0xD401 | refused, 0xD401 |
| `clock`, `blocks list`, `blocks info db 91` | refused, 0x8104 | clock refused, 0x8104 |
| `read db 91 0 16` | `02000000ffffffff3f0000003ff00000` | the same bytes |
| `read m 0 16`, `read i 0 4`, `read q 0 4`, `read m 0 1000` | read (M changes while the program runs) | read |
| `read c 0 4`, `read t 0 4` | refused, item return code 5 | — |

With the per-part `info`, the order code, CPU and CP information printed and only the
protection part was refused. This matches the pattern of the other S7-1500s in the
[2026-11-28 report](real-controllers-2026-11-28.md): data access works, and clock, block and
counter/timer services are refused.

## STOP on a CPU 1511-1 PN, FW V2.9.9

Later the same day, with the lab's permission for RUN/STOP on this CPU, `lean-s7-cli` from
`main` (c9dace3) sent `--allow-write cpu stop` to the CPU 1511-1 PN FW V2.9.9 of the
[2026-11-28 report](real-controllers-2026-11-28.md), with PUT/GET enabled.

| Step | lean-s7 | python-snap7 |
| --- | --- | --- |
| `state` before | running | running |
| `cpu stop` / `plc_stop` | refused, error class 0x81, code 0x04 | refused, class 0x81, code 0x04 |
| `state` after | running | running |

The two STOP requests were the same on the wire: function 0x29, five reserved bytes, then
`P_PROGRAM`. The CPU never left RUN, so no hot start was sent. This S7-1500 refuses STOP
over classic S7 from either client. On 2026-11-28 the same CPU went RUN, STOP and back to RUN
over S7CommPlus with the s7commplus client; that run is not part of these reports. A refused STOP on an S7-1500 is therefore not evidence of a lean-s7 fault, and CPU
start and stop remain untested on a controller that accepts them.
