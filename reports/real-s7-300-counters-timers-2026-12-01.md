# Counters and timers on a physical S7-300 — 2026-12-01

Issue #53 asked what the S7 address of a counter or timer means and how a read that needs
several requests advances. Until now no controller had answered: the S7-1200/1500 CPUs of the
[2026-11-28 run](real-controllers-2026-11-28.md) refuse counters and timers, and the native
Snap7 client and python-snap7 disagree about the chunk step
([native-client sweep](native-client-sweep-2026-10-10.md)). This run read counters and timers
from an S7-300 in a remote lab, read-only.

## What was run

- **Client:** python-snap7 3.6.0 (`Client.ct_read`, `Client.tm_read`), not lean-s7. Requests
  and responses were captured.
- **Controller:** CPU 315-2 DP, 6ES7 315-2AG10-0AB0, firmware V2.0.8, with a CP 343-1
  Advanced-IT in the rack. Connection to rack 0, slot 2 (the CPU).
- **PDU:** 240. The client asked for 240 in one session and 480 in another; the CPU granted
  240 both times.
- **Program state:** the CPU's program loads counter `n` with C#n and starts timer `n` with
  S5T#n s for n = 0..255. The timers are retriggered every cycle, so a timer reads up to one
  10 ms step low.
- **Reads:** single-element reads `ct_read(n, 1)` and `tm_read(n, 1)` for
  n in {0, 1, 2, 3, 5, 7, 110, 111, 112, 230, 231, 232, 239, 240, 255} and for numbers
  past the configured range, and one 256-element read of each area, which python-snap7
  splits into several requests.
- **No writes.** No counter or timer was written on any controller.
- The same reads were sent to three S7-1500 CPUs with PUT/GET enabled and 301 counters and
  timers configured in the program: CPU 1512SP F-1 PN V1.8.4, CPU 1511-1 PN V2.9.9 and
  CPU 1512SP F-1 PN V3.0.3.

## Results

### Single reads on the CPU 315-2 DP

The S7 item carries word length 0x1C (counter) or 0x1D (timer), area 0x1C or 0x1D, count 1 and
the number `n` unchanged in the 24-bit address field. Each reply item has return code 0xFF,
transport size 0x09 and two data bytes. Both sessions gave the same counter words; timer
words differ by at most one 10 ms step between sessions.

| n | Address field | Counter word | Counter value | Timer word | Timer value |
| ---: | --- | --- | ---: | --- | ---: |
| 0 | 0x000000 | `0000` | 0 | `0000` | 0 ms |
| 1 | 0x000001 | `0001` | 1 | `0099` / `0100` | 990 / 1,000 ms |
| 2 | 0x000002 | `0002` | 2 | `0200` | 2,000 ms |
| 3 | 0x000003 | `0003` | 3 | `0300` / `0299` | 3,000 / 2,990 ms |
| 5 | 0x000005 | `0005` | 5 | `0499` / `0500` | 4,990 / 5,000 ms |
| 7 | 0x000007 | `0007` | 7 | `0700` / `0699` | 7,000 / 6,990 ms |
| 110 | 0x00006E | `0110` | 110 | `2110` | 110 s |
| 111 | 0x00006F | `0111` | 111 | `2111` | 111 s |
| 112 | 0x000070 | `0112` | 112 | `2112` | 112 s |
| 230–232 | 0x0000E6–E8 | `0230`–`0232` | 230–232 | `2230`–`2232` | 230–232 s |
| 239, 240 | 0x0000EF, F0 | `0239`, `0240` | 239, 240 | `2239`, `2240` | 239, 240 s |
| 255 | 0x0000FF | `0255` | 255 | `2255` | 255 s |

A counter word is the count in BCD (C#111 is `0111`). A timer word is S5TIME: three BCD digits
and the time base in bits 12–13 (`0099` is 99 × 10 ms, `2111` is 111 × 1 s).

Numbers 256, 299, 300, 301, 302, 511, 512, 1023, 1024, 2047, 2048 and 65535 were refused, for
counters and timers, with item return code 0x05 (invalid address) and no data.

### The 256-element read

python-snap7 3.6.0 sent each 256-element read as three requests:

| Request | Count | Address field | Reply data |
| ---: | ---: | --- | --- |
| 1 | 111 | 0 | 222 bytes: counters 0–110 |
| 2 | 111 | 111 | 222 bytes: counters 111–221 |
| 3 | 34 | 222 | 68 bytes: counters 222–255 |

The assembled 512 bytes decode to counters 0, 1, …, 255 in order, and the run's comparison
with the single reads found no mismatch for counters or timers; the elements on both sides of
each request boundary (105–117 and 225–235) are the expected numbers. Timers gave the same
request sequence.

### S7-1500

All three S7-1500 CPUs refused every counter and timer read, C0 and T0 included, single and
multi-request, at PDU 240 and 480, with item return code 0x05. Their S7-1500 programs have
the counters and timers, so this is a refusal of the classic S7 area, not a missing element.

## What this establishes

On this CPU 315-2 DP at firmware V2.0.8 and PDU 240, for reads:

1. **The address field of a counter or timer is its number,** not a byte offset and not a bit
   address (not `n × 8`, not `2n`). Odd numbers are addressable and return their own element.
2. **A read that spans requests advances by the elements transferred** (0, 111, 222), and the
   result is the requested elements in order. The byte step used by the native Snap7 client
   (and by lean-s7's chunk planner, although lean-s7 has rejected multi-request counter/timer
   transfers since 0.3.0) would have sent the second request of this read to address 222 and
   returned counters 222 onwards in place of 111 onwards.
3. **This CPU's range is 0..255;** an item that starts at 256 or higher is refused with code
   0x05, which a client must report as an item failure. An item that starts inside the range
   but runs past 255 is *not* refused: the CPU answers with the full length and `0000` for the
   elements that do not exist (C250 count 10 returns C250..C255 followed by four zero words;
   python-snap7 sees the same bytes). A client cannot tell those zeros from real zero
   counters, so the reply alone does not show where the range ends.

## lean-s7 on the same CPU

The `counter-timer-numbers` branch (`c323bfc`), built on Linux, run against the CPU 315-2 DP
the same day with `lean-s7-cli` (default slot 2, PDU 240):

| Command | Result |
|---|---|
| `read c 0 256` | three requests (0, 111, 222); C*n* = *n* for all 256 |
| `read t 0 256` | T*n* = *n* s for all 256, within the 10 ms retrigger margin |
| `read c 7 1`, `read c 111 1` | `C7 0007 7`, `C111 0111 111` |
| `read c 256 1` | refused, item code 5 |
| `read c 250 10` | C250..C255, then C256..C259 as `0000` (see point 3) |

## What it does not establish

- One CPU model and firmware, at PDU 240 only, read by two clients (python-snap7 and lean-s7). Other
  S7-300/400 CPUs, firmware versions and PDU sizes are not covered.
- **Writes.** No counter or timer was written. The address field of a write item is the same
  S7 item field, but no controller has acknowledged or applied a counter/timer write.
- S7-1200 and S7-1500 CPUs: the three tested refuse classic counter/timer access entirely.
- This is not a qualified profile in the sense of [docs/RELEASE.md](../docs/RELEASE.md);
  gate H1 as a whole stays open.

## What changed in lean-s7

- `MemoryRange.start` of a counter or timer range is the number, sent unchanged as the address
  (starts that were already even send the same bytes as before); the two-byte alignment rule
  is gone, and `lastWireAddress` is `start + count - 1`
  (`S7.counterTimer_wire_interval`).
- Chunked reads advance by elements in both read loops (`Client.readArea` through
  `Chunking.ReadAssembly.nextStart`, and `Client.readMulti`), following
  `MultiValidation.chunkRanges`. `MultiValidation.counterTimer_chunk_addresses` proves that the
  planned requests of a counter or timer read cover exactly the numbers `start` to
  `start + count - 1`, each once and in order, and `MultiValidation.chunkRanges_bounds` that
  every request is within the per-request maximum. Reads are no longer limited to one request.
  Not proved: that the IO loops send exactly the planned ranges. `Client.readMulti` iterates
  `chunkRanges` itself; `Client.readArea` computes the same starts through
  `Chunking.ReadAssembly.nextStart` (`nextStart_eq`); the emulator test, whose fixture holds
  distinct words, checks both.
- Writes keep the single-request limit (`MultiValidation.writeFits_single_request`); a
  single-request write accepts odd numbers, since the alignment rule was an artifact of the
  byte-offset model and the item address field is the same as for reads.
- 16 captured S7 PDUs (TPKT and COTP removed; they contain no IP addresses or serial numbers) are
  offline regression vectors in
  [RealS7300CounterTimerTests](../LeanS7/RealS7300CounterTimerTests.lean): the requests and
  replies for C7, C111, T7 and T111, the refused C256, and the three requests and replies of
  the 256-counter read. The library reproduces each captured request byte for byte and plans
  the 256-counter read as the same three requests.
- `lean-s7-cli read c|t START COUNT` prints each counter or timer with its raw word and decoded
  value. It is read-only; counters and timers cannot be written with the tool.
- The python-snap7 emulator fixture in `integration/run.py` now maps number `n` to byte `2n`
  and fills numbers from 1000 on with distinct words, so a wrong chunk step fails the
  integration test.
- Conformance corpus 1.2.0 adds four address cases (`*-odd-111`, `*-element-step-247`); the
  `*-next-chunk-478` cases keep their ids and bytes (see `conformance/v1/VERSIONING.md`).
