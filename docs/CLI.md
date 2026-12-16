# Command-line contract

This is the contract of `s7-lean-cli` ([CliMain.lean](../CliMain.lean)), written down so
that the command-line tools of ports to other languages (`s7-cli` in s7-c, s7-go,
s7-rust, s7-java, s7-dotnet and s7-node) take the same command lines and print the same
results, and one harness can drive all of them against the python-snap7 emulator. It
describes what `s7-lean-cli` does today; [cli_smoke.py](../integration/cli_smoke.py)
checks it. Where this page and `CliMain.lean` differ, the code is right and this page
is the bug.

The codecs behind the commands are checked separately, through the oracle corpus
([conformance/v1/decode.json](../conformance/v1/README.md#oracle-cases-decodejson)).

## Command line

```console
s7-lean-cli --host HOST [--port N] [--rack N] [--slot N] [--timeout-ms N] [--allow-write] COMMAND...
```

| Option | Default | Meaning |
| --- | --- | --- |
| `--host HOST` | required | IPv4 or IPv6 address, or a host name |
| `--port N` | `102` | TCP port, at most 65535 |
| `--rack N` | `0` | rack of the CPU |
| `--slot N` | `2` | slot of the CPU: 2 for S7-300/400, 1 for S7-1200/1500 |
| `--timeout-ms N` | `5000` | connect timeout and per-operation timeout, milliseconds |
| `--allow-write` | off | permit the commands that can change controller state |

Options come before the command; the first word that is not an option starts the
command. Every numeric option and argument is a nonnegative integer in decimal or with
a `0x` prefix in hexadecimal. A command is the same words in every port; no port adds
aliases for them.

With no arguments, or with `--help` or `-h` anywhere, the tool prints the usage text on
standard output and exits with 0 without connecting. The usage text itself is not part
of the contract.

## Output and exit status

- Results go to standard output, one value per line, lines ending in `\n`.
- Exit status 0 means the command completed and the controller acknowledged it.
  Any failure (bad arguments, connection, protocol or controller error) prints a line
  starting with `error: ` on standard error and exits with 1. A port may print more
  lines after it (s7-lean-cli prints a `hint:` about `--slot 1` when a connection to
  slot 2 fails).
- Standard error may carry other lines (s7-lean-cli prints a warning that it is
  experimental on every run that connects). A harness reads results only from standard
  output and the exit status, and looks at standard error only for the `error: ` line.
- Hex output is lower case without separators. Hex input (`HEXBYTES`) accepts upper and
  lower case and ignores spaces and colons inside the one argument; an odd number of
  digits or another character is an error.

## Safety rule

`write ...`, `cpu ...` and `blocks delete ...` can change controller state. Without
`--allow-write` they fail with `error: this command can change controller state; repeat
it with --allow-write` and exit 1 before any network access (the harness checks this
with port 0). This rule is the same in every port.

## Read-only commands

| Command | Standard output |
| --- | --- |
| `read db DB START SIZE` | SIZE bytes of DB number DB from byte START, as one hex line (an empty line for SIZE 0) |
| `read (i\|q\|m) START SIZE` | the same for inputs, outputs or markers |
| `read db DB START --as TYPE`, `read (i\|q\|m) START --as TYPE` | one typed value read at START (types below) |
| `read c START COUNT` | COUNT lines `C<n> <word> <value>`: counter number n = START, START+1, ..., its raw word as 4 hex digits, and the BCD counter value in decimal or `not BCD` |
| `read t START COUNT` | COUNT lines `T<n> <word> <ms> ms (<value> x <base> ms)`: the timer value in milliseconds, its 3-digit BCD value and its time base in milliseconds (10, 100, 1000 or 10000), or `T<n> <word> not BCD` |
| `state` | the CPU state; its last `.`-separated word is `running`, `stopped` or `unknown` |
| `clock` | the PLC date and time |
| `blocks list` | the block counts by type |
| `blocks info BLOCKTYPE NUMBER` | the block's metadata, one `label: value` per line (below) |
| `info` | order code, CPU, CP and protection information, one record per line group |

Counters and timers are addressed by number, odd numbers included, and a long read
advances by elements, not bytes
([report](../reports/real-s7-300-counters-timers-2026-12-01.md)). They have no `--as` form
and no write.

`TYPE` is one of:

| TYPE | Bytes read | Output |
| --- | --- | --- |
| `u8`, `i8` | 1 | decimal integer |
| `u16`, `i16` | 2 | decimal integer, big-endian |
| `u32`, `i32` | 4 | decimal integer, big-endian |
| `u64`, `i64` | 8 | decimal integer, big-endian |
| `real` | 4 | IEEE 754 single, big-endian, in decimal |
| `lreal` | 8 | IEEE 754 double, big-endian, in decimal |
| `bit:N` | 1 | `true` or `false` for bit N (0-7) of the byte at START; another N is an error |

Signed values are two's complement with a leading `-` when negative. s7-lean-cli prints
`real` and `lreal` as Lean's `Float32.toString` and `Float.toString` do (`3.141593`,
`0.000000`); a port may print another decimal form, so a harness compares them as
numbers, to six significant digits, not as text.

`BLOCKTYPE` is one of `ob db sdb fc sfc fb sfb`; another word is an error.

`blocks info` prints these lines, in this order, with integers in decimal:

```text
number: N
block type (outer byte): N
sub block type: N
language: N
flags: N
MC7 size: N
load size: N
local data size: N
SBB size: N
checksum: N
version: N
code date (raw): HEX
interface date (raw): HEX
author: TEXT
family: TEXT
name: TEXT
```

`clock`, `blocks list` and `info` print Lean `repr` records in s7-lean-cli, for example
`{ year := 2026, month := 9, day := 7, hour := 14, minute := 5, second := 59,
millisecond := 0, weekday := 1 }`. That text is not part of the contract yet: a harness
checks only the exit status and that standard output is not empty. The clock and
block-count decoders are compared through the oracle kinds `clock` and `blockcounts`
instead; the records of `info` have no oracle kind yet. `info` runs its four reads one after the other and reconnects
after a part the controller refuses (an S7-300 refuses the CPU information, an S7-1500
the protection information); it prints what it got and exits with 1 naming the refused
parts in its `error: ` line.

## Commands that need `--allow-write`

| Command | Standard output |
| --- | --- |
| `write db DB START HEXBYTES`, `write (i\|q\|m) START HEXBYTES` | `wrote N byte(s); the controller acknowledged the write` |
| `write db DB START --as TYPE VALUE`, `write (i\|q\|m) START --as TYPE VALUE` | the same; TYPE is an integer type only, VALUE a decimal integer in its range, written big-endian |
| `cpu stop` | `stop acknowledged` |
| `cpu hot-start` | `hot start acknowledged` |
| `cpu cold-start` | `cold start acknowledged` |
| `blocks delete BLOCKTYPE NUMBER` | `block deleted` |

A typed write with `real`, `lreal` or `bit:N`, or with a value out of range, is an
error before any write. `write c` and `write t` are errors (`unknown area`).

## Errors a harness checks

Each of these exits with 1 and an `error: ` line, and none of them writes anything:

- a mutating command without `--allow-write` (before connecting);
- no `--host`, an unknown command or too few arguments (the line carries the usage);
- an unknown area, `TYPE` or `BLOCKTYPE`, a `bit:N` with N above 7, a non-numeric number;
- `--port` above 65535;
- a typed write of a non-integer type or an out-of-range value;
- a connection that fails or times out, and any read or write the controller refuses.

## Not covered

Multi-variable reads and writes, SZL by id, upload, download, block insertion, compress,
copy RAM to ROM, LOGO!, Partner, PN-DCP discovery and the server have no command yet;
the library has the operations and the oracle corpus checks their codecs. When a
command is added to `CliMain.lean`, add it here and to `cli_smoke.py` in the same pull
request.
