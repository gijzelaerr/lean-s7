# ruff: noqa: BLE001  (any python-snap7 exception, whatever its type, counts as no reply)
"""Differential fuzzing of the Lean server job model against python-snap7's ``snap7.server``.

Random sets of registered areas (DBs, merkers, inputs, counters, timers, some read-only) are
given conversations of setup-communication, read-var and write-var jobs, one item or several,
of every word length and bit addresses included, built with python-snap7's own request builders
or by hand for multi-item writes, some mutated (byte replacement, insertion, deletion,
truncation). Each PDU goes to ``Server._process_request`` and to the Lean oracle
(``s7-lean-decode``, kind ``serverjob``) with the same areas; the reply (or its absence) and
the areas afterwards must be the same. Jobs the oracle calls outside the model (USER_DATA, PLC
control, upload and download) are counted and skipped. Optional, local, not run in CI.

    lake build s7-lean-decode
    python integration/server_fuzz.py [--seed 1] [--count 400] [--examples 3]
"""

from __future__ import annotations

import argparse
import logging
import random
import struct
import subprocess
import sys
from collections import Counter, defaultdict
from pathlib import Path

from snap7.datatypes import S7Area, S7WordLen
from snap7.s7protocol import S7Protocol
from snap7.server import Server

ROOT = Path(__file__).resolve().parent.parent
DECODER = ROOT / ".lake" / "build" / "bin" / "s7-lean-decode"
AREAS = [S7Area.DB, S7Area.DB, S7Area.MK, S7Area.PE, S7Area.PA, S7Area.CT, S7Area.TM]
WORD_LENS = list(S7WordLen)


def _areas(rng: random.Random) -> list[tuple[int, int, bool, bytes]]:
    keys = set()
    areas = []
    for _ in range(rng.randint(1, 4)):
        area = rng.choice(AREAS)
        index = rng.choice([0, 1, 2]) if area == S7Area.DB else 0
        if (area, index) in keys:
            continue
        keys.add((area, index))
        data = bytes(rng.randrange(256) for _ in range(rng.choice([0, 1, 8, 32, 100])))
        areas.append((int(area), index, rng.random() < 0.2, data))
    return areas


def _show(areas: list[tuple[int, int, bool, bytes]]) -> str:
    return (
        ",".join(f"{c}.{i}.{1 if ro else 0}.{d.hex() or '-'}" for c, i, ro, d in areas)
        or "-"
    )


def _spec(
    rng: random.Random, areas: list[tuple[int, int, bool, bytes]]
) -> tuple[int, int, int, int, int]:
    """area code, db, start, word length, count."""
    if areas and rng.random() < 0.85:
        code, index, _, data = rng.choice(areas)
    else:
        code, index, data = rng.choice([0x84, 0x83, 0x1C, 0x05]), rng.randrange(3), b""
    word_len = rng.choice(WORD_LENS)
    start = rng.randrange(len(data) + 3)
    count = rng.choice([0, 1, 1, 2, 3, 4, 10])
    return code, index, start, int(word_len), count


def _address(word_len: int, start: int, bit: int) -> int:
    if word_len == S7WordLen.BIT:
        return start * 8 + bit
    if word_len in (
        S7WordLen.COUNTER,
        S7WordLen.TIMER,
        S7WordLen.COUNTER_200,
        S7WordLen.TIMER_200,
    ):
        return start
    return start * 8


def _raw_spec(code: int, index: int, address: int, word_len: int, count: int) -> bytes:
    return struct.pack(
        ">BBBBHHB", 0x12, 0x0A, 0x10, word_len, count, index, code
    ) + address.to_bytes(3, "big")


def job(
    rng: random.Random, areas: list[tuple[int, int, bool, bytes]], protocol: S7Protocol
) -> bytes:
    kind = rng.randrange(10)
    if kind == 0:
        return protocol.build_setup_communication_request(
            pdu_length=rng.choice([240, 480, 960, 100])
        )
    if kind <= 3:
        code, index, start, word_len, count = _spec(rng, areas)
        bit = rng.randrange(8)
        params = struct.pack(">BB", 0x04, 1) + _raw_spec(
            code, index, _address(word_len, start, bit), word_len, count
        )
        return (
            struct.pack(
                ">BBHHHH", 0x32, 1, 0, protocol._next_sequence(), len(params), 0
            )
            + params
        )
    if kind <= 5:
        code, index, start, word_len, _ = _spec(rng, areas)
        bit = rng.randrange(8)
        value = bytes(rng.randrange(256) for _ in range(rng.choice([0, 1, 2, 4, 5])))
        ts = rng.choice([0x03, 0x04, 0x04, 0x09, 0x05])
        length = len(value) if ts in (0x03, 0x07, 0x09) else len(value) * 8
        params = struct.pack(">BB", 0x05, 1) + _raw_spec(
            code, index, _address(word_len, start, bit), word_len, len(value)
        )
        data = struct.pack(">BBH", 0, ts, length) + value
        return (
            struct.pack(
                ">BBHHHH", 0x32, 1, 0, protocol._next_sequence(), len(params), len(data)
            )
            + params
            + data
        )
    if kind <= 7:
        n = rng.randint(2, 4)
        specs = [_spec(rng, areas) for _ in range(n)]
        params = struct.pack(">BB", 0x04, n) + b"".join(
            _raw_spec(c, i, _address(w, s, rng.randrange(8)), w, k)
            for c, i, s, w, k in specs
        )
        return (
            struct.pack(
                ">BBHHHH", 0x32, 1, 0, protocol._next_sequence(), len(params), 0
            )
            + params
        )
    if kind == 8:
        n = rng.randint(2, 4)
        params = struct.pack(">BB", 0x05, n)
        data = b""
        for i in range(n):
            code, index, start, word_len, _ = _spec(rng, areas)
            value = bytes(rng.randrange(256) for _ in range(rng.choice([0, 1, 2, 3])))
            ts = rng.choice([0x03, 0x04, 0x09])
            params += _raw_spec(
                code,
                index,
                _address(word_len, start, rng.randrange(8)),
                word_len,
                len(value),
            )
            data += (
                struct.pack(">BBH", 0, ts, len(value) if ts != 0x04 else len(value) * 8)
                + value
            )
            if i < n - 1 and len(value) % 2:
                data += b"\x00"
        return (
            struct.pack(
                ">BBHHHH", 0x32, 1, 0, protocol._next_sequence(), len(params), len(data)
            )
            + params
            + data
        )
    function = rng.choice([0x1B, 0x1C, 0x00, 0x42, 0xF0])
    params = bytes([function]) + bytes(
        rng.randrange(256) for _ in range(rng.choice([0, 1, 5]))
    )
    return (
        struct.pack(">BBHHHH", 0x32, 1, 0, protocol._next_sequence(), len(params), 0)
        + params
    )


def mutate(pdu: bytes, rng: random.Random) -> bytes:
    data = bytearray(pdu)
    op = rng.randrange(5)
    position = rng.randrange(len(data) + 1)
    if op == 0 and data:
        data[min(position, len(data) - 1)] = rng.randrange(256)
    elif op == 1:
        data.insert(position, rng.randrange(256))
    elif op == 2 and data:
        del data[min(position, len(data) - 1)]
    elif op == 3:
        del data[position:]
    elif len(data) > 13:
        data[rng.choice([1, 7, 9, 11, 13])] = rng.randrange(256)
    return bytes(data)


def python_job(
    areas: list[tuple[int, int, bool, bytes]], pdu: bytes
) -> tuple[str, list[tuple[int, int, bool, bytes]]]:
    server = Server(log=False)
    for code, index, read_only, data in areas:
        key = (S7Area(code), index)
        server.memory_areas[key] = bytearray(data)
        server.area_locks[key] = __import__("threading").Lock()
        if read_only:
            server._read_only_areas.add(key)
    try:
        reply = server._process_request(pdu, ("127.0.0.1", 1))
    except Exception:
        reply = None
    after = [
        (c, i, ro, bytes(server.memory_areas[(S7Area(c), i)])) for c, i, ro, _ in areas
    ]
    if reply is None:
        return f"accept silent {_show(after)}", after
    return f"accept reply {reply.hex() or '-'} {_show(after)}", after


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--count", type=int, default=400)
    parser.add_argument("--examples", type=int, default=3)
    args = parser.parse_args()
    logging.disable(logging.CRITICAL)
    rng = random.Random(args.seed)

    lines: list[str] = []
    expected: list[str] = []
    for _ in range(args.count):
        areas = _areas(rng)
        protocol = S7Protocol()
        protocol.sequence = rng.randrange(0x10000)
        for _ in range(rng.randint(1, 6)):
            pdu = job(rng, areas, protocol)
            if rng.random() < 0.3:
                pdu = mutate(pdu, rng)
            lines.append(f"serverjob {_show(areas)} {pdu.hex() or '-'}")
            answer, areas = python_job(areas, pdu)
            expected.append(answer)

    answers = subprocess.run(
        [str(DECODER)],
        input="".join(f"{line}\n" for line in lines),
        capture_output=True,
        text=True,
        check=True,
    ).stdout.splitlines()
    if len(answers) != len(lines):
        print(f"oracle answered {len(answers)} of {len(lines)} lines", file=sys.stderr)
        return 2

    counts: Counter[str] = Counter()
    examples: defaultdict[str, list[str]] = defaultdict(list)
    for line, python, lean in zip(lines, expected, answers):
        if lean == "accept unsupported":
            group = "skipped (outside the model)"
        elif python == lean:
            group = f"equal ({python.split()[1]})"
        else:
            group = "different"
        counts[group] += 1
        examples[group].append(f"{line}: lean {lean} | python {python}")

    print(f"{len(lines)} jobs, seed {args.seed}")
    for group, count in sorted(counts.items()):
        print(f"  {group:24} {count}")
        if group == "different":
            for example in sorted(examples[group], key=len)[: args.examples]:
                print(f"      {example}")
    return 1 if counts["different"] else 0


if __name__ == "__main__":
    raise SystemExit(main())
