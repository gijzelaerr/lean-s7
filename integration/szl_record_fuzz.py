# ruff: noqa: BLE001  (any python-snap7 exception, whatever its type, counts as a raise)
"""Differential fuzzing of the Lean model of python-snap7's typed SZL getters.

SZL payloads, as python-snap7's ``read_szl()`` returns them (``LENTHDR``, ``N_DR``, then the
records), are built for SZL 0x001C, 0x0011 (S7-1200/1500 indexed records and S7-300 text),
0x0131, 0x0232 and 0x0424, and mutated deterministically (byte replacement, insertion,
deletion, truncation and header changes). The Lean oracle (``s7-lean-decode``, kind
``szlrecord``) and python-snap7's ``parse_cpu_info_szl``, ``parse_cpu_state_szl``,
``parse_cp_info_szl``, ``parse_order_code_szl`` and ``parse_protection_szl`` read each payload
with every getter; the line must be equal. Optional, local, not run in CI.

    lake build s7-lean-decode
    python integration/szl_record_fuzz.py [--seed 1] [--per-seed 300] [--examples 3]
"""

from __future__ import annotations

import argparse
import random
import struct
import subprocess
import sys
from pathlib import Path

from snap7.szl import (
    parse_cp_info_szl,
    parse_cpu_info_szl,
    parse_cpu_state_szl,
    parse_order_code_szl,
    parse_protection_szl,
)
from snap7.type import S7SZL

ROOT = Path(__file__).resolve().parent.parent
DECODER = ROOT / ".lake" / "build" / "bin" / "s7-lean-decode"


def text(rng: random.Random, width: int) -> bytes:
    alphabet = b"ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789 -/_."
    value = bytes(rng.choice(alphabet) for _ in range(rng.randrange(width + 1)))
    pad = rng.choice([b"\x00", b" ", b"\x00", b"\x00 "])
    return (value + pad * width)[:width]


def header(length: int, count: int) -> bytes:
    return struct.pack(">HH", length, count)


def cpu_info(rng: random.Random) -> bytes:
    data = bytearray(210)
    for offset, width in ((6, 24), (40, 24), (108, 26), (142, 24), (176, 32)):
        data[offset : offset + width] = text(rng, width)
    return bytes(data[: rng.choice([210, 210, 208, 207, 166, 64, 30, 12])])


def order_record(rng: random.Random, length: int) -> bytes:
    index = rng.choice(
        [0x0001, 0x0001, 0x0002, 0x0006, 0x0007, 0x0007, 0x0081, rng.randrange(65536)]
    )
    body = bytearray(struct.pack(">H", index) + text(rng, 20))
    body.extend(
        rng.randrange(256) if rng.random() < 0.5 else 0
        for _ in range(length - len(body))
    )
    return bytes(body[:length])


def order_code(rng: random.Random) -> bytes:
    if rng.random() < 0.3:
        stream = (
            b"CPU 315-2 PN/DP "
            + b"6ES7 315-2EH14-0AB0 "
            + bytes([0, 3, 2, 4])
            + b" more text"
        )
        stream = stream[rng.randrange(8) :]
        length = rng.choice([28, 22, 30])
        count = max(1, (len(stream) + length - 1) // length)
        return (
            header(length, count) + (stream + bytes(length * count))[: length * count]
        )
    length = rng.choice([28, 28, 26, 22, 30, 21])
    count = rng.randint(1, 4)
    return header(length, count) + b"".join(
        order_record(rng, length) for _ in range(count)
    )


def cp_info(rng: random.Random) -> bytes:
    record = struct.pack(
        ">HHHII",
        1,
        rng.randrange(65536),
        rng.randrange(65536),
        rng.randrange(2**32),
        rng.randrange(2**32),
    )
    return header(40, 1) + (record + bytes(40))[:40]


def protection(rng: random.Random) -> bytes:
    fields = [
        rng.randrange(65536) if rng.random() < 0.5 else rng.randrange(4)
        for _ in range(5)
    ]
    return header(12, 1) + struct.pack(">HHHHHH", 4, *fields)


def cpu_state(rng: random.Random) -> bytes:
    mode = rng.choice(
        [0x00, 0x08, 0x04, 0x48, 0x84, 0x03, 0x18, 0x0A, 0x0D, rng.randrange(256)]
    )
    return (
        header(20, 1)
        + struct.pack(">HBB", rng.choice([0x4302, 0x4304, 0]), 0xFF, mode)
        + bytes(16)
    )


def mutate(data: bytes, rng: random.Random) -> bytes:
    out = bytearray(data)
    for _ in range(rng.randint(1, 3)):
        choice = rng.randrange(6)
        if choice == 0 and out:
            out[rng.randrange(len(out))] = rng.randrange(256)
        elif choice == 1:
            out.insert(rng.randrange(len(out) + 1), rng.randrange(256))
        elif choice == 2 and out:
            del out[rng.randrange(len(out))]
        elif choice == 3:
            out = out[: rng.randrange(len(out) + 1)]
        elif choice == 4 and len(out) >= 4:
            out[0:4] = header(
                rng.choice([0, 21, 22, 26, 28, rng.randrange(65536)]),
                rng.choice([0, 1, 2, 3, rng.randrange(65536)]),
            )
        elif choice == 5 and out:
            out[rng.randrange(len(out))] = 0
    return bytes(out)


def szl_of(payload: bytes) -> S7SZL:
    szl = S7SZL()
    szl.Header.LengthDR = len(payload)
    for index, byte in enumerate(payload):
        szl.Data[index] = byte
    return szl


def hexed(value: bytes) -> str:
    return value.hex() or "-"


def python_line(payload: bytes) -> str:
    szl = szl_of(payload)
    c = parse_cpu_info_szl(szl)
    try:
        state = {
            "S7CpuStatusRun": "run",
            "S7CpuStatusStop": "stop",
            "S7CpuStatusUnknown": "unknown",
        }[parse_cpu_state_szl(szl)]
    except Exception:
        state = "raise"
    cp = parse_cp_info_szl(szl)
    o = parse_order_code_szl(szl)
    p = parse_protection_szl(szl)
    return " ".join(
        [
            "accept",
            ":".join(
                hexed(v)
                for v in (
                    c.ModuleTypeName,
                    c.SerialNumber,
                    c.ASName,
                    c.Copyright,
                    c.ModuleName,
                )
            ),
            state,
            f"{cp.MaxPduLength}:{cp.MaxConnections}:{cp.MaxMpiRate}:{cp.MaxBusRate}",
            f"{hexed(o.OrderCode)}:{o.V1}:{o.V2}:{o.V3}",
            f"{p.sch_schal}:{p.sch_par}:{p.sch_rel}:{p.bart_sch}:{p.anl_sch}",
        ]
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--per-seed", type=int, default=300)
    parser.add_argument("--examples", type=int, default=3)
    args = parser.parse_args()
    rng = random.Random(args.seed)

    inputs: list[bytes] = []
    for build in (cpu_info, order_code, cp_info, protection, cpu_state):
        for _ in range(args.per_seed):
            seed = build(rng)
            inputs.append(seed)
            inputs.append(mutate(seed, rng))

    request = "".join(f"szlrecord {payload.hex() or '-'}\n" for payload in inputs)
    answers = subprocess.run(
        [str(DECODER)], input=request, capture_output=True, text=True, check=True
    ).stdout.splitlines()
    if len(answers) != len(inputs):
        print(f"oracle answered {len(answers)} of {len(inputs)} lines", file=sys.stderr)
        return 2

    different = [
        (payload, answer, python_line(payload))
        for payload, answer in zip(inputs, answers)
    ]
    different = [entry for entry in different if entry[1] != entry[2]]
    print(
        f"{len(inputs)} payloads, seed {args.seed}: {len(inputs) - len(different)} equal, {len(different)} different"
    )
    for payload, lean, python in different[: args.examples]:
        print(f"  {payload.hex()}\n    lean   {lean}\n    python {python}")
    return 1 if different else 0


if __name__ == "__main__":
    raise SystemExit(main())
