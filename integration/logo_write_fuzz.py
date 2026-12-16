# ruff: noqa: BLE001  (any python-snap7 exception, whatever its type, counts as a rejection)
"""Differential fuzzing of the Lean LOGO! write model against python-snap7's ``Logo.write()``.

Random VM addresses (bit, byte, word, double word) and values in and around each kind's range
are written by the Lean oracle (``s7-lean-decode``, kind ``logowrite``) and by python-snap7's
own ``Logo.write()``, with ``read_area`` answering a random current byte and ``write_area``
recording the DB 1 offset and bytes it was given. The offset and bytes are compared:

* ``both-reject`` / ``both-accept-equal``  agreement;
* anything else is a disagreement to explain.

Needs python-snap7 with gijzelaerr/python-snap7#1038 (unreleased after 3.8.0); point
``PYTHONPATH`` at a python-snap7 checkout to use one. Optional, local, not run in CI.

    lake build s7-lean-decode
    python integration/logo_write_fuzz.py [--seed 1] [--count 5000] [--examples 3]
"""

from __future__ import annotations

import argparse
import random
import subprocess
import sys
from collections import Counter, defaultdict
from pathlib import Path

from snap7.logo import Logo

ROOT = Path(__file__).resolve().parent.parent
DECODER = ROOT / ".lake" / "build" / "bin" / "s7-lean-decode"

EDGES = [
    0,
    1,
    -1,
    2,
    127,
    128,
    255,
    256,
    -128,
    -129,
    32767,
    32768,
    -32768,
    -32769,
    65535,
    65536,
]
EDGES += [2**31 - 1, 2**31, -(2**31), -(2**31) - 1, 2**32, 10**12, -(10**12)]


def address(rng: random.Random) -> str:
    kind = rng.choice(["bit", "byte", "word", "dword"])
    byte = rng.choice([0, 1, 10, 850, rng.randrange(10000)])
    if kind == "bit":
        return f"V{byte}.{rng.randrange(8)}"
    return {"byte": "V", "word": "VW", "dword": "VD"}[kind] + str(byte)


def value(rng: random.Random) -> int:
    if rng.random() < 0.4:
        return rng.choice(EDGES)
    return rng.randrange(-(2**33), 2**33) >> rng.randrange(34)


def python_verdict(addr: str, val: int, current: int) -> str:
    written: list[tuple[int, bytes]] = []

    def read_area(area: object, db: int, start: int, size: int) -> bytearray:
        assert db == 1 and size == 1
        return bytearray([current])

    def write_area(area: object, db: int, start: int, data: bytearray) -> None:
        assert db == 1
        written.append((start, bytes(data)))

    logo = Logo.__new__(Logo)
    logo.read_area = read_area  # type: ignore[method-assign]
    logo.write_area = write_area  # type: ignore[method-assign]
    try:
        logo.write(addr, val)
    except Exception:
        return "reject"
    (offset, data) = written[0]
    return f"accept {offset} {data.hex()}"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--count", type=int, default=5000)
    parser.add_argument("--examples", type=int, default=3)
    args = parser.parse_args()
    rng = random.Random(args.seed)
    cases = [(address(rng), value(rng), rng.randrange(256)) for _ in range(args.count)]
    request = "".join(
        f"logowrite {a.encode().hex()} {v} {c:02x}\n" for a, v, c in cases
    )
    answers = subprocess.run(
        [str(DECODER)], input=request, capture_output=True, text=True, check=True
    ).stdout.splitlines()
    if len(answers) != len(cases):
        print(f"oracle answered {len(answers)} of {len(cases)} lines", file=sys.stderr)
        return 2
    counts: Counter[str] = Counter()
    examples: defaultdict[str, list[str]] = defaultdict(list)
    for (addr, val, current), lean in zip(cases, answers):
        python = python_verdict(addr, val, current)
        if lean == python:
            group = "both-reject" if lean == "reject" else "both-accept-equal"
        elif lean == "reject":
            group = "lean-rejects"
        elif python == "reject":
            group = "python-rejects"
        else:
            group = "accept-different"
        counts[group] += 1
        examples[group].append(
            f"{addr} {val} current {current:02x}: lean {lean} | python {python}"
        )
    print(f"{len(cases)} writes, seed {args.seed}")
    for group, count in sorted(counts.items()):
        print(f"  {group:20} {count}")
        if group not in ("both-reject", "both-accept-equal"):
            for line in examples[group][: args.examples]:
                print(f"      {line}")
    return 0 if set(counts) <= {"both-reject", "both-accept-equal"} else 1


if __name__ == "__main__":
    raise SystemExit(main())
