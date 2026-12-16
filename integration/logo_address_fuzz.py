# ruff: noqa: BLE001  (any python-snap7 exception, whatever its type, counts as a rejection)
"""Differential fuzzing of the Lean LOGO! VM address model against python-snap7's ``snap7.logo``.

Valid VM addresses are mutated deterministically (character replacement, insertion,
deletion, duplication, truncation, case changes and inserted numbers) and parsed by the
Lean oracle (``s7-lean-decode``, kind ``logo``) and by ``snap7.logo.parse_address``. For
each accepted address, random bytes of the size it reads are decoded by both: by
``Logo.decodeVm`` and by python-snap7's own ``Logo.read()``, with ``read_area`` replaced
by a function that returns those bytes and records the range it was asked for. The kind,
start, DB 1 range, rendering and value are compared:

* ``both-reject`` / ``both-accept-equal``  agreement;
* ``lean-rejects``    Lean refuses, python-snap7 accepts;
* ``python-rejects``  python-snap7 refuses, Lean accepts;
* ``accept-different`` both accept but disagree.

Any group but the first two is a disagreement to explain. Needs python-snap7 with
gijzelaerr/python-snap7#1038 (unreleased); point ``PYTHONPATH`` at a python-snap7
checkout to use one. Optional, local, not run in CI.

    lake build s7-lean-decode
    python integration/logo_address_fuzz.py [--seed 1] [--per-seed 300] [--examples 3]
"""

from __future__ import annotations

import argparse
import random
import subprocess
import sys
from collections import Counter, defaultdict
from pathlib import Path

from snap7.logo import Logo, parse_address
from snap7.type import WordLen

ROOT = Path(__file__).resolve().parent.parent
DECODER = ROOT / ".lake" / "build" / "bin" / "s7-lean-decode"

SEEDS = [
    "V0",
    "V10",
    "V850",
    "VW0",
    "VW20",
    "VD30",
    "V10.3",
    "V0.0",
    "V9999.7",
    "V0010",
    "V00.1",
    "VW1",
    "VD0",
]

ALPHABET = list("0123456789VWDvwdX._ -+\t\n") + ["٠", "٣", " ", "１"]

KINDS = {
    WordLen.Bit: "bit",
    WordLen.Byte: "byte",
    WordLen.Word: "word",
    WordLen.DWord: "dword",
}
SIZES = {"bit": 1, "byte": 1, "word": 2, "dword": 4}


def mutate(text: str, rng: random.Random) -> str:
    chars = list(text)
    for _ in range(rng.randint(1, 3)):
        op = rng.randrange(7)
        position = rng.randrange(len(chars) + 1)
        if op == 0 and chars:
            chars[min(position, len(chars) - 1)] = rng.choice(ALPHABET)
        elif op == 1:
            chars.insert(position, rng.choice(ALPHABET))
        elif op == 2 and chars:
            del chars[min(position, len(chars) - 1)]
        elif op == 3 and chars:
            index = min(position, len(chars) - 1)
            chars.insert(index, chars[index])
        elif op == 4:
            chars = chars[:position]
        elif op == 5:
            chars = list(
                "".join(chars).lower() if rng.random() < 0.5 else "".join(chars).upper()
            )
        else:
            chars.insert(position, str(rng.randrange(100000)))
    return "".join(chars)


def render(kind: str, start: int) -> str:
    """The canonical text of an address; python-snap7 has no renderer, so this is its format."""
    if kind == "bit":
        return f"V{start // 8}.{start % 8}"
    return {"byte": "V", "word": "VW", "dword": "VD"}[kind] + str(start)


def python_read(address: str, data: bytes) -> tuple[int, int, int]:
    """``Logo.read()`` with ``read_area`` answering ``data``: the value, offset and size read."""
    asked: list[tuple[int, int]] = []

    def read_area(area: object, db: int, start: int, size: int) -> bytearray:
        assert db == 1
        asked.append((start, size))
        return bytearray(data)

    logo = Logo.__new__(Logo)
    logo.read_area = read_area  # type: ignore[method-assign]
    value = logo.read(address)
    (offset, size) = asked[0]
    return value, offset, size


def python_verdict(address: str, data_for: dict[str, bytes]) -> str:
    try:
        start, wordlen = parse_address(address)
    except Exception:
        return "reject"
    kind = KINDS[wordlen]
    data = data_for[kind]
    value, offset, size = python_read(address, data)
    fields = [
        kind,
        str(start),
        str(offset),
        str(size),
        render(kind, start).encode().hex(),
        str(value),
    ]
    return "accept " + " ".join(fields)


def classify(lean: str, python: str) -> str:
    if lean == "reject" and python == "reject":
        return "both-reject"
    if lean == "reject":
        return "lean-rejects"
    if python == "reject":
        return "python-rejects"
    return "both-accept-equal" if lean == python else "accept-different"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--per-seed", type=int, default=300)
    parser.add_argument("--examples", type=int, default=3)
    args = parser.parse_args()
    rng = random.Random(args.seed)

    inputs: list[tuple[str, dict[str, bytes]]] = []
    for seed in SEEDS:
        for index in range(args.per_seed + 1):
            address = seed if index == 0 else mutate(seed, rng)
            data_for = {
                kind: bytes(rng.randrange(256) for _ in range(size))
                for kind, size in SIZES.items()
            }
            inputs.append((address, data_for))

    # The Lean oracle gets the bytes of the kind python-snap7 picks; for an address only
    # Lean accepts, the bytes of the kind Lean picks are unknown here, so it gets each
    # kind's bytes in turn and the answer for the kind it reports is kept.
    lines = []
    for address, data_for in inputs:
        for kind in SIZES:
            lines.append(
                f"logo {address.encode().hex() or '-'} {data_for[kind].hex()}\n"
            )
    answers = subprocess.run(
        [str(DECODER)], input="".join(lines), capture_output=True, text=True, check=True
    ).stdout.splitlines()
    if len(answers) != len(lines):
        print(f"oracle answered {len(answers)} of {len(lines)} lines", file=sys.stderr)
        return 2

    counts: Counter[str] = Counter()
    examples: defaultdict[str, list[str]] = defaultdict(list)
    unexplained = 0
    for index, (address, data_for) in enumerate(inputs):
        group_answers = dict(zip(SIZES, answers[4 * index : 4 * index + 4]))
        first = group_answers["bit"]
        lean = first if first == "reject" else group_answers[first.split()[1]]
        python = python_verdict(address, data_for)
        group = classify(lean, python)
        counts[group] += 1
        if group not in ("both-reject", "both-accept-equal"):
            unexplained += 1
        examples[group].append(f"{address!r}: lean {lean} | python {python}")

    print(f"{len(inputs)} inputs, seed {args.seed}")
    for group, count in sorted(counts.items()):
        print(f"  {group:20} {count}")
        if group not in ("both-reject", "both-accept-equal"):
            for line in sorted(examples[group], key=len)[: args.examples]:
                print(f"      {line}")
    return 1 if unexplained else 0


if __name__ == "__main__":
    raise SystemExit(main())
