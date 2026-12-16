# ruff: noqa: BLE001  (any python-snap7 exception, whatever its type, counts as a rejection)
"""Differential fuzzing of the Lean tag-address parser against python-snap7's ``parse_tag``.

Valid PLC4X and nodeS7 addresses are mutated deterministically (character replacement,
insertion, deletion, duplication, truncation, case and whitespace changes) and parsed by
the Lean oracle (``s7-lean-decode``, kind ``tag``) and by ``snap7.tags.parse_tag``, in
strict and in lenient mode. The dialect, area, DB number, offset, bit, datatype text,
count and the PLC4X rendering of each accepted address are compared, and so is its nodeS7
rendering (kind ``noderender`` against ``_render_nodes7``):

* ``both-reject`` / ``both-accept-equal``  agreement;
* ``lean-rejects``    Lean refuses, python-snap7 accepts: expected only for input with
  characters outside ASCII, which the Lean model does not cover;
* ``python-rejects``  python-snap7 refuses, Lean accepts;
* ``accept-different`` both accept but parse different tags.

Everything but ``lean-rejects`` on non-ASCII input is a disagreement to explain. Needs
python-snap7 with gijzelaerr/python-snap7#1036 (unreleased after 3.8.0); point
``PYTHONPATH`` at a python-snap7 checkout to use one. Optional, local, not run in CI.

    lake build s7-lean-decode
    python integration/tag_address_fuzz.py [--seed 1] [--per-seed 40] [--examples 3]
"""

from __future__ import annotations

import argparse
import random
import subprocess
import sys
from collections import Counter, defaultdict
from pathlib import Path

from snap7.tags import NodeS7Tag, _render_nodes7, _render_plc4x, parse_tag
from snap7.type import Area

ROOT = Path(__file__).resolve().parent.parent
DECODER = ROOT / ".lake" / "build" / "bin" / "s7-lean-decode"

SEEDS = [
    "DB1.DBX0.0:BOOL",
    "DB1.DBX10.7:BOOL",
    "DB1.DBB10:BYTE",
    "DB1.DBW10:INT",
    "DB12.DBD4:REAL",
    "DB1:10:INT",
    "DB1:0:REAL[5]",
    "DB1:10:STRING[20]",
    "DB3:0:WSTRING[10]",
    "DB3:0:FSTRING[8]",
    "%DB1.DBW0:WORD",
    "M10.5:BOOL",
    "MW20:WORD",
    "MB3:BYTE",
    "MD4:DINT",
    "I0.0:BOOL",
    "Q1.7:BOOL",
    "IW22:INT",
    "M0:LREAL[2]",
    "DB1:0:DTL",
    "DB1,X0.0",
    "DB1,B10",
    "DB1,W10",
    "DB1,I10",
    "DB1,DI4",
    "DB1,DW4",
    "DB1,R4",
    "DB1,LR8",
    "DB1,S10.20",
    "DB1,WS10.10",
    "DB2,USINT3",
    "DB2,SINT3",
    "DB2,ULI8",
    "DB2,LI8",
    "DB2,LW8",
    "DB2,C1",
    "M10.5",
    "MB10",
    "MW10",
    "MR10",
    "IW22",
    "QR24",
    "E0.1",
    "A1.0",
    "%MW4",
    "  db1.dbx0.1:bool  ",
]

ALPHABET = list("0123456789ABDEIMQRSWXabdx:,.[]% -+_\t") + ["١", " ", "ß"]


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
            chars.insert(position, str(rng.randrange(1000)))
    return "".join(chars)


AREA_NAMES = {Area.DB: "DB", Area.MK: "MK", Area.PE: "PE", Area.PA: "PA"}


def python_verdict(address: str, strict: bool) -> str:
    try:
        tag = parse_tag(address, strict=strict)
        rendered = _render_plc4x(tag)
    except Exception:
        return "reject"
    dialect = "nodes7" if isinstance(tag, NodeS7Tag) else "plc4x"
    fields = [
        dialect,
        AREA_NAMES[tag.area],
        str(tag.db_number),
        str(tag.byte_offset),
        str(tag.bit),
        tag.datatype.encode().hex(),
        str(tag.count),
        rendered.encode().hex(),
    ]
    return "accept " + " ".join(fields)


def python_render(address: str, strict: bool) -> str:
    try:
        rendered = _render_nodes7(parse_tag(address, strict=strict))
    except Exception:
        return "reject"
    return "accept " + rendered.encode().hex()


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
    parser.add_argument("--per-seed", type=int, default=40)
    parser.add_argument("--examples", type=int, default=3)
    args = parser.parse_args()
    rng = random.Random(args.seed)

    inputs: list[tuple[str, bool]] = []
    for seed in SEEDS:
        for strict in (True, False):
            inputs.append((seed, strict))
            for _ in range(args.per_seed):
                inputs.append((mutate(seed, rng), strict))

    request = "".join(
        f"{kind} {1 if strict else 0} {address.encode().hex() or '-'}\n"
        for kind in ("tag", "noderender")
        for address, strict in inputs
    )
    answers = subprocess.run(
        [str(DECODER)], input=request, capture_output=True, text=True, check=True
    ).stdout.splitlines()
    if len(answers) != 2 * len(inputs):
        print(
            f"oracle answered {len(answers)} of {2 * len(inputs)} lines",
            file=sys.stderr,
        )
        return 2
    renders = answers[len(inputs) :]

    counts: Counter[str] = Counter()
    examples: defaultdict[str, list[str]] = defaultdict(list)
    unexplained = 0
    checks = [
        (address, strict, lean, python_verdict(address, strict), "")
        for (address, strict), lean in zip(inputs, answers)
    ]
    checks += [
        (address, strict, lean, python_render(address, strict), "nodeS7 render: ")
        for (address, strict), lean in zip(inputs, renders)
    ]
    for address, strict, lean, python, label in checks:
        group = label + classify(lean, python)
        if group.endswith("lean-rejects") and not address.isascii():
            group += " (non-ASCII)"
        counts[group] += 1
        if group.removeprefix(label) in (
            "lean-rejects",
            "python-rejects",
            "accept-different",
        ):
            unexplained += 1
        examples[group].append(
            f"{address!r} strict={strict}: lean {lean} | python {python}"
        )

    print(f"{len(inputs)} inputs, each parsed and rendered as nodeS7, seed {args.seed}")
    for group, count in sorted(counts.items()):
        print(f"  {group:26} {count}")
        if not group.endswith(("both-reject", "both-accept-equal")):
            for line in sorted(examples[group], key=len)[: args.examples]:
                print(f"      {line}")
    return 1 if unexplained else 0


if __name__ == "__main__":
    raise SystemExit(main())
