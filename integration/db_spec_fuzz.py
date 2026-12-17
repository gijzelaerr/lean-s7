# ruff: noqa: BLE001  (any python-snap7 exception, whatever its type, counts as a refusal)
"""Differential fuzzing of the Lean DB specification parser against python-snap7's.

Random data block specifications (index, name and type columns as TIA Portal lists them, with
comments, blank lines, repeated names, odd blanks and junk lines) are mutated deterministically
and read by the Lean oracle (``s7-lean-decode``, kind ``dbspec``) and by
``snap7.util.db.parse_specification``. The entries are compared in order, and so is the byte
(and bit) ``Row.get_value`` reads each one at: python-snap7's getters are replaced by recorders,
so the offset is the one its own code computes. A type ``Row.get_value`` refuses has no
offset to compare and is counted apart.

* ``equal``          same entries, same offsets;
* ``different``      anything else, to be explained (python-snap7 reads an index through a
  float, so one of 16 or more digits may land elsewhere: counted as ``float-rounding``).

ASCII text only: the Lean model does not cover non-ASCII blanks and digits. Optional locally,
run in CI by ``fuzz_all.py``.

    lake build s7-lean-decode
    python integration/db_spec_fuzz.py [--seed 1] [--count 2000] [--examples 3]
"""

from __future__ import annotations

import argparse
import random
import subprocess
import sys
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

import snap7.util.db as dbmod
from snap7.util.db import Row, parse_specification

ROOT = Path(__file__).resolve().parent.parent
DECODER = ROOT / ".lake" / "build" / "bin" / "s7-lean-decode"

TYPES = [
    "BOOL", "Bool", "BYTE", "INT", "Int", "UINT", "WORD", "DINT", "UDINT", "DWORD", "REAL", "LREAL",
    "SINT", "USINT", "LINT", "ULINT", "LWORD", "CHAR", "WCHAR", "S5TIME", "TIME", "DATE", "TOD",
    "TIME_OF_DAY", "DT", "DATE_AND_TIME", "DTL", "LTIME", "LTOD", "LDT", "STRING[20]", "String[4]",
    "WSTRING[8]", "FSTRING[5]", "STRING", "HW_IO", "Struct",
]  # fmt: skip
BLANKS = [" ", " ", " ", "\t", "  ", "\x0b", "\x0c", "\r", "\x1c", "\x1f", " \t "]
NAME_PARTS = [
    "speed",
    "motor.on",
    "Tank Level",
    "a_b",
    "x",
    "#c",
    "1st",
    "temp %",
    "v-1",
    "",
]


def blank(rng: random.Random) -> str:
    return rng.choice(BLANKS)


def index(rng: random.Random) -> str:
    byte = str(rng.choice([0, 1, 2, 4, 10, 255, 4096, rng.randrange(100000)]))
    if rng.random() < 0.1:
        byte = "0" * rng.randrange(1, 3) + byte
    if rng.random() < 0.005:
        byte = str(rng.randrange(10**15, 10**20))
    shape = rng.random()
    if shape < 0.4:
        return byte
    if shape < 0.9:
        return f"{byte}.{rng.randrange(8)}"
    return f"{byte}.{rng.randrange(1000)}"


def line(rng: random.Random) -> str:
    kind = rng.random()
    if kind < 0.05:
        return ""
    if kind < 0.1:
        return blank(rng) + "# " + rng.choice(NAME_PARTS)
    if kind < 0.13:
        return rng.choice(
            ["garbage", "1", "1 INT", "a b c", ".5 x INT", "1. x INT", "\t"]
        )
    name = blank(rng).join(
        rng.choice(NAME_PARTS) for _ in range(rng.choice([1, 1, 1, 2, 3]))
    )
    parts = [index(rng), name, rng.choice(TYPES)]
    text = parts[0] + blank(rng) + parts[1] + blank(rng) + parts[2]
    if rng.random() < 0.1:
        text = blank(rng) + text + blank(rng)
    return text


def spec(rng: random.Random) -> str:
    return "\n".join(line(rng) for _ in range(rng.randrange(0, 12)))


def mutate(text: str, rng: random.Random) -> str:
    chars = list(text)
    for _ in range(rng.choice([0, 0, 1, 2, 4])):
        op = rng.random()
        position = rng.randrange(len(chars) + 1)
        if op < 0.3 and chars and position < len(chars):
            chars[position] = chr(rng.randrange(1, 128))
        elif op < 0.6:
            chars.insert(
                position,
                rng.choice([" ", "\n", ".", "#", "\t", "1", "x", "\r", "\x1d"]),
            )
        elif chars and position < len(chars):
            del chars[position]
    return "".join(chars)


def hexed(text: str) -> str:
    return text.encode().hex() or "-"


class Recorded(Exception):
    def __init__(self, offset: str) -> None:
        self.offset = offset


def recorder(name: str) -> Any:
    def call(*args: Any) -> Any:
        if name == "get_bool":
            raise Recorded(f"{args[1]}.{args[2]}")
        raise Recorded(str(args[1]))

    return call


for _name in dir(dbmod):
    if _name.startswith("get_") and callable(getattr(dbmod, _name)):
        setattr(dbmod, _name, recorder(_name))


def python_verdict(text: str) -> tuple[str, list[bool]]:
    """The entries and offsets, and for each entry whether python-snap7 gives an offset."""
    try:
        parsed = parse_specification(text)
    except Exception:
        return "reject", []
    row = Row(bytearray(0), "")
    fields = []
    known = []
    for name, (index_text, type_text) in parsed.items():
        try:
            row.get_value(index_text, type_text)
            offset, seen = "?", False
        except Recorded as r:
            offset, seen = r.offset, True
        except Exception:
            # BOOL refuses an index without exactly one `.` before any getter is called
            offset, seen = "-", type_text.upper() == "BOOL"
        fields.append(f"{hexed(name)}:{hexed(index_text)}:{hexed(type_text)}:{offset}")
        known.append(seen)
    return " ".join(["accept", *fields]), known


def compare(lean: str, python: str, known: list[bool], text: str) -> str:
    if lean == python:
        return "equal"
    lw, pw = lean.split(" "), python.split(" ")
    if len(lw) != len(pw) or lw[0] != pw[0]:
        return "different"
    group = "equal"
    for lf, pf, seen in zip(lw[1:], pw[1:], known):
        lkey, pkey = lf.rsplit(":", 1), pf.rsplit(":", 1)
        if lkey[0] != pkey[0]:
            return "different"
        if lkey[1] == pkey[1]:
            continue
        if not seen:
            group = (
                "equal (python-snap7 refuses the type)" if group == "equal" else group
            )
            continue
        index_text = (
            bytes.fromhex(lkey[0].split(":")[1]).decode()
            if lkey[0].split(":")[1] != "-"
            else ""
        )
        if len(index_text.replace(".", "")) >= 16:
            group = "float-rounding"
            continue
        return "different"
    return group


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--count", type=int, default=2000)
    parser.add_argument("--examples", type=int, default=3)
    args = parser.parse_args()
    rng = random.Random(args.seed)
    inputs = [mutate(spec(rng), rng) for _ in range(args.count)]
    inputs = [text for text in inputs if text.isascii()]
    request = "".join(f"dbspec {hexed(text)}\n" for text in inputs)
    answers = subprocess.run(
        [str(DECODER)], input=request, capture_output=True, text=True, check=True
    ).stdout.splitlines()
    if len(answers) != len(inputs):
        print(f"oracle answered {len(answers)} of {len(inputs)} lines", file=sys.stderr)
        return 2
    counts: Counter[str] = Counter()
    examples: defaultdict[str, list[str]] = defaultdict(list)
    entries = 0
    for text, lean in zip(inputs, answers):
        python, known = python_verdict(text)
        entries += len(known)
        group = compare(lean, python, known, text)
        counts[group] += 1
        examples[group].append(f"{text!r}: lean {lean} | python {python}")
    print(f"{len(inputs)} specifications, {entries} entries, seed {args.seed}")
    for group, count in sorted(counts.items()):
        print(f"  {group:40} {count}")
        if group == "different" or group == "float-rounding":
            for item in sorted(examples[group], key=len)[: args.examples]:
                print(f"      {item}")
    return 1 if counts["different"] else 0


if __name__ == "__main__":
    raise SystemExit(main())
