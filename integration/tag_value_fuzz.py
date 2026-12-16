# ruff: noqa: BLE001  (any python-snap7 exception, whatever its type, counts as a rejection)
"""Differential testing of the Lean tag value codecs against python-snap7's tags.

For every fixed-size type, random counts (and, for BOOL, random bits) and random bytes of the
tag's size, ``s7-lean-decode`` (kinds ``tagvalue`` and ``tagencode``) and python-snap7's
``decode_tag`` / ``encode_tag`` / ``Tag.size`` answer:

* ``size``: the Lean codec accepts exactly ``Tag.size`` bytes (one byte fewer and one more
  are refused);
* ``decode``: the values read from random bytes or, for the date and time types, half the
  time from what python-snap7's setters write, compared as python-snap7 returns them (REAL and LREAL by
  their bits, the date and time types through ``value_fuzz``'s conversions);
* ``encode``: for BOOL, the integer types, REAL and LREAL, the values read written back onto
  random current bytes, compared byte for byte (BOOL keeps the other bits).

Groups as in ``value_fuzz.py``; a Lean rejection of a date or time value is explained by the
same reasons. Needs python-snap7 with gijzelaerr/python-snap7#1043 (BOOL arrays bit-packed):
run it with ``PYTHONPATH=<python-snap7 master checkout>`` until a release has it.

Optional, local, not run in CI.

    lake build s7-lean-decode
    python integration/tag_value_fuzz.py [--seed 1] [--per-type 200] [--examples 3]
"""

from __future__ import annotations

import argparse
import math
import random
import struct
import subprocess
import sys
from collections import Counter, defaultdict
from typing import Any

import value_fuzz
from snap7.tags import Tag, decode_tag, encode_tag
from snap7.type import Area

DECODER = value_fuzz.DECODER

INTEGERS = [
    "BYTE",
    "SINT",
    "USINT",
    "INT",
    "UINT",
    "WORD",
    "DINT",
    "UDINT",
    "DWORD",
    "LINT",
    "ULINT",
    "LWORD",
]
FLOATS = {"REAL": (">f", ">I"), "LREAL": (">d", ">Q")}
DATES = {
    "DATE": "date",
    "TOD": "tod",
    "LTOD": "ltod",
    "LDT": "ldt",
    "TIME": "time",
    "LTIME": "ltime",
    "S5TIME": "s5time",
    "DT": "dt",
    "DTL": "dtl",
    "CHAR": "char",
    "WCHAR": "wchar",
}
TYPES = ["BOOL", *INTEGERS, *FLOATS, *DATES]


def python_tag(datatype: str, count: int, bit: int) -> Tag:
    return Tag(Area.DB, 1, 0, datatype, bit=bit, count=count)


def as_list(tag: Tag, value: Any) -> list[Any]:
    return list(value) if tag.count > 1 else [value]


def float_bits(datatype: str, value: float) -> int:
    pack, unpack = FLOATS[datatype]
    return int(struct.unpack(unpack, struct.pack(pack, value))[0])


def lean_value(datatype: str, field: str) -> Any:
    """A ``tagvalue`` answer field as python-snap7 returns the value."""
    if datatype == "BOOL":
        return field == "1"
    if datatype in INTEGERS:
        return int(field)
    if datatype in FLOATS:
        pack, unpack = FLOATS[datatype]
        return struct.unpack(pack, struct.pack(unpack, int(field)))[0]
    return value_fuzz.lean_value(DATES[datatype], field.split(":"))


def same(datatype: str, lean: list[Any], python: list[Any]) -> bool:
    if datatype in FLOATS:
        return all(
            a == b or (math.isnan(a) and math.isnan(b))
            for a, b in zip(lean, python, strict=True)
        )
    return lean == python


def python_text(datatype: str, value: Any) -> str:
    """A python-snap7 value in ``tagencode``'s form."""
    if datatype == "BOOL":
        return "1" if value else "0"
    if datatype in FLOATS:
        return str(float_bits(datatype, value))
    return str(int(value))


def explain(datatype: str, tag: Tag, data: bytes) -> str | None:
    if datatype not in DATES:
        return None
    width = tag.size // tag.count
    for i in range(tag.count):
        reason = value_fuzz.explain(DATES[datatype], data[i * width : (i + 1) * width])
        if reason:
            return reason
    return None


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--per-type", type=int, default=200)
    parser.add_argument("--examples", type=int, default=3)
    args = parser.parse_args()
    rng = random.Random(args.seed)

    cases: list[tuple[str, Tag, bytes, bytes]] = []
    for datatype in TYPES:
        for _ in range(args.per_type):
            count = rng.choice([1, 1, 2, 3, rng.randrange(1, 33)])
            bit = rng.randrange(8) if datatype == "BOOL" else 0
            tag = python_tag(datatype, count, bit)
            if datatype in DATES and rng.random() < 0.5:
                data = b"".join(
                    value_fuzz.setter_bytes(DATES[datatype], rng) for _ in range(count)
                )
            else:
                data = bytes(rng.randrange(256) for _ in range(tag.size))
            current = bytes(rng.randrange(256) for _ in range(tag.size))
            cases.append((datatype, tag, data, current))

    lines = []
    for datatype, tag, data, _ in cases:
        head = f"tagvalue {datatype} {tag.count} {tag.bit}"
        lines += [
            f"{head} {data.hex()}",
            f"{head} {data[:-1].hex() or '-'}",
            f"{head} {(data + b'\0').hex()}",
        ]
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
    encodes: list[tuple[int, str, list[Any]]] = []

    def record(datatype: str, check: str, group: str, line: str) -> None:
        key = f"{datatype:7} {check:6} {group}"
        counts[key] += 1
        examples[key].append(line)

    for n, (datatype, tag, data, current) in enumerate(cases):
        exact, short, long = answers[3 * n : 3 * n + 3]
        sized = short == "reject" and long == "reject"
        record(
            datatype,
            "size",
            "equal" if sized else "different",
            f"{tag}: short {short} long {long}",
        )
        try:
            python: list[Any] | None = as_list(tag, decode_tag(tag, bytearray(data)))
        except Exception:
            python = None
        fields = exact.split()
        lean = (
            [lean_value(datatype, f) for f in fields[1:]]
            if fields[0] == "accept"
            else None
        )
        if lean is None and python is None:
            group = "both-reject"
        elif lean is None:
            reason = explain(datatype, tag, data)
            group = f"lean-rejects ({reason})" if reason else "lean-rejects"
        elif python is None:
            group = "python-rejects"
        else:
            group = "equal" if same(datatype, lean, python) else "different"
        record(
            datatype,
            "decode",
            group,
            f"{tag} {data.hex()}: lean {exact[:120]} | python {python!r}"[:300],
        )
        if (
            lean is not None
            and python is not None
            and (datatype == "BOOL" or datatype in INTEGERS or datatype in FLOATS)
        ):
            encodes.append((n, " ".join(fields[1:]), python))

    request = ""
    for n, text, _ in encodes:
        datatype, tag, _, current = cases[n]
        request += f"tagencode {datatype} {tag.count} {tag.bit} {current.hex()} {text.replace(' ', ',')}\n"
    written = subprocess.run(
        [str(DECODER)], input=request, capture_output=True, text=True, check=True
    ).stdout.splitlines()
    for (n, _, python), answer in zip(encodes, written, strict=True):
        datatype, tag, _, current = cases[n]
        buffer = bytearray(current) if datatype == "BOOL" else bytearray(tag.size)
        try:
            encode_tag(tag, buffer, python if tag.count > 1 else python[0])
            expected: str | None = f"accept {bytes(buffer).hex()}"
        except Exception:
            expected = None
        if datatype in FLOATS and any(math.isnan(v) for v in python):
            group = "nan (python-snap7 passes REAL and LREAL through a Python float)"
        else:
            group = "equal" if answer == expected else "different"
        record(
            datatype,
            "encode",
            group,
            f"{tag} {current.hex()}: lean {answer} | python {expected}",
        )

    print(f"{len(cases)} tags, seed {args.seed}")
    unexplained = 0
    for key, count in sorted(counts.items()):
        print(f"  {key:70} {count}")
        if key.endswith(("lean-rejects", "python-rejects", "different")):
            unexplained += count
            for line in examples[key][: args.examples]:
                print(f"      {line}")
    return 1 if unexplained else 0


if __name__ == "__main__":
    raise SystemExit(main())
