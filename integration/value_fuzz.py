# ruff: noqa: BLE001  (any python-snap7 exception, whatever its type, counts as a rejection)
"""Differential testing of the Lean date, time and character codecs against python-snap7.

For DATE, TIME_OF_DAY, LTIME_OF_DAY, LDT, TIME, LTIME, S5TIME, DATE_AND_TIME, DTL, CHAR and
WCHAR, two kinds of input are read by the Lean oracle (``s7-lean-decode``, kind ``value``) and
by python-snap7's ``snap7.util`` getters:

* random bytes, truncated values, and setter output with one byte changed;
* bytes that python-snap7's setters write for random values (the setters' own output).

The Lean answer is turned into the object python-snap7 returns (a ``date``, ``timedelta``,
``datetime``, ``str``) and compared. Groups:

* ``both-reject`` / ``equal``  agreement;
* ``lean-rejects (...)``  Lean refuses what python-snap7 reads, for a documented reason: a
  non-BCD digit in DT, a DTL outside TIA Portal's range (1970-01-01 to
  2262-04-11 23:47:16.854775807) or with a weekday outside 1..7, an LDT past that same end;
* ``lean-rejects`` / ``python-rejects`` / ``different``  unexplained, and the exit status is 1.

Optional, local, not run in CI.

    lake build s7-lean-decode
    python integration/value_fuzz.py [--seed 1] [--per-type 600] [--examples 3]
"""

from __future__ import annotations

import argparse
import random
import subprocess
import sys
from collections import Counter, defaultdict
from collections.abc import Callable
from datetime import date, datetime, timedelta
from pathlib import Path
from typing import Any

from snap7.util import getters, setters

ROOT = Path(__file__).resolve().parent.parent
DECODER = ROOT / ".lake" / "build" / "bin" / "s7-lean-decode"

SIZES = {
    "date": 2,
    "tod": 4,
    "ltod": 8,
    "ldt": 8,
    "time": 4,
    "ltime": 8,
    "s5time": 2,
    "dt": 8,
    "dtl": 12,
    "char": 1,
    "wchar": 2,
}
GETTERS: dict[str, Callable[[bytearray, int], Any]] = {
    "date": getters.get_date,
    "tod": getters.get_tod,
    "ltod": getters.get_ltod,
    "ldt": getters.get_ldt,
    "time": getters.get_time,
    "ltime": getters.get_ltime,
    "s5time": getters.get_s5time,
    "dt": getters.get_dt,
    "dtl": getters.get_dtl,
    "char": getters.get_char,
    "wchar": getters.get_wchar,
}
LDT_MAX_NS = 2**63 - 1


def format_time(ms: int) -> str:
    """``get_time``'s text for a signed millisecond count."""
    sign = "-" if ms < 0 else ""
    value = abs(ms)
    seconds, minutes = value // 1000, value // 60000
    hours = minutes // 60
    return f"{sign}{hours // 24}:{hours % 24}:{minutes % 60}:{seconds % 60}.{value % 1000:03d}"


def lean_value(kind: str, fields: list[str]) -> Any:
    n = [int(f) for f in fields]
    if kind == "date":
        return date(1990, 1, 1) + timedelta(days=n[0])
    if kind == "tod":
        return timedelta(milliseconds=n[0])
    if kind == "ltod":
        return timedelta(microseconds=n[0] // 1000)
    if kind == "ldt":
        return datetime(1970, 1, 1) + timedelta(microseconds=n[0] // 1000)  # noqa: DTZ001 (python-snap7 uses naive datetimes)
    if kind == "time":
        return format_time(n[0])
    if kind == "ltime":
        micro = abs(n[0]) // 1000
        return timedelta(microseconds=-micro if n[0] < 0 else micro)
    if kind == "s5time":
        return str(timedelta(milliseconds=n[0]))
    if kind == "dt":
        year, month, day, hour, minute, second, ms, _ = n
        return datetime(year, month, day, hour, minute, second, ms * 1000).isoformat(  # noqa: DTZ001 (python-snap7 uses naive datetimes)
            timespec="microseconds"
        )
    if kind == "dtl":
        year, month, day, _, hour, minute, second, ns = n
        return datetime(year, month, day, hour, minute, second, ns // 1000)  # noqa: DTZ001 (python-snap7 uses naive datetimes)
    return chr(n[0])


def python_value(kind: str, data: bytes) -> Any:
    try:
        return GETTERS[kind](bytearray(data), 0)
    except Exception:
        return None


def bcd_ok(data: bytes) -> bool:
    return all(b >> 4 <= 9 and b & 0xF <= 9 for b in data[:7]) and data[7] >> 4 <= 9


def explain(kind: str, data: bytes) -> str | None:
    """Why Lean may refuse what python-snap7 reads."""
    if kind == "dt" and not bcd_ok(data):
        return "non-BCD digit"
    if kind == "dtl":
        year = int.from_bytes(data[:2], "big")
        stamp = (
            year,
            data[2],
            data[3],
            data[5],
            data[6],
            data[7],
            int.from_bytes(data[8:], "big"),
        )
        if not (1970 <= year and stamp <= (2262, 4, 11, 23, 47, 16, 854775807)):
            return "DTL outside TIA range"
        if not 1 <= data[4] <= 7:
            return "DTL weekday outside 1..7"
    if kind == "ldt" and int.from_bytes(data, "big") > LDT_MAX_NS:
        return "LDT past 2262-04-11"
    return None


def random_bytes(kind: str, rng: random.Random) -> bytes:
    """Random bytes, a truncated value, or a setter's output with one byte changed.

    Never longer than the type: the getters read a value at an index of a larger buffer."""
    size = SIZES[kind]
    roll = rng.random()
    if roll < 0.1:
        return bytes(rng.randrange(256) for _ in range(size - 1))
    if roll < 0.6:
        data = bytearray(setter_bytes(kind, rng))
        data[rng.randrange(size)] = rng.randrange(256)
        return bytes(data)
    return bytes(rng.randrange(256) for _ in range(size))


def setter_bytes(kind: str, rng: random.Random) -> bytes:
    buffer = bytearray(SIZES[kind])
    moment = datetime(1970, 1, 1) + timedelta(  # noqa: DTZ001 (python-snap7 uses naive datetimes)
        microseconds=rng.randrange(0, 292 * 365 * 86400 * 10**6)
    )
    if kind == "date":
        setters.set_date(
            buffer, 0, date(1990, 1, 1) + timedelta(days=rng.randrange(65379))
        )
    elif kind == "tod":
        setters.set_tod(buffer, 0, timedelta(milliseconds=rng.randrange(86400000)))
    elif kind == "ltod":
        setters.set_ltod(
            buffer, 0, timedelta(microseconds=rng.randrange(86400 * 10**6))
        )
    elif kind == "ldt":
        setters.set_ldt(buffer, 0, moment)
    elif kind == "time":
        # set_time's pattern refuses most values of 24 days or more (24:19:59:59.000, for one),
        # though TIME holds up to T#24D20H31M23S647MS; stay below 24 days
        ms = rng.randrange(-24 * 86400000 + 1, 24 * 86400000)
        setters.set_time(buffer, 0, format_time(ms))
    elif kind == "ltime":
        setters.set_ltime(
            buffer,
            0,
            timedelta(microseconds=rng.randrange(-(2**63) // 1000 + 1, 2**63 // 1000)),
        )
    elif kind == "s5time":
        setters.set_s5time(buffer, 0, timedelta(milliseconds=rng.randrange(9990001)))
    elif kind == "dt":
        stamp = datetime(rng.randrange(1990, 2090), 1, 1) + timedelta(  # noqa: DTZ001 (python-snap7 uses naive datetimes)
            microseconds=rng.randrange(365 * 86400 * 10**6)
        )
        setters.set_dt(buffer, 0, stamp.replace(year=min(stamp.year, 2089)))
    elif kind == "dtl":
        setters.set_dtl(buffer, 0, moment)
    elif kind == "char":
        setters.set_char(buffer, 0, chr(rng.randrange(256)))
    else:
        code = rng.randrange(0x10000)
        if 0xD800 <= code <= 0xDFFF:
            code = 0x20
        setters.set_wchar(buffer, 0, chr(code))
    return bytes(buffer)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--per-type", type=int, default=600)
    parser.add_argument("--examples", type=int, default=3)
    args = parser.parse_args()
    rng = random.Random(args.seed)

    cases: list[tuple[str, bytes, str]] = []
    for kind in SIZES:
        for _ in range(args.per_type):
            cases.append((kind, random_bytes(kind, rng), "random"))
            cases.append((kind, setter_bytes(kind, rng), "setter"))

    request = "".join(f"value {kind} {data.hex() or '-'}\n" for kind, data, _ in cases)
    answers = subprocess.run(
        [str(DECODER)], input=request, capture_output=True, text=True, check=True
    ).stdout.splitlines()
    if len(answers) != len(cases):
        print(f"oracle answered {len(answers)} of {len(cases)} lines", file=sys.stderr)
        return 2

    counts: Counter[str] = Counter()
    examples: defaultdict[str, list[str]] = defaultdict(list)
    unexplained = 0
    for (kind, data, origin), answer in zip(cases, answers):
        fields = answer.split()
        lean = None
        if fields[0] == "accept":
            try:
                lean = lean_value(kind, fields[1:])
            except Exception as error:
                lean = f"unconvertible {error}"
        python = python_value(kind, data)
        if lean is None and python is None:
            group = "both-reject"
        elif lean is None:
            reason = explain(kind, data) if len(data) == SIZES[kind] else None
            group = f"lean-rejects ({reason})" if reason else "lean-rejects"
        elif python is None:
            group = "python-rejects"
        else:
            group = "equal" if lean == python else "different"
        group = f"{kind:6} {origin:6} {group}"
        counts[group] += 1
        if group.endswith(("lean-rejects", "python-rejects", "different")):
            unexplained += 1
        examples[group].append(
            f"{data.hex()}: lean {answer} -> {lean!r} | python {python!r}"
        )

    print(f"{len(cases)} values, seed {args.seed}")
    for group, count in sorted(counts.items()):
        print(f"  {group:60} {count}")
        if group.endswith(("lean-rejects", "python-rejects", "different")):
            for line in examples[group][: args.examples]:
                print(f"      {line[:300]}")
    return 1 if unexplained else 0


if __name__ == "__main__":
    raise SystemExit(main())
