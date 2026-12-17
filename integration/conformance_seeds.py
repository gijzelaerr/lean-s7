"""Seeds of decode.json for the kinds the corpus files do not hold, taken from the fuzzers.

`python integration/conformance.py generate` needs only the standard library, but the
inputs of the newer kinds (diagnostic buffer, SZL records, routing, values, tag values,
nodeS7 rendering, DB specifications, LOGO! writes, USEND and the BSEND sequence, PPI,
PN-DCP discovery, the server) are frames that python-snap7 (and pnio-dcp) build. This
script runs each differential fuzzer with seed 1, records the requests it sends to the
Lean oracle and keeps an evenly spread sample per kind in
`integration/conformance_seeds.json`. Only inputs are taken: every expected answer in
decode.json is still the Lean oracle's.

A decoder seed is mutated by conformance.py at the position MUTATED names; a request
whose input is not one byte string (a list of frames, or an encoder's arguments) is kept
as it is.

    lake build s7-lean-decode
    PYTHONPATH=<python-snap7 checkout> python integration/conformance_seeds.py
"""

from __future__ import annotations

import contextlib
import importlib
import io
import json
import subprocess
import sys
from collections import defaultdict
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
OUTPUT = ROOT / "integration" / "conformance_seeds.json"

# Fuzzer module -> its arguments (seed 1, a small run).
FUZZERS = {
    "diagnostic_fuzz": ["--per-seed", "20"],
    "szl_record_fuzz": ["--per-seed", "20"],
    "routing_fuzz": ["--cases", "40"],
    "value_fuzz": ["--per-type", "20"],
    "tag_value_fuzz": ["--per-type", "10"],
    "tag_address_fuzz": ["--per-seed", "2"],
    "db_spec_fuzz": ["--count", "80"],
    "logo_write_fuzz": ["--count", "80"],
    "partner_fuzz": ["--per-seed", "10"],
    "partner_sequence_fuzz": ["--count", "60"],
    "ppi_fuzz": ["--per-seed", "10"],
    "ppi_exchange_fuzz": ["--count", "60"],
    "discovery_fuzz": ["--count", "60"],
    "optimizer_fuzz": ["--cases", "60"],
    "server_fuzz": ["--count", "20"],
    "server_session_fuzz": ["--count", "20"],
}

# The kinds decode.json takes from here, and the argument (after the command words) that
# conformance.py mutates; None keeps the request as it is.
MUTATED: dict[str, int | None] = {
    "diagbuf": 0,
    "szlrecord": 0,
    "routedtsap": 0,
    "enc-routedcr": None,
    "value": 1,
    "tagvalue": 3,
    "tagencode": None,
    "noderender": 1,
    "dbspec": 0,
    "logowrite": 0,
    "usend": 0,
    "bsendrecv": 1,
    "ppiframe": 0,
    "ppiread": 0,
    "ppiencode": None,
    "ppiexchange": 4,
    "ppireq": None,
    "dcpidentify": None,
    "dcpresponse": 2,
    "optimize": None,
    "serverjob": 3,
    "serversession": 3,
}

PER_KIND = 12


def kind_of(words: list[str]) -> str:
    return f"enc-{words[1]}" if words[0] == "enc" else words[0]


def capture(name: str, arguments: list[str]) -> list[str]:
    lines: list[str] = []
    real_run = subprocess.run

    def recording_run(*args: Any, **kwargs: Any) -> Any:
        request = kwargs.get("input")
        if isinstance(request, str):
            lines.extend(request.splitlines())
        return real_run(*args, **kwargs)

    sys.path.insert(0, str(ROOT / "integration"))
    module = importlib.import_module(name)
    module.subprocess.run = recording_run
    sys.argv = [name, "--seed", "1", *arguments]
    with contextlib.redirect_stdout(io.StringIO()):
        module.main()
    module.subprocess.run = real_run
    return lines


def spread(items: list[str], count: int) -> list[str]:
    if len(items) <= count:
        return items
    return [items[i * len(items) // count] for i in range(count)]


def main() -> int:
    by_kind: defaultdict[str, list[str]] = defaultdict(list)
    for name, arguments in FUZZERS.items():
        for line in capture(name, arguments):
            words = line.split(" ")
            kind = kind_of(words)
            if kind in MUTATED and line not in by_kind[kind]:
                by_kind[kind].append(line)
    missing = sorted(set(MUTATED) - set(by_kind))
    if missing:
        print(f"no request of {', '.join(missing)}", file=sys.stderr)
        return 1
    seeds = []
    for kind, position in MUTATED.items():
        for line in spread(by_kind[kind], PER_KIND):
            words = line.split(" ")
            arguments = words[2:] if words[0] == "enc" else words[1:]
            if position is not None and "," not in arguments[position]:
                seeds.append(
                    {"kind": kind, "arguments": arguments, "mutated": position}
                )
            else:
                seeds.append({"kind": kind, "arguments": arguments})
    OUTPUT.write_text(
        json.dumps({"seeds": seeds}, indent=1) + "\n", encoding="utf-8", newline="\n"
    )
    print(f"wrote {len(seeds)} seeds of {len(MUTATED)} kinds to {OUTPUT}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
