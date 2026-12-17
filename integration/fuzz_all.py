"""Run every differential fuzzer of python-snap7 against the Lean model with one seed.

Each ``integration/*_fuzz.py`` but ``session_fuzz.py`` (which fuzzes the Lean session model on its
own) compares s7-lean's decoder oracle with the python-snap7 found on ``sys.path``. Each fuzzer
exits non-zero on a disagreement it cannot explain; this script runs them all, prints each one's
last lines, and exits non-zero if any failed. Needs ``lake build s7-lean-decode``, python-snap7
(a release or, through ``PYTHONPATH``, a checkout) and ``pnio-dcp`` for the discovery fuzzer.

    python integration/fuzz_all.py [--seed 1] [--only NAME ...] [--skip NAME ...]

The nightly workflow passes the run number as the seed, so every night tries new inputs; a
failure names its fuzzer and seed, and ``python integration/NAME_fuzz.py --seed N`` replays it.
"""

from __future__ import annotations

import argparse
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN_ONLY = {"session_fuzz"}


def fuzzers() -> list[str]:
    return sorted(p.stem for p in HERE.glob("*_fuzz.py") if p.stem not in LEAN_ONLY)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument(
        "--only",
        nargs="*",
        default=[],
        help="run only these fuzzers (stem, e.g. ppi_fuzz)",
    )
    parser.add_argument("--skip", nargs="*", default=[], help="leave these fuzzers out")
    args = parser.parse_args()

    names = [
        n for n in fuzzers() if (not args.only or n in args.only) and n not in args.skip
    ]
    unknown = sorted(set(args.only + args.skip) - set(fuzzers()))
    if unknown:
        print(f"unknown fuzzers: {', '.join(unknown)}", file=sys.stderr)
        return 2

    failed: list[str] = []
    for name in names:
        started = time.monotonic()
        result = subprocess.run(
            [sys.executable, str(HERE / f"{name}.py"), "--seed", str(args.seed)],
            capture_output=True,
            text=True,
            check=False,
        )
        took = time.monotonic() - started
        status = (
            "ok" if result.returncode == 0 else f"FAILED (exit {result.returncode})"
        )
        print(f"== {name} --seed {args.seed}: {status} in {took:.0f} s")
        lines = (result.stdout + result.stderr).strip().splitlines()
        for line in lines if result.returncode else lines[-6:]:
            print(f"   {line}")
        if result.returncode:
            failed.append(name)

    print(
        f"{len(names) - len(failed)} of {len(names)} fuzzers agree with python-snap7 at seed {args.seed}"
    )
    if failed:
        print(
            "replay: "
            + "; ".join(f"python integration/{n}.py --seed {args.seed}" for n in failed)
        )
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
