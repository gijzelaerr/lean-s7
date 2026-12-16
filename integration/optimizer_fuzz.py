"""Differential testing of the Lean read-optimizer model against python-snap7.

Random item lists (areas, DB numbers, offsets, bit offsets and lengths drawn so that items
overlap, touch, nest and leave gaps) are planned by the Lean model (``s7-lean-decode``, kind
``optimize``) and by python-snap7's ``sort_items``, ``merge_items`` and ``packetize``, with
random ``max_gap``, ``max_block_size``, PDU sizes and item limits. The two plans must be
identical: the same packets, holding the same blocks, with the same items in each.
``extract_results`` is checked too: each item's bytes, cut from a block filled with its own
offsets, must be the item's own range. Optional, local, not run in CI.

    lake build s7-lean-decode
    python integration/optimizer_fuzz.py [--seed 1] [--cases 3000] [--examples 3]
"""

from __future__ import annotations

import argparse
import random
import subprocess
import sys
from collections import Counter
from pathlib import Path

from snap7.optimizer import (
    ReadItem,
    extract_results,
    merge_items,
    packetize,
    sort_items,
)

ROOT = Path(__file__).resolve().parent.parent
DECODER = ROOT / ".lake" / "build" / "bin" / "s7-lean-decode"

AREAS = [0x81, 0x82, 0x83, 0x84, 0x1C, 0x1D]


def random_items(rng: random.Random) -> list[tuple[int, int, int, int, int]]:
    count = rng.choice([0, 1, 2, 3, 5, 8, 20, 40])
    span = rng.choice([16, 64, 600, 4000])
    areas = rng.sample(AREAS, rng.randint(1, 3))
    items = []
    for _ in range(count):
        area = rng.choice(areas)
        db = rng.choice([1, 2]) if area == 0x84 else 0
        length = rng.choice([1, 1, 2, 4, 8, rng.randint(1, 50), rng.randint(100, 900)])
        items.append(
            (
                area,
                db,
                rng.randrange(span),
                rng.randrange(8) if length == 1 else 0,
                length,
            )
        )
    return items


def python_plan(
    items: list[tuple[int, int, int, int, int]],
    gap: int,
    block: int,
    pdu: int,
    limit: int,
) -> str:
    read_items = [ReadItem(a, d, o, b, n, i) for i, (a, d, o, b, n) in enumerate(items)]
    packets = packetize(merge_items(sort_items(read_items), gap, block), pdu, limit)
    fields = [
        "/".join(
            f"{b.area}.{b.db_number}.{b.start_offset}.{b.byte_length}."
            + "+".join(str(i.index) for i in b.items)
            for b in packet.blocks
        )
        for packet in packets
    ]
    for packet in packets:
        for b in packet.blocks:
            b.buffer = bytearray(
                (b.start_offset + k) & 0xFF for k in range(b.byte_length)
            )
    results = extract_results(packets, len(items))
    for (_, _, offset, _, length), data in zip(items, results):
        if bytes(data) != bytes((offset + k) & 0xFF for k in range(length)):
            return "extract-mismatch"
    return " ".join(["accept", *fields])


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--cases", type=int, default=3000)
    parser.add_argument("--examples", type=int, default=3)
    args = parser.parse_args()
    rng = random.Random(args.seed)

    cases = []
    for _ in range(args.cases):
        gap = rng.choice([0, 1, 5, 20])
        block = rng.choice([10, 100, 462, 2000])
        pdu = rng.choice([240, 480, 960])
        limit = rng.choice([1, 2, 5, 20])
        cases.append((random_items(rng), gap, block, pdu, limit))

    def line(
        case: tuple[list[tuple[int, int, int, int, int]], int, int, int, int],
    ) -> str:
        items, gap, block, pdu, limit = case
        spec = ",".join(".".join(map(str, item)) for item in items) or "-"
        return f"optimize {gap} {block} {pdu} {limit} {spec}\n"

    answers = subprocess.run(
        [str(DECODER)],
        input="".join(map(line, cases)),
        capture_output=True,
        text=True,
        check=True,
    ).stdout.splitlines()
    if len(answers) != len(cases):
        print(f"oracle answered {len(answers)} of {len(cases)} lines", file=sys.stderr)
        return 2

    counts: Counter[str] = Counter()
    failures = []
    for case, lean in zip(cases, answers):
        python = python_plan(*case)
        group = (
            "equal"
            if lean == python
            else ("extract-mismatch" if python == "extract-mismatch" else "different")
        )
        counts[group] += 1
        if group != "equal":
            failures.append(
                f"{line(case).strip()}\n      lean   {lean}\n      python {python}"
            )

    print(f"{len(cases)} plans, seed {args.seed}")
    for group, count in sorted(counts.items()):
        print(f"  {group:20} {count}")
    for failure in sorted(failures, key=len)[: args.examples]:
        print(f"    {failure[:600]}")
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
