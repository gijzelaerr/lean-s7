# ruff: noqa: BLE001  (any python-snap7 exception, whatever its type, counts as a rejection)
"""Differential fuzzing of the Lean diagnostic-buffer model against python-snap7.

SZL 0x00A0 payloads, as python-snap7's ``read_szl()`` returns them (``LENTHDR``, ``N_DR``,
then the records), are built from random records and mutated deterministically (byte
replacement, insertion, deletion, truncation and header changes). The Lean oracle
(``s7-lean-decode``, kind ``diagbuf``) and python-snap7's ``diagnostic_buffer_records`` and
``Client._parse_diagnostic_buffer`` read each one:

* ``both-reject`` / ``both-accept-equal``  agreement;
* ``lean-rejects``    Lean refuses, python-snap7 accepts: python-snap7 ignores bytes after
  the announced records, which the strict SZL decoder refuses;
* ``python-rejects``  python-snap7 refuses, Lean accepts;
* ``accept-different`` both accept but read different entries.

Event IDs and information bytes are compared as they are; python-snap7 turns the time stamp
into a ``datetime`` (or ``None``), so the Lean time-stamp bytes are compared through the same
conversion. Needs python-snap7 with gijzelaerr/python-snap7#1041. Optional, local, not run in CI.

    lake build s7-lean-decode
    python integration/diagnostic_fuzz.py [--seed 1] [--per-seed 400] [--examples 3]
"""

from __future__ import annotations

import argparse
import random
import struct
import subprocess
import sys
from collections import Counter, defaultdict
from pathlib import Path

from snap7.client import Client
from snap7.szl import diagnostic_buffer_records
from snap7.type import S7SZL

ROOT = Path(__file__).resolve().parent.parent
DECODER = ROOT / ".lake" / "build" / "bin" / "s7-lean-decode"


def bcd(value: int) -> int:
    return (value // 10) * 16 + value % 10


def record(rng: random.Random) -> bytes:
    timestamp = bytes(
        [
            bcd(rng.randrange(100)),
            bcd(rng.randint(1, 12)),
            bcd(rng.randint(1, 28)),
            bcd(rng.randrange(24)),
            bcd(rng.randrange(60)),
            bcd(rng.randrange(60)),
            bcd(rng.randrange(100)),
            rng.randrange(256),
        ]
    )
    if rng.random() < 0.2:
        timestamp = bytes(rng.randrange(256) for _ in range(8))
    info = bytes(rng.randrange(256) for _ in range(10))
    return struct.pack(">H", rng.randrange(0x10000)) + info + timestamp


def seed_payloads(rng: random.Random) -> list[bytes]:
    payloads = []
    for count in (0, 1, 2, 3, 10):
        records = b"".join(record(rng) for _ in range(count))
        payloads.append(struct.pack(">HH", 20, count) + records)
    return payloads


def mutate(payload: bytes, rng: random.Random) -> bytes:
    data = bytearray(payload)
    for _ in range(rng.randint(1, 2)):
        op = rng.randrange(6)
        position = rng.randrange(len(data) + 1)
        if op == 0 and data:
            data[min(position, len(data) - 1)] = rng.randrange(256)
        elif op == 1:
            data.insert(position, rng.randrange(256))
        elif op == 2 and data:
            del data[min(position, len(data) - 1)]
        elif op == 3:
            del data[position:]
        elif op == 4 and len(data) >= 4:
            index = rng.randrange(4)
            data[index] = (data[index] + rng.choice([-2, -1, 1, 2])) & 0xFF
        else:
            data.extend(record(rng)[: rng.choice([20, 20, 7])])
    return bytes(data)


def szl_of(payload: bytes) -> S7SZL:
    szl = S7SZL()
    szl.Header.LengthDR = len(payload)
    for index, byte in enumerate(payload):
        szl.Data[index] = byte
    return szl


def python_entries(payload: bytes) -> str:
    try:
        entries = Client._parse_diagnostic_buffer(
            diagnostic_buffer_records(szl_of(payload))
        )
    except Exception:
        return "reject"
    fields = [f"{e['event_id']}:{e['info']}:{e['timestamp']}" for e in entries]
    return " ".join(["accept", *fields])


def lean_entries(answer: str) -> str:
    """The Lean answer with each time stamp converted as python-snap7 converts it."""
    fields = answer.split()
    if fields[0] != "accept":
        return answer
    converted = []
    for field in fields[1:]:
        event_id, info, timestamp = field.split(":")
        try:
            value = Client._parse_bcd_timestamp(bytes.fromhex(timestamp))
        except Exception:
            value = None
        converted.append(f"{event_id}:{info}:{value}")
    return " ".join(["accept", *converted])


def trailing_bytes(payload: bytes) -> bool:
    """More bytes than the header announces, which python-snap7 ignores."""
    if len(payload) < 4:
        return False
    _, count = struct.unpack(">HH", payload[:4])
    return len(payload) > 4 + 20 * count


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
    parser.add_argument("--per-seed", type=int, default=400)
    parser.add_argument("--examples", type=int, default=3)
    args = parser.parse_args()
    rng = random.Random(args.seed)

    inputs: list[bytes] = []
    for seed in seed_payloads(rng):
        inputs.append(seed)
        inputs.extend(mutate(seed, rng) for _ in range(args.per_seed))

    request = "".join(f"diagbuf {payload.hex() or '-'}\n" for payload in inputs)
    answers = subprocess.run(
        [str(DECODER)], input=request, capture_output=True, text=True, check=True
    ).stdout.splitlines()
    if len(answers) != len(inputs):
        print(f"oracle answered {len(answers)} of {len(inputs)} lines", file=sys.stderr)
        return 2

    counts: Counter[str] = Counter()
    examples: defaultdict[str, list[str]] = defaultdict(list)
    unexplained = 0
    for payload, answer in zip(inputs, answers):
        lean = lean_entries(answer)
        python = python_entries(payload)
        group = classify(lean, python)
        if group == "lean-rejects" and trailing_bytes(payload):
            group = "lean-rejects (bytes after the announced records)"
        counts[group] += 1
        if group in ("python-rejects", "accept-different", "lean-rejects"):
            unexplained += 1
        examples[group].append(f"{payload.hex()}: lean {lean} | python {python}")

    print(f"{len(inputs)} inputs, seed {args.seed}")
    for group, count in sorted(counts.items()):
        print(f"  {group:52} {count}")
        if not group.startswith(("both-reject", "both-accept-equal")):
            for line in sorted(examples[group], key=len)[: args.examples]:
                print(f"      {line[:300]}")
    return 1 if unexplained else 0


if __name__ == "__main__":
    raise SystemExit(main())
