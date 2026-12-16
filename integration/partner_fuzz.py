# ruff: noqa: BLE001  (any python-snap7 exception, whatever its type, counts as a rejection)
"""Differential fuzzing of the Lean partner BSEND model against python-snap7's ``snap7.partner``.

BSEND data frames and acknowledgements built by python-snap7's own ``_build_partner_data_pdu``
and ``_build_partner_ack`` are mutated deterministically (byte replacement, insertion,
deletion, truncation and length-field changes) and read by the Lean oracle
(``s7-lean-decode``, kinds ``partner`` and ``partnerack``) and by python-snap7's
``_parse_partner_data_pdu`` and ``_parse_partner_ack``; USEND frames built by
``_build_partner_data_pdu_u`` (one to four data blocks) likewise, kind ``usend``:

* ``both-reject`` / ``both-accept-equal``  agreement;
* ``lean-rejects``    Lean refuses, python-snap7 accepts: the Lean decoder is strict, so
  this lists the malformed frames python-snap7 lets through (see the summary per reason);
* ``python-rejects``  python-snap7 refuses, Lean accepts;
* ``accept-different`` both accept but read different fields.

``python-rejects`` and ``accept-different`` are disagreements to explain. A frame python-snap7
reads as the other kind (USEND for ``partner``, BSEND for ``usend``) counts as a rejection. The acknowledgement parser of python-snap7 accepts almost
anything and returns (-1, -1) for what is not a BSEND acknowledgement; only accepted
acknowledgements with a known PDU reference are compared. Optional, local, not run in CI.

    lake build s7-lean-decode
    python integration/partner_fuzz.py [--seed 1] [--per-seed 400] [--examples 3]
"""

from __future__ import annotations

import argparse
import random
import subprocess
import sys
from collections import Counter, defaultdict
from pathlib import Path

from snap7.partner import Partner

ROOT = Path(__file__).resolve().parent.parent
DECODER = ROOT / ".lake" / "build" / "bin" / "s7-lean-decode"


class _Sequence:
    def __init__(self, start: int) -> None:
        self.value = start

    def _next_sequence(self) -> int:
        self.value = (self.value + 1) & 0xFFFF
        return self.value


def _partner(sequence: int) -> Partner:
    partner = Partner.__new__(Partner)
    partner.r_id = 0
    partner._protocol = _Sequence(sequence)  # type: ignore[assignment]
    return partner


def seed_frames(rng: random.Random) -> list[bytes]:
    frames = []
    for _ in range(12):
        partner = _partner(rng.randrange(1, 0xFFFF))
        size = rng.choice([0, 1, 2, 3, 17, 200])
        payload = bytes(rng.randrange(256) for _ in range(size))
        first = rng.random() < 0.5
        frame, _ = partner._build_partner_data_pdu(
            payload,
            0 if first else rng.randrange(1, 256),
            rng.randrange(1, 256),
            rng.randrange(0, 65535),
            rng.random() < 0.5,
            first,
            r_id=rng.randrange(0, 2**32),
        )
        frames.append(frame)
    return frames


def seed_acks(rng: random.Random) -> list[bytes]:
    partner = _partner(1)
    return [
        partner._build_partner_ack(rng.randrange(0, 0x10000), rng.randrange(0, 256))
        for _ in range(6)
    ]


def seed_usend(rng: random.Random) -> list[bytes]:
    frames = []
    for _ in range(12):
        count = rng.randint(1, 4)
        blocks = [
            bytes(rng.randrange(256) for _ in range(rng.choice([0, 1, 2, 3, 7, 40])))
            for _ in range(4)
        ]
        frames.append(
            _partner(1)._build_partner_data_pdu_u(
                *blocks, item_count=count, r_id=rng.randrange(0, 2**32)
            )
        )
    return frames


def mutate(frame: bytes, rng: random.Random) -> bytes:
    data = bytearray(frame)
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
        elif op == 4 and len(data) >= 10:
            # a section length in the S7 header or the data block length
            index = rng.choice([6, 7, 8, 9, 24, 25])
            if index < len(data):
                data[index] = (data[index] + rng.choice([-2, -1, 1, 2])) & 0xFF
        elif op == 4 and len(data) >= 24:
            # a USEND data block header: transport size, bit length or block count
            index = rng.choice([22, 23, 25, 26, 27])
            data[index] = (
                rng.choice([0, 1, 2, 3, 4, 5, 8, 0x09, 0xFF])
                if index != 23
                else rng.randrange(6)
            )
        elif len(data) > 23:
            data[rng.choice([17, 19, 21, 22, 23])] = rng.choice(
                [0, 1, 2, 0xFF, 0x09, 0x0A]
            )
    return bytes(data)


def python_frame(frame: bytes) -> str:
    try:
        (
            payload,
            _,
            _,
            _,
            r_id,
            pdu_ref,
            seq,
            du_ref,
            last,
            block_length,
            frame_type,
        ) = _partner(1)._parse_partner_data_pdu(frame)
    except Exception:
        return "reject"
    if frame_type != 0:
        return "usend"
    length = str(block_length) if seq == 0 else "-"
    fields = [
        pdu_ref,
        seq,
        du_ref,
        "1" if last == 0 else "0",
        r_id,
        length,
        payload.hex(),
    ]
    return "accept " + " ".join(str(field) for field in fields)


def python_usend(frame: bytes) -> str:
    try:
        p1, p2, p3, p4, r_id, pdu_ref, _, _, _, _, frame_type = _partner(
            1
        )._parse_partner_data_pdu(frame)
    except Exception:
        return "reject"
    if frame_type == 0:
        return "bsend"
    items = [p1, p2, p3, p4][:frame_type]
    return "accept " + " ".join(
        [str(pdu_ref), str(r_id)] + [(p or b"").hex() or "-" for p in items]
    )


def python_ack(frame: bytes) -> str:
    try:
        pdu_ref, sequence = _partner(1)._parse_partner_ack(frame)
    except Exception as error:
        message = str(error)
        if message.startswith("Partner ACK error: "):
            return f"ack-error {int(message.split()[-1], 16)}"
        return "reject"
    if pdu_ref == -1:
        return "reject"
    return f"accept {pdu_ref} {sequence} 0"


def lean_ack(answer: str) -> str:
    """python-snap7 raises for an acknowledgement with an error code; Lean returns the code."""
    fields = answer.split()
    if fields[0] == "accept" and fields[3] != "0":
        return f"ack-error {fields[3]}"
    return answer


def empty_following_unit(lean: str) -> bool:
    """A following data unit without payload, which python-snap7 never sends and refuses."""
    fields = lean.split()
    return fields[0] == "accept" and fields[6:7] == ["-"] and len(fields) == 7


def classify(lean: str, python: str) -> str:
    if lean == "reject" and python == "reject":
        return "both-reject"
    if lean == "reject":
        return (
            f"lean-rejects ({python})"
            if python in ("usend", "bsend")
            else "lean-rejects"
        )
    if python in ("reject", "usend", "bsend"):
        return "python-rejects"
    return "both-accept-equal" if lean == python else "accept-different"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--per-seed", type=int, default=400)
    parser.add_argument("--examples", type=int, default=3)
    args = parser.parse_args()
    rng = random.Random(args.seed)

    inputs: list[tuple[str, bytes]] = []
    for kind, seeds in (
        ("partner", seed_frames(rng)),
        ("partnerack", seed_acks(rng)),
        ("usend", seed_usend(rng)),
    ):
        for seed in seeds:
            inputs.append((kind, seed))
            inputs.extend((kind, mutate(seed, rng)) for _ in range(args.per_seed))

    request = "".join(f"{kind} {frame.hex() or '-'}\n" for kind, frame in inputs)
    answers = subprocess.run(
        [str(DECODER)], input=request, capture_output=True, text=True, check=True
    ).stdout.splitlines()
    if len(answers) != len(inputs):
        print(f"oracle answered {len(answers)} of {len(inputs)} lines", file=sys.stderr)
        return 2

    counts: Counter[str] = Counter()
    examples: defaultdict[str, list[str]] = defaultdict(list)
    unexplained = 0
    for (kind, frame), lean in zip(inputs, answers):
        if kind == "partner":
            python = python_frame(frame)
        elif kind == "usend":
            python = python_usend(frame)
        else:
            python = python_ack(frame)
            lean = lean_ack(lean)
        group = f"{kind}: {classify(lean, python)}"
        if group == "partner: python-rejects" and empty_following_unit(lean):
            group = "partner: python-rejects (empty following unit)"
        if kind == "partnerack" and group.endswith("lean-rejects"):
            group = "partnerack: lean-rejects (lenient ack parser)"
        counts[group] += 1
        if (
            group.endswith(("python-rejects", "accept-different"))
            or "ack-error" in group
        ):
            unexplained += 1
        examples[group].append(f"{frame.hex()}: lean {lean} | python {python}")

    print(f"{len(inputs)} inputs, seed {args.seed}")
    for group, count in sorted(counts.items()):
        print(f"  {group:48} {count}")
        if not group.endswith(("both-reject", "both-accept-equal")):
            for line in sorted(examples[group], key=len)[: args.examples]:
                print(f"      {line}")
    return 1 if unexplained else 0


if __name__ == "__main__":
    raise SystemExit(main())
