# ruff: noqa: BLE001  (any python-snap7 exception, whatever its type, counts as the loop failing)
"""Differential fuzzing of the Lean BSEND reassembly model against python-snap7's receive loop.

``Partner.b_send`` itself, on a fake connection, splits random blocks for a small PDU and
records the data units it sends; the sequence is then mutated at the level of data units
(dropped, repeated or swapped units, a following unit sent first, a changed sequence number,
data-unit reference, block length or last-unit flag, a USEND frame in between), each unit
re-encoded by python-snap7's own ``_build_partner_data_pdu``. The frames go to the Lean oracle
(``s7-lean-decode``, kind ``bsendrecv``) and to python-snap7's ``Partner._b_recv_loop`` on a
fake connection, which records the acknowledgements and reports running out of frames. The
outcome (reassembled block, USEND, incomplete or error), the acknowledgements and the
sequence counter are compared:

* ``equal``       agreement;
* ``empty following unit``  python-snap7's parser refuses a following data unit without
  payload (its sender never makes one), which the strict decoder reads; explained;
* ``different``   to be explained.

Needs python-snap7 with gijzelaerr/python-snap7#1043 or later; point ``PYTHONPATH`` at a
python-snap7 checkout. Optional, local, not run in CI.

    lake build s7-lean-decode
    python integration/partner_sequence_fuzz.py [--seed 1] [--count 2000] [--examples 3]
"""

from __future__ import annotations

import argparse
import logging
import random
import subprocess
import sys
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

from snap7.partner import Partner

ROOT = Path(__file__).resolve().parent.parent
DECODER = ROOT / ".lake" / "build" / "bin" / "s7-lean-decode"


class _Sequence:
    def __init__(self) -> None:
        self.value = 0

    def _next_sequence(self) -> int:
        self.value = (self.value + 1) & 0xFFFF
        return self.value


class Exhausted(Exception):
    pass


class FakeConnection:
    def __init__(
        self, frames: list[bytes] | None = None, ack_sequence: int = 0
    ) -> None:
        self.frames = list(frames or [])
        self.sent: list[bytes] = []
        self.ack_sequence = ack_sequence
        self.socket = self

    def settimeout(self, timeout: float) -> None:
        pass

    def send_data(self, data: bytes) -> None:
        self.sent.append(bytes(data))

    def receive_data(self) -> bytes:
        if self.ack_sequence:
            # answer a data unit sent by b_send: echo its PDU reference
            last = self.sent[-1]
            return _partner()._build_partner_ack(
                int.from_bytes(last[4:6], "big"), self.ack_sequence
            )
        if not self.frames:
            raise Exhausted()
        return self.frames.pop(0)


def _partner() -> Partner:
    partner = Partner.__new__(Partner)
    partner.r_id = 0
    partner._protocol = _Sequence()  # type: ignore[assignment]
    partner.bsend_param_sequence = 1
    partner.du_ref_nr = 1
    partner.connected = True
    partner.send_errors = 0
    partner.bytes_sent = 0
    partner.last_error = 0
    partner._io_lock = __import__("threading").Lock()
    return partner


def sent_units(
    rng: random.Random, pdu: int, size: int, counter: int
) -> list[dict[str, Any]]:
    """What b_send sends for a block of ``size`` bytes, as unit fields."""
    partner = _partner()
    partner.pdu_length = pdu
    partner._send_data = bytes(rng.randrange(256) for _ in range(size))
    seq = counter + 1 if (counter + 1) % 256 else 1
    conn = FakeConnection(ack_sequence=seq % 256 or 1)
    partner._connection = conn  # type: ignore[assignment]
    partner.r_id = rng.randrange(2**32)
    partner.b_send()
    units = []
    for frame in conn.sent:
        units.append(
            {
                "seq": frame[17],
                "du": frame[18],
                "last": frame[19] == 0,
                "rid": int.from_bytes(frame[30:34], "big"),
                "length": int.from_bytes(frame[34:36], "big")
                if frame[17] == 0
                else None,
                "payload": frame[36:] if frame[17] == 0 else frame[34:],
            }
        )
    return units


def encode(unit: dict[str, Any]) -> bytes:
    partner = _partner()
    partner._protocol.value = rng_ref.randrange(0, 0xFFFE)  # type: ignore[attr-defined]
    first = unit["seq"] == 0
    frame, _ = partner._build_partner_data_pdu(
        unit["payload"],
        unit["seq"],
        unit["du"],
        unit["length"] or 0,
        unit["last"],
        first,
        r_id=unit["rid"],
    )
    return frame


rng_ref = random.Random(0)


def usend_frame(rng: random.Random) -> bytes:
    return _partner()._build_partner_data_pdu_u(
        bytes(rng.randrange(256) for _ in range(rng.randrange(5))), r_id=7
    )


def mutate(
    units: list[dict[str, Any]], rng: random.Random
) -> list[bytes | dict[str, Any]]:
    items: list[bytes | dict[str, Any]] = [dict(u) for u in units]
    for _ in range(rng.choice([0, 0, 1, 1, 2, 3])):
        op = rng.randrange(9)
        i = rng.randrange(len(items)) if items else 0
        unit = items[i] if items else None
        if op == 0 and items:
            del items[i]
        elif op == 1 and unit is not None:
            items.insert(i, dict(unit) if isinstance(unit, dict) else unit)
        elif op == 2 and len(items) > 1:
            j = rng.randrange(len(items))
            items[i], items[j] = items[j], items[i]
        elif op == 3 and isinstance(unit, dict):
            unit["seq"] = rng.choice([0, 1, 2, unit["seq"] + 1 & 0xFF])
            if unit["seq"] == 0 and unit["length"] is None:
                unit["length"] = rng.randrange(0, 400)
            if unit["seq"] != 0:
                unit["length"] = None
        elif op == 4 and isinstance(unit, dict) and unit["length"] is not None:
            unit["length"] = max(0, unit["length"] + rng.choice([-2, -1, 1, 5]))
        elif op == 5 and isinstance(unit, dict):
            unit["last"] = not unit["last"]
        elif op == 6 and isinstance(unit, dict):
            unit["du"] = rng.randrange(1, 256)
        elif op == 7:
            items.insert(i, usend_frame(rng))
        elif op == 8 and isinstance(unit, dict):
            unit["payload"] = unit["payload"][: rng.randrange(len(unit["payload"]) + 1)]
    return items


def python_verdict(frames: list[bytes], counter: int) -> str:
    partner = _partner()
    partner.bsend_param_sequence = counter
    conn = FakeConnection(frames)
    try:
        received, _, _, _, _, frame_type, _ = partner._b_recv_loop(conn)  # type: ignore[arg-type]
        outcome = ("block:" + (received.hex() or "-")) if frame_type == 0 else "usend"
    except Exhausted:
        outcome = "incomplete"
    except Exception:
        return "accept error"
    acks = (
        ",".join(f"{int.from_bytes(a[4:6], 'big')}.{a[17]}" for a in conn.sent) or "-"
    )
    return f"accept {outcome} {acks} {partner.bsend_param_sequence}"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--count", type=int, default=2000)
    parser.add_argument("--examples", type=int, default=3)
    args = parser.parse_args()
    logging.disable(logging.CRITICAL)
    rng = random.Random(args.seed)
    rng_ref.seed(args.seed)
    cases = []
    for _ in range(args.count):
        pdu = rng.choice([40, 50, 64, 100, 240])
        size = rng.choice([0, 1, 3, 4, 5, 6, 15, 16, 30, 66, 200, 400])
        counter = rng.choice([0, 1, 2, 254, 255, rng.randrange(256)])
        units = sent_units(rng, pdu, size, counter)
        frames = [x if isinstance(x, bytes) else encode(x) for x in mutate(units, rng)]
        cases.append((frames, counter))
    request = "".join(
        f"bsendrecv {c} {','.join(f.hex() for f in fs) or '-'}\n" for fs, c in cases
    )
    answers = subprocess.run(
        [str(DECODER)], input=request, capture_output=True, text=True, check=True
    ).stdout.splitlines()
    if len(answers) != len(cases):
        print(f"oracle answered {len(answers)} of {len(cases)} lines", file=sys.stderr)
        return 2
    counts: Counter[str] = Counter()
    examples: defaultdict[str, list[str]] = defaultdict(list)
    for (frames, counter), lean in zip(cases, answers):
        python = python_verdict(frames, counter)
        outcome = python.split()[1] if python != "reject" else "reject"
        kind = outcome.split(":")[0]
        group = ("equal" if lean == python else "different") + f" ({kind})"
        if group == "different (error)" and any(
            len(f) == 34 and f[1] == 7 and f[17] != 0 for f in frames
        ):
            group = "empty following unit"
        counts[group] += 1
        examples[group].append(
            f"counter {counter}, {len(frames)} frames: lean {lean[:200]} | python {python[:200]}"
        )
    print(f"{len(cases)} frame sequences, seed {args.seed}")
    for group, count in sorted(counts.items()):
        print(f"  {group:28} {count}")
        if group.startswith("different"):
            for line in examples[group][: args.examples]:
                print(f"      {line}")
    return 1 if any(g.startswith("different") for g in counts) else 0


if __name__ == "__main__":
    raise SystemExit(main())
