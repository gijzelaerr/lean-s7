# ruff: noqa: BLE001  (any python-snap7 exception, whatever its type, counts as a rejection)
"""Differential fuzzing of the Lean PPI frame model against python-snap7's ``snap7.ppi``.

Three kinds of input go to the Lean oracle (``s7-lean-decode``) and to python-snap7:

* ``ppiframe``: SC, SD1, SD2 and SD3 frames written by python-snap7's own ``encode_sd1/2/3``,
  mutated deterministically (byte replacement, insertion, deletion, truncation, length-byte
  and delimiter changes, often with the checksum repaired), read by ``decode_frame``;
* ``ppiread``: such frames followed by other bytes, read from a fake serial port by
  ``PPITransport._read_frame``, which must take exactly one frame and leave the rest, or fail
  the same way (timeout or protocol error) leaving the same bytes;
* ``ppiencode``: ``encode_sd1/2/3`` on random station addresses, control bytes and payload
  lengths, in and out of range.

Each input ends as ``both-reject``, ``both-accept-equal``, ``lean-rejects``,
``python-rejects`` or ``accept-different``; only the last three are disagreements.
Optional, local, not run in CI.

    lake build s7-lean-decode
    python integration/ppi_fuzz.py [--seed 1] [--per-seed 400] [--examples 3]
"""

from __future__ import annotations

import argparse
import random
import subprocess
import sys
from collections import Counter, defaultdict
from pathlib import Path

from snap7.error import S7ConnectionError, S7ProtocolError
from snap7.ppi import (
    PPIFrame,
    PPITransport,
    decode_frame,
    encode_sd1,
    encode_sd2,
    encode_sd3,
)

ROOT = Path(__file__).resolve().parent.parent
DECODER = ROOT / ".lake" / "build" / "bin" / "s7-lean-decode"


def _payload(rng: random.Random) -> bytes:
    return bytes(
        rng.randrange(256) for _ in range(rng.choice([0, 1, 2, 8, 17, 100, 246]))
    )


def seed_frames(rng: random.Random) -> list[bytes]:
    frames = [b"\xe5"]
    for _ in range(4):
        d, s, c = rng.randrange(127), rng.randrange(127), rng.randrange(256)
        frames.append(encode_sd1(d, s, c))
        frames.append(encode_sd2(d, s, c, _payload(rng)))
        frames.append(encode_sd3(d, s, c, bytes(rng.randrange(256) for _ in range(8))))
    return frames


def _repair(data: bytearray) -> None:
    """Recompute the checksum where the frame's shape says it is."""
    if len(data) < 3:
        return
    start = 4 if data[0] == 0x68 else 1
    if len(data) - 2 > start:
        data[-2] = sum(data[start:-2]) & 0xFF


def mutate(frame: bytes, rng: random.Random) -> bytes:
    data = bytearray(frame)
    for _ in range(rng.randint(1, 2)):
        op = rng.randrange(7)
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
            index = rng.choice([1, 2, 3])
            data[index] = (data[index] + rng.choice([-1, 1, 2])) & 0xFF
        elif op == 5 and data:
            data[rng.choice([0, len(data) - 1])] = rng.choice(
                [0x10, 0x68, 0xA2, 0xE5, 0x16, 0x00]
            )
        elif data:
            # an SD2 frame with a body of 250 to 255 bytes, which encode_sd2 refuses to write
            body = bytes(rng.randrange(256) for _ in range(rng.randint(247, 255)))
            data = (
                bytearray([0x68, len(body), len(body), 0x68]) + body + bytes([0, 0x16])
            )
        if rng.random() < 0.7:
            _repair(data)
    return bytes(data)


def _fields(frame: PPIFrame) -> list[str]:
    if frame.frame_type.name == "SC":
        return ["sc", "-", "-", "-", "-"]
    return [
        frame.frame_type.name.lower(),
        str(frame.destination),
        str(frame.source),
        str(frame.control),
        frame.payload.hex() or "-",
    ]


def python_frame(data: bytes) -> str:
    try:
        return " ".join(["accept", *_fields(decode_frame(data))])
    except Exception:
        return "reject"


class _Serial:
    def __init__(self, data: bytes) -> None:
        self.data = data

    def read(self, size: int = 1) -> bytes:
        chunk, self.data = self.data[:size], self.data[size:]
        return chunk

    def write(self, data: bytes) -> int:
        return len(data)

    def close(self) -> None:
        pass


def python_read(data: bytes) -> str:
    serial = _Serial(data)
    transport = PPITransport("fuzz", serial_port=serial)
    try:
        frame = transport._read_frame()
    except S7ConnectionError:
        return f"accept error timeout {serial.data.hex() or '-'}"
    except S7ProtocolError:
        return f"accept error protocol {serial.data.hex() or '-'}"
    return " ".join(["accept", *_fields(frame), serial.data.hex() or "-"])


def seed_encodes(
    rng: random.Random, count: int
) -> list[tuple[str, int, int, int, bytes]]:
    cases = []
    for _ in range(count):
        kind = rng.choice(["sd1", "sd2", "sd3"])
        station = [0, 1, 2, 125, 126, 127, 200, 255, -1]
        d = rng.choice(station) if rng.random() < 0.3 else rng.randrange(127)
        s = rng.choice(station) if rng.random() < 0.3 else rng.randrange(127)
        c = (
            rng.choice([0, 255, 256, -1, 1000])
            if rng.random() < 0.2
            else rng.randrange(256)
        )
        size = rng.choice([0, 1, 7, 8, 9, 100, 245, 246, 247, 250])
        cases.append((kind, d, s, c, bytes(rng.randrange(256) for _ in range(size))))
    return cases


def python_encode(kind: str, d: int, s: int, c: int, payload: bytes) -> str:
    try:
        if kind == "sd1":
            data = encode_sd1(d, s, c)
        elif kind == "sd2":
            data = encode_sd2(d, s, c, payload)
        else:
            data = encode_sd3(d, s, c, payload)
    except Exception:
        return "reject"
    return f"accept {data.hex()}"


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

    lines: list[str] = []
    expected: list[tuple[str, str, str]] = []
    for seed in seed_frames(rng):
        for frame in [seed, *(mutate(seed, rng) for _ in range(args.per_seed))]:
            lines.append(f"ppiframe {frame.hex() or '-'}")
            expected.append(("ppiframe", frame.hex(), python_frame(frame)))
            stream = frame + bytes(
                rng.randrange(256) for _ in range(rng.choice([0, 0, 1, 3, 20]))
            )
            lines.append(f"ppiread {stream.hex() or '-'}")
            expected.append(("ppiread", stream.hex(), python_read(stream)))
    for kind, d, s, c, payload in seed_encodes(rng, args.per_seed * 4):
        lines.append(f"ppiencode {kind} {d} {s} {c} {payload.hex() or '-'}")
        expected.append(
            (
                "ppiencode",
                f"{kind} {d} {s} {c} {payload.hex()}",
                python_encode(kind, d, s, c, payload),
            )
        )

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
    for (kind, text, python), lean in zip(expected, answers):
        group = f"{kind}: {classify(lean, python)}"
        counts[group] += 1
        examples[group].append(f"{text}: lean {lean} | python {python}")

    print(f"{len(lines)} inputs, seed {args.seed}")
    disagreements = 0
    for group, count in sorted(counts.items()):
        print(f"  {group:36} {count}")
        if not group.endswith(("both-reject", "both-accept-equal")):
            disagreements += count
            for line in sorted(examples[group], key=len)[: args.examples]:
                print(f"      {line}")
    return 1 if disagreements else 0


if __name__ == "__main__":
    raise SystemExit(main())
