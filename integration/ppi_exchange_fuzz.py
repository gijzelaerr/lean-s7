# ruff: noqa: BLE001  (any python-snap7 exception, whatever its type, counts as a rejection)
"""Differential fuzzing of the Lean PPI exchange and S7-200 requests against python-snap7.

Two kinds of input go to the Lean oracle (``s7-lean-decode``) and to python-snap7:

* ``ppiexchange``: ``PPITransport.exchange`` on a fake serial port whose input is a random
  sequence of SC acknowledgements, SD2 replies (to this master or not), SD1 and SD3 frames,
  corrupted frames and stray bytes, cut short at random; the frames written, the outcome
  (payload or exception class) and the bytes left on the port must be the same;
* ``ppireq``: ``PPIClient.read_area`` and ``write_area`` on every area with random starts,
  counts, data and PDU lengths, through a fake transport that records the S7 PDU; the PDU or
  the refusal must be the same.

Optional, local, not run in CI.

    lake build s7-lean-decode
    python integration/ppi_exchange_fuzz.py [--seed 1] [--count 3000] [--examples 3]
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
    PPIArea,
    PPIClient,
    PPITransport,
    encode_sd1,
    encode_sd2,
    encode_sd3,
)

ROOT = Path(__file__).resolve().parent.parent
DECODER = ROOT / ".lake" / "build" / "bin" / "s7-lean-decode"
AREAS = {
    "s": PPIArea.S,
    "sm": PPIArea.SM,
    "ai": PPIArea.AI,
    "aq": PPIArea.AQ,
    "i": PPIArea.I,
}
AREAS |= {
    "q": PPIArea.Q,
    "m": PPIArea.M,
    "v": PPIArea.V,
    "c": PPIArea.C,
    "t": PPIArea.T,
}


class _Serial:
    def __init__(self, data: bytes) -> None:
        self.data = data
        self.writes: list[bytes] = []

    def read(self, size: int = 1) -> bytes:
        chunk, self.data = self.data[:size], self.data[size:]
        return chunk

    def write(self, data: bytes) -> int:
        self.writes.append(bytes(data))
        return len(data)

    def close(self) -> None:
        pass


def _piece(rng: random.Random, station: int, local: int) -> bytes:
    kind = rng.randrange(8)
    payload = bytes(rng.randrange(256) for _ in range(rng.choice([0, 1, 5, 30])))
    if kind <= 2:
        return b"\xe5"
    if kind <= 4:
        to, frm = (
            (local, station)
            if rng.random() < 0.8
            else (rng.randrange(127), rng.randrange(127))
        )
        return encode_sd2(to, frm, rng.randrange(256), payload)
    if kind == 5:
        return encode_sd1(rng.randrange(127), rng.randrange(127), rng.randrange(256))
    if kind == 6:
        return encode_sd3(local, station, 0x08, bytes(8))
    frame = bytearray(encode_sd2(local, station, 0x08, payload))
    frame[rng.randrange(len(frame))] ^= 1 << rng.randrange(8)
    return bytes(frame) if rng.random() < 0.7 else bytes([rng.randrange(256)])


def exchange_case(rng: random.Random) -> tuple[int, int, int, bytes, bytes]:
    station, local = rng.randrange(127), rng.randrange(127)
    retries = rng.choice([1, 1, 2, 3])
    pdu = bytes(
        rng.randrange(256) for _ in range(rng.choice([0, 3, 24, 100, 246, 247]))
    )
    stream = b"".join(_piece(rng, station, local) for _ in range(rng.randrange(8)))
    if rng.random() < 0.3:
        stream = stream[: rng.randrange(len(stream) + 1)]
    return station, local, retries, pdu, stream


def python_exchange(
    station: int, local: int, retries: int, pdu: bytes, stream: bytes
) -> str:
    serial = _Serial(stream)
    transport = PPITransport(
        "fuzz",
        station=station,
        local_station=local,
        retries=retries,
        serial_port=serial,
    )
    try:
        result = "ok:" + (transport.exchange(pdu).hex() or "-")
    except S7ConnectionError:
        result = "connection"
    except S7ProtocolError:
        result = "protocol"
    except ValueError:
        result = "value"
    writes = ",".join(w.hex() for w in serial.writes) or "-"
    return f"accept {writes} {result} {serial.data.hex() or '-'}"


class _Captured(Exception):
    pass


class _Transport:
    def __init__(self) -> None:
        self.pdu = b""

    def open(self) -> None:
        pass

    def close(self) -> None:
        pass

    def exchange(self, pdu: bytes) -> bytes:
        self.pdu = pdu
        raise _Captured


def request_case(rng: random.Random) -> tuple[str, int, str, int, str, int]:
    op = rng.choice(["read", "write"])
    area = rng.choice(list(AREAS))
    start = (
        rng.choice([0, 1, 100, 0x1FFFFF, 0x200000, 0xFFFFFF, 0x1000000])
        if rng.random() < 0.3
        else rng.randrange(4096)
    )
    pdu = rng.choice([0, 18, 20, 26, 36, 100, 240, 246])
    ref = rng.randrange(0x10000)
    if op == "read":
        arg = str(rng.choice([0, 1, 2, 3, 7, 100, 113, 114, 228, 229]))
    else:
        arg = (
            bytes(
                rng.randrange(256)
                for _ in range(rng.choice([0, 1, 2, 3, 64, 205, 211, 212]))
            ).hex()
            or "-"
        )
    return op, ref, area, start, arg, pdu


def python_request(op: str, ref: int, area: str, start: int, arg: str, pdu: int) -> str:
    transport = _Transport()
    client = PPIClient("fuzz", transport=transport)
    client.connected = True
    client.pdu_length = pdu
    client.protocol.sequence = (ref - 1) & 0xFFFF
    try:
        if op == "read":
            client.read_area(AREAS[area], start, int(arg))
        else:
            client.write_area(
                AREAS[area], start, bytes.fromhex("" if arg == "-" else arg)
            )
    except _Captured:
        return f"accept {transport.pdu.hex()}"
    except Exception:
        return "reject"
    return "reject"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--count", type=int, default=3000)
    parser.add_argument("--examples", type=int, default=3)
    args = parser.parse_args()
    rng = random.Random(args.seed)

    lines: list[str] = []
    expected: list[tuple[str, str]] = []
    for _ in range(args.count):
        station, local, retries, pdu, stream = exchange_case(rng)
        line = f"ppiexchange {station} {local} {retries} {pdu.hex() or '-'} {stream.hex() or '-'}"
        lines.append(line)
        expected.append((line, python_exchange(station, local, retries, pdu, stream)))
        op, ref, area, start, arg, size = request_case(rng)
        line = f"ppireq {op} {ref} {area} {start} {arg} {size}"
        lines.append(line)
        expected.append((line, python_request(op, ref, area, start, arg, size)))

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
    for (line, python), lean in zip(expected, answers):
        kind = line.split()[0]
        if lean == python:
            group = (
                f"{kind}: equal ({python.split()[2].split(':')[0]})"
                if kind == "ppiexchange"
                else f"{kind}: equal"
            )
        else:
            group = f"{kind}: different"
        counts[group] += 1
        examples[group].append(f"{line}: lean {lean} | python {python}")

    print(f"{len(lines)} inputs, seed {args.seed}")
    disagreements = 0
    for group, count in sorted(counts.items()):
        print(f"  {group:36} {count}")
        if group.endswith("different"):
            disagreements += count
            for example in sorted(examples[group], key=len)[: args.examples]:
                print(f"      {example}")
    return 1 if disagreements else 0


if __name__ == "__main__":
    raise SystemExit(main())
