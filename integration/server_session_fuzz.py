"""Differential fuzzing of the Lean server session model against python-snap7's ``_handle_client``.

Each case is the whole byte stream one client sends over TCP: a COTP connection request (with
or without TSAPs, TPDU sizes in and out of range, odd lengths and parameters, sometimes broken),
then S7 jobs from ``server_fuzz.py`` in data frames, split into fragments at random, with
disconnect requests, other COTP types, bad TPKT versions and lengths, and truncation mixed in.
python-snap7's ``Server._handle_client`` reads the stream from a socket stand-in that hands it
out in pieces of random size and then reports the client gone, and the Lean oracle
(``s7-lean-decode``, kind ``serversession``) gets the same bytes; everything the server sends back, and the CPU state and
areas at the end, must be the same. Optional, local, not run in CI.

    lake build s7-lean-decode
    python integration/server_session_fuzz.py [--seed 1] [--count 300] [--examples 3]
"""

from __future__ import annotations

import argparse
import datetime as datetime_module
import logging
import random
import struct
import subprocess
import sys
from collections import Counter, defaultdict

from server_fuzz import (
    DECODER,
    _areas,
    _clock_text,
    _FixedClock,
    _show,
    control_job,
    job,
    mutate,
    new_server,
    userdata_job,
)
from snap7.datatypes import S7Area
from snap7.s7protocol import S7Protocol

ADDRESS = ("127.0.0.1", 1)


def tpkt(payload: bytes) -> bytes:
    return struct.pack(">BBH", 3, 0, len(payload) + 4) + payload


def connection_request(rng: random.Random) -> bytes:
    params = b""
    if rng.random() < 0.8:
        params += bytes([0xC0, 1, rng.choice([7, 9, 10, 13, 14, 6])])
    if rng.random() < 0.8:
        params += bytes([0xC1, 2, 0x01, 0x00])
    if rng.random() < 0.8:
        called = bytes(
            rng.randrange(256) for _ in range(rng.choice([2, 2, 0, 28, 120]))
        )
        params += bytes([0xC2, len(called)]) + called
    if rng.random() < 0.2:
        params += (
            bytes([rng.choice([0xC0, 0xC1, 0xC9]), rng.choice([1, 3, 200])]) + b"\x0b"
        )
    if rng.random() < 0.1:
        params += bytes([0xC2, 200]) + bytes(200) + bytes([0xC1, 120]) + bytes(120)
    header = bytes(
        [(6 + len(params)) % 256, rng.choice([0xE0, 0xE0, 0xE0, 0xD0])]
    ) + struct.pack(">HHB", 0, rng.randrange(0x10000), 0)
    return tpkt(header + params)


def data_frames(rng: random.Random, pdu: bytes) -> bytes:
    pieces = []
    rest = pdu
    while len(rest) > 0 and rng.random() < 0.3:
        cut = rng.randrange(len(rest))
        pieces.append(rest[:cut])
        rest = rest[cut:]
    pieces.append(rest)
    out = b""
    for i, piece in enumerate(pieces):
        eot = 0x80 if i == len(pieces) - 1 else rng.choice([0x00, 0x01])
        out += tpkt(bytes([2, 0xF0, eot]) + piece)
    return out


def odd_frame(rng: random.Random) -> bytes:
    kind = rng.randrange(5)
    if kind == 0:
        return tpkt(bytes([6, 0x80, 0, 0, 0, 1, 0]))  # disconnect request
    if kind == 1:
        return tpkt(bytes([2, rng.choice([0xE0, 0xD0, 0x70]), 0x80]) + b"\x32")
    if kind == 2:
        return bytes([rng.choice([2, 4]), 0, 0, 8]) + bytes(4)
    if kind == 3:
        return bytes([3, 0, 0, rng.choice([0, 3, 4, 5, 6])]) + bytes([2, 0xF0])
    return tpkt(bytes([rng.choice([1, 2, 5]), 0xF0, 0x80]))


def stream(rng: random.Random, areas: list[tuple[int, int, bool, bytes]]) -> bytes:
    out = connection_request(rng)
    protocol = S7Protocol()
    protocol.sequence = rng.randrange(0x10000)
    for _ in range(rng.randint(0, 6)):
        roll = rng.random()
        if roll < 0.08:
            out += odd_frame(rng)
            continue
        if roll < 0.3:
            pdu = control_job(rng, areas, protocol)
        elif roll < 0.5:
            pdu = userdata_job(rng, protocol)
        else:
            pdu = job(rng, areas, protocol)
        if rng.random() < 0.1:
            pdu = mutate(pdu, rng)
        out += data_frames(rng, pdu)
    if rng.random() < 0.1:
        out = mutate(out, rng)
    if rng.random() < 0.1:
        out = out[: rng.randrange(len(out) + 1)]
    return out


class StreamSocket:
    """The server's end of a TCP connection whose client sent ``data`` and then closed its side."""

    def __init__(self, data: bytes, rng: random.Random) -> None:
        self.data = data
        self.position = 0
        self.sent = bytearray()
        self.rng = rng

    def settimeout(self, timeout: float | None) -> None:
        pass

    def recv(self, size: int) -> bytes:
        size = min(
            size, self.rng.randint(1, 64)
        )  # TCP may deliver any part of what is asked for
        chunk = self.data[self.position : self.position + size]
        self.position += len(chunk)
        return chunk

    def sendall(self, data: bytes) -> None:
        self.sent.extend(data)

    def close(self) -> None:
        pass


def python_session(
    cpu: int, areas: list[tuple[int, int, bool, bytes]], data: bytes, rng: random.Random
) -> str:
    server = new_server(cpu, areas)
    server.running = True
    connection = StreamSocket(data, rng)
    server._handle_client(connection, ADDRESS)  # type: ignore[arg-type]
    after = [
        (c, i, ro, bytes(server.memory_areas[(S7Area(c), i)])) for c, i, ro, _ in areas
    ]
    return (
        f"accept {connection.sent.hex() or '-'} {int(server.cpu_state)} {_show(after)}"
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--count", type=int, default=300)
    parser.add_argument("--examples", type=int, default=3)
    args = parser.parse_args()
    logging.disable(logging.CRITICAL)
    rng = random.Random(args.seed)
    datetime_module.datetime = _FixedClock  # type: ignore[misc]

    lines: list[str] = []
    expected: list[str] = []
    for _ in range(args.count):
        areas = _areas(rng)
        cpu = rng.choice([0, 4, 8])
        _FixedClock.reading = datetime_module.datetime(  # noqa: DTZ001  (naive, like the server's now())
            rng.randint(1990, 2089), rng.randint(1, 12), rng.randint(1, 28), 12, 0, 0, 0
        )
        data = stream(rng, areas)
        lines.append(
            f"serversession {cpu} {_clock_text(_FixedClock.reading)} {_show(areas)} {data.hex() or '-'}"
        )
        expected.append(python_session(cpu, areas, data, rng))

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
    for line, python, lean in zip(lines, expected, answers):
        group = (
            "different"
            if python != lean
            else ("equal (nothing sent)" if python.split()[1] == "-" else "equal")
        )
        counts[group] += 1
        examples[group].append(f"{line}: lean {lean} | python {python}")

    print(f"{len(lines)} sessions, seed {args.seed}")
    for group, count in sorted(counts.items()):
        print(f"  {group:24} {count}")
        if group == "different":
            for example in sorted(examples[group], key=len)[: args.examples]:
                print(f"      {example}")
    return 1 if counts["different"] else 0


if __name__ == "__main__":
    raise SystemExit(main())
