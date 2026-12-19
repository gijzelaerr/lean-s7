# ruff: noqa: BLE001  (any pnio-dcp exception, whatever its type, counts as an error)
"""Differential fuzzing of the Lean PROFINET DCP Identify model against pnio-dcp and python-snap7.

python-snap7's ``snap7.discovery`` sends DCP Identify requests and reads the answers through the
``pnio-dcp`` package. Two kinds of input go to the Lean oracle (``s7-lean-decode``) and to it:

* ``dcpidentify``: the request pnio-dcp's ``DCP`` sends (its private ``__send_request``, as
  ``identify_all`` and ``identify`` call it, on a fake socket) for random addresses and xids;
* ``dcpresponse``: Identify responses with name of station, IP, device family, device ID and
  other blocks, odd-length values, Ethernet padding, other destinations and xids, mutated
  (byte replacement, insertion, deletion, truncation, length changes), read by pnio-dcp's
  private ``__parse_raw_packet`` and turned into python-snap7's ``Device``.

Each response ends as ``equal`` (the same device, or both ignoring the frame), ``lean-rejects``
(the strict Lean decoder refuses what pnio-dcp reads or python-snap7 drops; listed per reason),
``python-error`` (pnio-dcp raises, which ended python-snap7's whole discovery before
gijzelaerr/python-snap7#1052; since then python-snap7 drops such a frame) or ``different`` (both
read a device, not the same one). pnio-dcp reads blocks only while more than
six bytes of data are left, so it skips a final block that holds BlockInfo alone (an empty name, say);
those are grouped apart. Every other ``different`` and a Lean device that pnio-dcp ignores are
disagreements. Run in CI by ``fuzz_all.py``; needs ``pip install pnio-dcp``.

    lake build s7-lean-decode
    python integration/discovery_fuzz.py [--seed 1] [--count 3000] [--examples 3]
"""

from __future__ import annotations

import argparse
import random
import socket
import struct
import subprocess
import sys
from collections import Counter, defaultdict
from pathlib import Path

from pnio_dcp.pnio_dcp import DCP
from snap7 import discovery
from snap7.discovery import Device

ROOT = Path(__file__).resolve().parent.parent
DECODER = ROOT / ".lake" / "build" / "bin" / "s7-lean-decode"


def _mac(data: bytes) -> str:
    return ":".join(f"{b:02x}" for b in data)


class _Socket:
    def __init__(self) -> None:
        self.sent: list[bytes] = []

    def send(self, data: bytes) -> None:
        self.sent.append(bytes(data))


def _dcp(mac: bytes, xid: int) -> DCP:
    dcp = DCP.__new__(DCP)
    dcp.src_mac = _mac(mac)
    dcp._DCP__xid = xid  # type: ignore[attr-defined]
    dcp._DCP__socket = _Socket()  # type: ignore[attr-defined]
    return dcp


def python_identify(dst: bytes, src: bytes, xid: int) -> str:
    dcp = _dcp(src, xid - 1)
    try:
        dcp._DCP__send_request(_mac(dst), 0xFEFE, 5, 0xFF, 0xFF, response_delay=0x80)  # type: ignore[attr-defined]
    except Exception:
        return "reject"
    return f"accept {dcp._DCP__socket.sent[0].hex()}"  # type: ignore[attr-defined]


def _block(opt: int, subopt: int, value: bytes) -> bytes:
    data = struct.pack(">BBH", opt, subopt, len(value)) + value
    return data + (b"\x00" if len(value) % 2 else b"")


def _text(rng: random.Random) -> bytes:
    return rng.choice(
        [
            b"plc-1",
            b"plc_s71500",
            b"cpu",
            b"",
            "stätion".encode(),
            b"\xff\xfe",
            b"name\x00\x00",
            b"x" * 41,
        ]
    )


def response(rng: random.Random, mac: bytes, xid: int) -> bytes:
    blocks = []
    for _ in range(rng.randrange(5)):
        kind = rng.randrange(6)
        status = b"\x00\x00" if rng.random() < 0.8 else bytes([0, rng.randrange(256)])
        if kind == 0:
            blocks.append(_block(2, 2, status + _text(rng)))
        elif kind == 1:
            blocks.append(
                _block(
                    1,
                    2,
                    status
                    + bytes(
                        rng.randrange(256)
                        for _ in range(rng.choice([12, 12, 12, 8, 14]))
                    ),
                )
            )
        elif kind == 2:
            blocks.append(
                _block(
                    2, 1, status + rng.choice([b"S7-1500", b"S7-1200", b"ET200SP\x00"])
                )
            )
        elif kind == 3:
            blocks.append(_block(2, 3, status + b"\x00\x2a\x01\x0e"))
        elif kind == 4:
            blocks.append(_block(2, 5, status + b"\x02\x02\x01\x02"))
        else:
            blocks.append(
                _block(
                    rng.randrange(256),
                    rng.randrange(256),
                    status + bytes(rng.randrange(3)),
                )
            )
    data = b"".join(blocks)
    dst = mac if rng.random() < 0.85 else bytes(rng.randrange(256) for _ in range(6))
    xid_sent = xid if rng.random() < 0.85 else (xid + 1) & 0xFFFFFFFF
    src = bytes(rng.randrange(256) for _ in range(6))
    frame = (
        dst
        + src
        + b"\x88\x92"
        + struct.pack(">HBBIHH", 0xFEFF, 5, 1, xid_sent, 0, len(data))
        + data
    )
    if rng.random() < 0.6 and len(frame) < 60:
        frame += bytes(60 - len(frame))
    return frame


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
        elif op == 4 and len(data) >= 26:
            index = rng.choice([14, 15, 16, 17, 22, 23, 24, 25, 28, 29])
            if index < len(data):
                data[index] = (data[index] + rng.choice([-2, -1, 1, 2])) & 0xFF
        else:
            data += bytes(rng.randrange(256) for _ in range(rng.randrange(1, 4)))
    return bytes(data)


def _ip(text: str) -> str:
    return socket.inet_aton(text).hex() if text else "-"


def python_response(mac: bytes, xid: int, frame: bytes) -> str:
    dcp = _dcp(mac, xid)
    # Since gijzelaerr/python-snap7#1052 discover() and identify() drop a frame pnio-dcp raises on
    # instead of failing; an older python-snap7 has no such guard and pnio-dcp's error ends discovery.
    guard = getattr(discovery, "_skip_malformed_frames", None)
    if guard is not None:
        guard(dcp)
    try:
        raw = dcp._DCP__parse_raw_packet(frame, False)  # type: ignore[attr-defined]
    except Exception as exc:
        return f"error {type(exc).__name__}"
    if raw is None:
        return "accept ignored"
    device = Device(
        raw.name_of_station, raw.IP, raw.MAC, raw.netmask, raw.gateway, raw.family
    )
    fields = [
        device.name.encode().hex() or "-",
        _ip(device.ip),
        _ip(device.netmask),
        _ip(device.gateway),
        device.family.encode().hex() or "-",
        device.mac.replace(":", "") or "-",
    ]
    return " ".join(["accept device", *fields])


def _final_status_only_block(frame: bytes) -> bool:
    """Whether the last DCP block is BlockInfo alone (6 bytes), which pnio-dcp's ``length > 6`` loop skips."""
    data = frame[26 : 26 + int.from_bytes(frame[24:26], "big")]
    last = 0
    while last + 4 <= len(data):
        size = 4 + int.from_bytes(data[last + 2 : last + 4], "big")
        if last + size + (size % 2) >= len(data):
            return size == 6
        last += size + (size % 2)
    return False


def classify(lean: str, python: str, frame: bytes) -> str:
    if lean == python:
        return "equal"
    if (
        lean.startswith("accept device")
        and python.startswith("accept device")
        and _final_status_only_block(frame)
    ):
        return "different (pnio-dcp skips a final block with BlockInfo only)"
    if python.startswith("error"):
        return f"python-error ({python.split()[1]}, lean {lean.split()[0]} {lean.split()[1] if ' ' in lean else ''})".strip()
    if lean == "reject":
        return (
            "lean-rejects (pnio-dcp ignores it)"
            if python == "accept ignored"
            else "lean-rejects (pnio-dcp reads it)"
        )
    if lean.startswith("accept device") and python == "accept ignored":
        return "python-ignores"
    return "different"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--count", type=int, default=3000)
    parser.add_argument("--examples", type=int, default=3)
    args = parser.parse_args()
    rng = random.Random(args.seed)

    lines: list[str] = []
    expected: list[tuple[str, str]] = []
    for _ in range(args.count // 10):
        dst = (
            bytes.fromhex("010ecf000000")
            if rng.random() < 0.5
            else bytes(rng.randrange(256) for _ in range(6))
        )
        src = bytes(rng.randrange(256) for _ in range(6))
        xid = rng.randrange(1, 2**32)
        line = f"dcpidentify {dst.hex()} {src.hex()} {xid}"
        lines.append(line)
        expected.append((line, python_identify(dst, src, xid)))
    for _ in range(args.count):
        mac = bytes(rng.randrange(256) for _ in range(6))
        xid = rng.randrange(1, 2**32)
        frame = response(rng, mac, xid)
        if rng.random() < 0.7:
            frame = mutate(frame, rng)
        line = f"dcpresponse {mac.hex()} {xid} {frame.hex() or '-'}"
        lines.append(line)
        expected.append((line, python_response(mac, xid, frame)))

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
        frame = (
            bytes.fromhex(line.split()[3])
            if line.startswith("dcpresponse") and line.split()[3] != "-"
            else b""
        )
        group = f"{line.split()[0]}: {classify(lean, python, frame)}"
        counts[group] += 1
        examples[group].append(f"{line}: lean {lean} | python {python}")

    print(f"{len(lines)} inputs, seed {args.seed}")
    disagreements = 0
    for group, count in sorted(counts.items()):
        print(f"  {group:60} {count}")
        if not group.endswith("equal"):
            if group.endswith((": different", "python-ignores")):
                disagreements += count
            for example in sorted(examples[group], key=len)[: args.examples]:
                print(f"      {example}")
    return 1 if disagreements else 0


if __name__ == "__main__":
    raise SystemExit(main())
