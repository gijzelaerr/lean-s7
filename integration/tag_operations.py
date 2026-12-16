"""The Lean client's readTag and writeTag against the python-snap7 emulator.

``s7-lean integration-tags`` writes a BOOL[4] from bit 0.6, an INT[2], a REAL, a DTL, a
STRING[6], a WSTRING[3] and an FSTRING[4] to DB 1, reads them back one by one and all at once
(readTags). The emulator's bytes are checked here: the BOOL array lands on
bits 0.6 to 1.1 and keeps every other bit of bytes 0 and 1.
"""

from __future__ import annotations

import socket
import subprocess
from pathlib import Path

from snap7.type import SrvArea

EXPECTED_LINES = [
    "tag BOOL 1 0 1 1",
    "tag INT -2 300",
    "tag REAL 1065353216",
    "tag DTL 2024:2:29:5:12:30:15:123456789",
    "tag STRING[6] 5337",
    "tag WSTRING[3] 03a9",
    "tag FSTRING[4] 41",
    "tags 1 0 1 1 | -2 300 | 1065353216 | 2024:2:29:5:12:30:15:123456789 | 5337 | 03a9 | 41",
]


def run_tag_operations(root: Path) -> None:
    db = bytearray(64)
    db[0:2] = b"\x5a\xa4"
    from run import (
        MultiItemServer,
    )  # python-snap7 3.0.0's emulator answers one item per read

    server = MultiItemServer()
    server.register_area(SrvArea.DB, 1, db)
    with socket.socket() as probe:
        probe.bind(("127.0.0.1", 0))
        port = probe.getsockname()[1]
    server.start(tcp_port=port)
    try:
        result = subprocess.run(
            [
                str(root / ".lake/build/bin/s7-lean"),
                "integration-tags",
                "127.0.0.1",
                str(port),
            ],
            cwd=root,
            check=True,
            capture_output=True,
            text=True,
            timeout=30,
        )
    finally:
        server.stop()
    # bits 0.6, 0.7, 1.0 and 1.1 := 1, 0, 1, 1; the other twelve bits as they were
    expected = (
        bytes([0x5A, 0xA7, 0, 0])
        + (-2).to_bytes(2, "big", signed=True)
        + (300).to_bytes(2, "big")
        + bytes.fromhex("3f800000")
        + bytes.fromhex("07e8021d050c1e0f075bcd15")
        + bytes(6)
        + bytes([6, 2])
        + b"S7"
        + b"    "  # STRING[6] at 30: maximum, length, text, spaces
        + bytes(2)
        + bytes.fromhex(
            "0003000103a900000000"
        )  # WSTRING[3] at 40: maximum, length, Omega, zeros
        + b"A   "  # FSTRING[4] at 50: padded with spaces
    )
    if bytes(db[: len(expected)]) != expected:
        raise AssertionError(
            f"tag writes left {bytes(db[: len(expected)]).hex()}, expected {expected.hex()}"
        )
    output = result.stdout
    for line in EXPECTED_LINES:
        if line not in output.splitlines():
            raise AssertionError(f"tag reads did not print {line!r}:\n{output}")
    if "tag refused out of range" not in output:
        raise AssertionError(
            f"an out-of-range INT was not refused before IO:\n{output}"
        )
    print("tag operations passed")


if __name__ == "__main__":
    run_tag_operations(Path(__file__).resolve().parent.parent)
