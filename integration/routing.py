"""The Lean client's routed connection request, checked byte for byte by a scripted peer.

The peer expects libnodave's routed request for S7 subnet 0152-0013, target 10.0.0.5, TSAP
0x0103 (PG, rack 0, slot 3), answers it with a confirm, completes setup communication and
waits for the client's disconnect.
"""

from __future__ import annotations

import socket
import subprocess
import threading
from pathlib import Path

from multi_batching import _ack, _receive, _request, _send

EXPECTED_REQUEST = bytes(
    [69, 0xE0, 0x00, 0x00, 0x00, 0x01, 0x00]
    + [0xC1, 28, 1, 0, 0, 2] + [0] * 22 + [0x01, 0x00]
    + [0xC2, 28, 1, 6, 4, 2, 0x01, 0x52, 0x00, 0x00, 0x00, 0x13, 10, 0, 0, 5] + [0] * 12 + [0x01, 0x03]
    + [0xC0, 1, 0x0A]
)  # fmt: skip


def _serve(listener: socket.socket, errors: list[str]) -> None:
    try:
        connection, _ = listener.accept()
        with connection:
            connection.settimeout(5)
            request = _receive(connection)
            if request != EXPECTED_REQUEST:
                errors.append(f"routed request differs: {request.hex()}")
                return
            confirm = bytes([0xD0, request[4], request[5], 0, 1, 0]) + request[7:]
            _send(connection, bytes([len(confirm)]) + confirm)
            setup = _request(connection)
            reference = int.from_bytes(setup[4:6], "big")
            _send(
                connection,
                b"\x02\xf0\x80" + _ack(reference, b"\xf0\0\0\x01\0\x01\0\xf0"),
            )
            _receive(connection)  # the client's disconnect request
    except (OSError, RuntimeError, ValueError) as error:
        errors.append(str(error))


def run_routing() -> None:
    executable = Path(__file__).resolve().parents[1] / ".lake/build/bin/s7-lean"
    errors: list[str] = []
    with socket.socket() as listener:
        listener.bind(("127.0.0.1", 0))
        listener.listen(1)
        listener.settimeout(5)
        thread = threading.Thread(target=_serve, args=(listener, errors))
        thread.start()
        outcome = subprocess.run(
            [
                str(executable),
                "integration-routed",
                "127.0.0.1",
                str(listener.getsockname()[1]),
            ],
            check=False,
            capture_output=True,
            text=True,
            timeout=15,
        )
        thread.join(5)
    if errors or outcome.returncode != 0:
        raise AssertionError(
            f"routed connection failed: {errors} {outcome.stdout} {outcome.stderr}"
        )
    print("routed connection request passed")


if __name__ == "__main__":
    run_routing()
