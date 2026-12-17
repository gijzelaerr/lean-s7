# ruff: noqa: BLE001  (any python-snap7 exception, whatever its type, is the outcome being recorded)
"""Replay the counterexample TLC finds in ReplayBug.cfg against python-snap7 itself.

python-snap7's Server holds DB 1. Client C (auto_reconnect=True) writes b"C" to DB 1 byte 0
through a proxy. When the server's acknowledgement of that write comes back, the proxy holds
it, lets client O write b"O" to the same byte directly, and then drops C's connection. C
reconnects through the proxy and sends its write once more. TLC's trace is
C (applied), O, C (replayed): the other party's later write is lost.

The script prints what happened and exits 0 when python-snap7 behaves as Replay.tla with
ReplayWrites = TRUE predicts (the byte ends as C after O wrote), 1 otherwise. Needs
python-snap7; optional, local, not run in CI.

    python tla/trace/replay.py
"""

from __future__ import annotations

import logging
import socket
import struct
import threading
from collections.abc import Callable

from snap7.client import Client
from snap7.server import Server
from snap7.type import SrvArea


def free_port() -> int:
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        port: int = s.getsockname()[1]
        return port


def read_frame(sock: socket.socket) -> bytes:
    header = b""
    while len(header) < 4:
        chunk = sock.recv(4 - len(header))
        if not chunk:
            raise ConnectionError("closed")
        header += chunk
    length = struct.unpack(">H", header[2:4])[0]
    body = b""
    while len(body) < length - 4:
        chunk = sock.recv(length - 4 - len(body))
        if not chunk:
            raise ConnectionError("closed")
        body += chunk
    return header + body


def is_write_ack(frame: bytes) -> bool:
    # TPKT (4) + COTP DT (3), then the S7 header: 0x32, ACK_DATA 0x03, ..., function at 12+7.
    s7 = frame[7:]
    return len(s7) > 12 and s7[0] == 0x32 and s7[1] == 0x03 and s7[12] == 0x05


class Proxy:
    def __init__(
        self, server_port: int, on_first_write_ack: Callable[[], None]
    ) -> None:
        self.server_port = server_port
        self.on_first_write_ack = on_first_write_ack
        self.listener = socket.socket()
        self.listener.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        self.listener.bind(("127.0.0.1", 0))
        self.listener.listen()
        self.port = self.listener.getsockname()[1]
        self.dropped = False
        self.connections = 0
        threading.Thread(target=self.accept_loop, daemon=True).start()

    def accept_loop(self) -> None:
        while True:
            try:
                client, _ = self.listener.accept()
            except OSError:
                return
            self.connections += 1
            upstream = socket.create_connection(("127.0.0.1", self.server_port))
            threading.Thread(
                target=self.pipe_up, args=(client, upstream), daemon=True
            ).start()
            threading.Thread(
                target=self.pipe_down, args=(upstream, client), daemon=True
            ).start()

    def pipe_up(self, client: socket.socket, upstream: socket.socket) -> None:
        try:
            while data := client.recv(65536):
                upstream.sendall(data)
        except OSError:
            pass

    def pipe_down(self, upstream: socket.socket, client: socket.socket) -> None:
        try:
            while True:
                frame = read_frame(upstream)
                if not self.dropped and is_write_ack(frame):
                    self.dropped = True
                    self.on_first_write_ack()
                    client.shutdown(socket.SHUT_RDWR)
                    client.close()
                    upstream.close()
                    return
                client.sendall(frame)
        except OSError:
            pass


def main() -> int:
    logging.disable(logging.CRITICAL)
    server_port = free_port()
    server = Server(log=False)
    db = bytearray(4)
    server.register_area(SrvArea.DB, 1, db)
    server.start(tcp_port=server_port)
    history: list[str] = []

    def other_writes() -> None:
        history.append(f"after C applied: {bytes(db[:1])!r}")
        other = Client()
        other.connect("127.0.0.1", 0, 1, server_port)
        other.db_write(1, 0, bytearray(b"O"))
        history.append(f"after O wrote: {bytes(db[:1])!r}")
        other.disconnect()

    proxy = Proxy(server_port, other_writes)
    client = Client(auto_reconnect=True, max_retries=2, retry_delay=0.05)
    client.connect("127.0.0.1", 0, 1, proxy.port)
    outcome = "success"
    try:
        client.db_write(1, 0, bytearray(b"C"))
    except Exception as error:
        outcome = f"error {type(error).__name__}: {error}"
    history.append(
        f"client's db_write returned: {outcome}; final byte {bytes(db[:1])!r}"
    )
    client.disconnect()
    server.stop()
    for line in history:
        print(line)
    replayed = outcome == "success" and bytes(db[:1]) == b"C" and proxy.connections == 2
    print(
        "python-snap7 replayed the write over the other party's"
        if replayed
        else "no replay seen"
    )
    return 0 if replayed else 1


if __name__ == "__main__":
    raise SystemExit(main())
