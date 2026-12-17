# ruff: noqa: BLE001  (any python-snap7 exception, whatever its type, is the outcome being recorded)
"""Replay the counterexample of TransferBug.cfg against python-snap7.

python-snap7's Client downloads 40 bytes into DB 1 of python-snap7's Server through a
proxy that corrupts the server's first fragment request (the function byte of the PLC's
0x1B job). Client.download raises, as it should, but leaves the connection open with the
server's download still in progress, so the next db_read on that connection is refused
(the server answers every job but a download step with 0x8104 while a download is open).
TLC's trace is Start, Refuse with CloseOnError = FALSE: the operation has returned, the
connection is up and the PLC's transfer is open.

Exits 0 when python-snap7 behaves as the model predicts. Needs python-snap7; optional,
local, not run in CI.

    python tla/trace/transfer.py
"""

from __future__ import annotations

import logging
import socket
import struct
import threading

from snap7.client import Client
from snap7.server import Server
from snap7.type import SrvArea


def free_port() -> int:
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        port: int = s.getsockname()[1]
        return port


def read_frame(sock: socket.socket) -> bytes:
    data = b""
    while len(data) < 4:
        chunk = sock.recv(4 - len(data))
        if not chunk:
            raise ConnectionError("closed")
        data += chunk
    length = struct.unpack(">H", data[2:4])[0]
    while len(data) < length:
        chunk = sock.recv(length - len(data))
        if not chunk:
            raise ConnectionError("closed")
        data += chunk
    return data


def is_fragment_request(frame: bytes) -> bool:
    s7 = frame[7:]
    return len(s7) > 10 and s7[0] == 0x32 and s7[1] == 0x01 and s7[10] == 0x1B


def proxy(server_port: int) -> int:
    listener = socket.socket()
    listener.bind(("127.0.0.1", 0))
    listener.listen()
    corrupted = [False]

    def up(client: socket.socket, upstream: socket.socket) -> None:
        try:
            while data := client.recv(65536):
                upstream.sendall(data)
        except OSError:
            pass

    def down(upstream: socket.socket, client: socket.socket) -> None:
        try:
            while True:
                frame = bytearray(read_frame(upstream))
                if not corrupted[0] and is_fragment_request(bytes(frame)):
                    corrupted[0] = True
                    frame[7 + 10] = 0x00
                client.sendall(frame)
        except OSError:
            pass

    def accept() -> None:
        while True:
            client, _ = listener.accept()
            upstream = socket.create_connection(("127.0.0.1", server_port))
            threading.Thread(target=up, args=(client, upstream), daemon=True).start()
            threading.Thread(target=down, args=(upstream, client), daemon=True).start()

    threading.Thread(target=accept, daemon=True).start()
    port: int = listener.getsockname()[1]
    return port


def main() -> int:
    logging.disable(logging.CRITICAL)
    server_port = free_port()
    server = Server(log=False)
    server.register_area(SrvArea.DB, 1, bytearray(64))
    server.start(tcp_port=server_port)
    client = Client()
    client.connect("127.0.0.1", 0, 1, proxy(server_port))
    try:
        client.download(bytearray(range(40)), 1)
        download = "success"
    except Exception as error:
        download = f"{type(error).__name__}: {error}"
    try:
        read = f"read {client.db_read(1, 0, 4).hex()}"
    except Exception as error:
        read = f"{type(error).__name__}: {error}"
    print(f"download: {download}")
    print(f"connected afterwards: {client.get_connected()}; next db_read: {read}")
    client.disconnect()
    server.stop()
    stuck = download != "success" and client is not None and not read.startswith("read")
    print(
        "the download stayed open on the live connection"
        if stuck
        else "no stuck download seen"
    )
    return 0 if stuck else 1


if __name__ == "__main__":
    raise SystemExit(main())
