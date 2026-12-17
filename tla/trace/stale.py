# ruff: noqa: BLE001  (any python-snap7 exception, whatever its type, is the outcome being recorded)
"""Replay the counterexample of AsyncClientStale.cfg against python-snap7's AsyncClient.

A proxy delays every reply of python-snap7's Server by 1 s. Four db_read calls are
cancelled by asyncio.wait_for after 0.05 s, after their requests were sent and before
their replies came; then one db_read runs without a timeout. AsyncClient._send_receive
skips at most three replies of other requests (max_stale_retries), so the fifth call fails
with "Max stale packet retries" although its own reply is the next frame.

Exits 0 when python-snap7 behaves as the model predicts. Needs python-snap7; optional,
local, not run in CI.

    python tla/trace/stale.py
"""

from __future__ import annotations

import asyncio
import logging
import socket

from snap7.async_client import AsyncClient
from snap7.server import Server
from snap7.type import SrvArea


def free_port() -> int:
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        port: int = s.getsockname()[1]
        return port


async def pipe(
    reader: asyncio.StreamReader, writer: asyncio.StreamWriter, delay: dict[str, float]
) -> None:
    try:
        while data := await reader.read(65536):
            if delay["seconds"]:
                await asyncio.sleep(delay["seconds"])
            writer.write(data)
            await writer.drain()
    except (ConnectionError, OSError):
        pass
    finally:
        writer.close()


async def main() -> int:
    logging.disable(logging.CRITICAL)
    server_port = free_port()
    server = Server(log=False)
    server.register_area(SrvArea.DB, 1, bytearray(16))
    server.start(tcp_port=server_port)
    no_delay = {"seconds": 0.0}
    delay = {"seconds": 0.0}

    async def handle(
        client_reader: asyncio.StreamReader, client_writer: asyncio.StreamWriter
    ) -> None:
        upstream_reader, upstream_writer = await asyncio.open_connection(
            "127.0.0.1", server_port
        )
        await asyncio.gather(
            pipe(client_reader, upstream_writer, no_delay),
            pipe(upstream_reader, client_writer, delay),
        )

    proxy = await asyncio.start_server(handle, "127.0.0.1", 0)
    proxy_port = proxy.sockets[0].getsockname()[1]
    client = AsyncClient()
    await client.connect("127.0.0.1", 0, 1, proxy_port)
    delay["seconds"] = 1.0  # setup is done; from now on every reply is late
    for _ in range(4):
        try:
            await asyncio.wait_for(client.db_read(1, 0, 2), 0.05)
        except asyncio.TimeoutError:
            pass
    try:
        await client.db_read(1, 0, 2)
        outcome = "success"
    except Exception as error:
        outcome = f"{type(error).__name__}: {error}"
    print(f"fifth db_read after four cancelled ones: {outcome}")
    await client.disconnect()
    proxy.close()
    server.stop()
    return 0 if "stale" in outcome.lower() else 1


if __name__ == "__main__":
    raise SystemExit(asyncio.run(main()))
