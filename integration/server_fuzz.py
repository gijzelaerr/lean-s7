# ruff: noqa: BLE001  (any python-snap7 exception, whatever its type, counts as no reply)
"""Differential fuzzing of the Lean server job model against python-snap7's ``snap7.server``.

Random sets of registered areas (DBs, merkers, inputs, counters, timers, some read-only), a CPU
state and a clock reading are given conversations of one client: setup-communication, read-var
and write-var jobs, one item or several, of every word length and bit addresses included;
USER_DATA jobs (block lists and block info, SZL, get and set clock, security); PLC control,
upload and download jobs; and the client's ACK_DATA answers to the server's own download
fragment and end requests, some wrong. Jobs are built with python-snap7's own request builders
or by hand, some mutated (byte replacement, insertion, deletion, truncation). Each conversation
goes to one ``Server`` a turn at a time, as ``_handle_client`` runs it, with ``datetime.now()``
fixed to the clock reading, and to the Lean oracle (``s7-lean-decode``, kind ``serverjob``);
the frames sent at each turn and the CPU state and areas at the end must be the same.
Optional, local, not run in CI.

    lake build s7-lean-decode
    python integration/server_fuzz.py [--seed 1] [--count 400] [--examples 3]
"""

from __future__ import annotations

import argparse
import datetime as datetime_module
import logging
import random
import struct
import subprocess
import sys
import threading
from collections import Counter, defaultdict
from pathlib import Path

from snap7.datatypes import S7Area, S7WordLen
from snap7.s7protocol import S7Protocol
from snap7.server import CPUState, Server

ROOT = Path(__file__).resolve().parent.parent
DECODER = ROOT / ".lake" / "build" / "bin" / "s7-lean-decode"
AREAS = [S7Area.DB, S7Area.DB, S7Area.MK, S7Area.PE, S7Area.PA, S7Area.CT, S7Area.TM]
WORD_LENS = list(S7WordLen)


def _areas(rng: random.Random) -> list[tuple[int, int, bool, bytes]]:
    keys = set()
    areas = []
    for _ in range(rng.randint(1, 4)):
        area = rng.choice(AREAS)
        index = rng.choice([0, 1, 2]) if area == S7Area.DB else 0
        if (area, index) in keys:
            continue
        keys.add((area, index))
        data = bytes(
            rng.randrange(256) for _ in range(rng.choice([0, 1, 8, 32, 100, 500, 1000]))
        )
        areas.append((int(area), index, rng.random() < 0.2, data))
    return areas


def _show(areas: list[tuple[int, int, bool, bytes]]) -> str:
    return (
        ",".join(f"{c}.{i}.{1 if ro else 0}.{d.hex() or '-'}" for c, i, ro, d in areas)
        or "-"
    )


def _spec(
    rng: random.Random, areas: list[tuple[int, int, bool, bytes]]
) -> tuple[int, int, int, int, int]:
    """area code, db, start, word length, count."""
    if areas and rng.random() < 0.85:
        code, index, _, data = rng.choice(areas)
    else:
        code, index, data = rng.choice([0x84, 0x83, 0x1C, 0x05]), rng.randrange(3), b""
    word_len = rng.choice(WORD_LENS)
    start = rng.randrange(len(data) + 3)
    count = rng.choice([0, 1, 1, 2, 3, 4, 10])
    return code, index, start, int(word_len), count


def _address(word_len: int, start: int, bit: int) -> int:
    if word_len == S7WordLen.BIT:
        return start * 8 + bit
    if word_len in (
        S7WordLen.COUNTER,
        S7WordLen.TIMER,
        S7WordLen.COUNTER_200,
        S7WordLen.TIMER_200,
    ):
        return start
    return start * 8


def _raw_spec(code: int, index: int, address: int, word_len: int, count: int) -> bytes:
    return struct.pack(
        ">BBBBHHB", 0x12, 0x0A, 0x10, word_len, count, index, code
    ) + address.to_bytes(3, "big")


def job(
    rng: random.Random, areas: list[tuple[int, int, bool, bytes]], protocol: S7Protocol
) -> bytes:
    kind = rng.randrange(10)
    if kind == 0:
        return protocol.build_setup_communication_request(
            pdu_length=rng.choice([240, 480, 960, 100])
        )
    if kind <= 3:
        code, index, start, word_len, count = _spec(rng, areas)
        bit = rng.randrange(8)
        params = struct.pack(">BB", 0x04, 1) + _raw_spec(
            code, index, _address(word_len, start, bit), word_len, count
        )
        return (
            struct.pack(
                ">BBHHHH", 0x32, 1, 0, protocol._next_sequence(), len(params), 0
            )
            + params
        )
    if kind <= 5:
        code, index, start, word_len, _ = _spec(rng, areas)
        bit = rng.randrange(8)
        value = bytes(rng.randrange(256) for _ in range(rng.choice([0, 1, 2, 4, 5])))
        ts = rng.choice([0x03, 0x04, 0x04, 0x09, 0x05])
        length = len(value) if ts in (0x03, 0x07, 0x09) else len(value) * 8
        params = struct.pack(">BB", 0x05, 1) + _raw_spec(
            code, index, _address(word_len, start, bit), word_len, len(value)
        )
        data = struct.pack(">BBH", 0, ts, length) + value
        return (
            struct.pack(
                ">BBHHHH", 0x32, 1, 0, protocol._next_sequence(), len(params), len(data)
            )
            + params
            + data
        )
    if kind <= 7:
        n = rng.randint(2, 4)
        specs = [_spec(rng, areas) for _ in range(n)]
        params = struct.pack(">BB", 0x04, n) + b"".join(
            _raw_spec(c, i, _address(w, s, rng.randrange(8)), w, k)
            for c, i, s, w, k in specs
        )
        return (
            struct.pack(
                ">BBHHHH", 0x32, 1, 0, protocol._next_sequence(), len(params), 0
            )
            + params
        )
    if kind == 8:
        n = rng.randint(2, 4)
        params = struct.pack(">BB", 0x05, n)
        data = b""
        for i in range(n):
            code, index, start, word_len, _ = _spec(rng, areas)
            value = bytes(rng.randrange(256) for _ in range(rng.choice([0, 1, 2, 3])))
            ts = rng.choice([0x03, 0x04, 0x09])
            params += _raw_spec(
                code,
                index,
                _address(word_len, start, rng.randrange(8)),
                word_len,
                len(value),
            )
            data += (
                struct.pack(">BBH", 0, ts, len(value) if ts != 0x04 else len(value) * 8)
                + value
            )
            if i < n - 1 and len(value) % 2:
                data += b"\x00"
        return (
            struct.pack(
                ">BBHHHH", 0x32, 1, 0, protocol._next_sequence(), len(params), len(data)
            )
            + params
            + data
        )
    function = rng.choice([0x1B, 0x1C, 0x00, 0x42, 0xF0])
    params = bytes([function]) + bytes(
        rng.randrange(256) for _ in range(rng.choice([0, 1, 5]))
    )
    return (
        struct.pack(">BBHHHH", 0x32, 1, 0, protocol._next_sequence(), len(params), 0)
        + params
    )


def _bcd(value: int) -> int:
    return (value // 10) << 4 | value % 10


def _clock_bytes(rng: random.Random) -> bytes:
    """Set-clock data: valid, odd or broken."""
    year = rng.choice([rng.randrange(100), 99, 90, 0, 24])
    month, day = rng.choice(
        [
            (rng.randint(1, 12), rng.randint(1, 28)),
            (2, 29),
            (2, 30),
            (4, 31),
            (13, 1),
            (0, 5),
            (1, 0),
        ]
    )
    fields = [
        year,
        month,
        day,
        rng.choice([0, 23, 24]),
        rng.choice([0, 59, 60]),
        rng.choice([0, 59, 60]),
    ]
    ms = rng.randrange(1000)
    tail = [_bcd(ms // 10), (ms % 10) << 4 | rng.choice([1, 7, 0, 8, 3])]
    data = bytearray(
        [0x00, rng.choice([0x19, 0x19, 0x19, 0x20])] + [_bcd(f) for f in fields] + tail
    )
    if rng.random() < 0.2:
        data[rng.randrange(len(data))] = rng.randrange(256)
    return bytes(data)


def _block_number_text(rng: random.Random) -> bytes:
    alphabet = b"0123456789 _+-\x1c\x1f\t\x00A\x80"
    if rng.random() < 0.5:
        return f"{rng.choice([0, 1, 2, 3, 99999]):05d}".encode()
    return bytes(rng.choice(alphabet) for _ in range(5))


def userdata_job(rng: random.Random, protocol: S7Protocol) -> bytes:
    kind = rng.randrange(12)
    if kind == 0:
        return protocol.build_list_blocks_request()
    if kind == 1:
        return protocol.build_list_blocks_of_type_request(
            rng.choice([0x41, 0x38, 0x43])
        )
    if kind == 2:
        return protocol.build_get_block_info_request(
            rng.choice([0x41, 0x41, 0x38]), rng.choice([0, 1, 2, 5])
        )
    if kind == 3:
        return protocol.build_read_szl_request(
            rng.choice(
                [
                    0x0000,
                    0x0011,
                    0x001C,
                    0x0131,
                    0x0232,
                    0x0424,
                    0x00A0,
                    rng.randrange(0x10000),
                ]
            ),
            rng.choice([0, 1, 0x0004]),
        )
    if kind == 4:
        return protocol.build_get_clock_request()
    if kind == 5:
        return protocol.build_set_clock_request(
            datetime_module.datetime(  # noqa: DTZ001  (the PLC clock has no zone)
                rng.randint(1990, 2089), rng.randint(1, 12), rng.randint(1, 28), 1, 2, 3
            )
        )
    if kind == 6:
        return protocol.build_clear_session_password_request()
    group = rng.choice([3, 4, 5, 7, 7, 1, 2, 0x0F])
    sub = rng.choice([1, 2, 3, 0, 4])
    choice = rng.randrange(6)
    if choice == 0:
        data = b""
    elif choice == 1:
        data = bytes(rng.randrange(256) for _ in range(rng.randint(1, 3)))
    elif choice == 2:
        data = struct.pack(">BBH", 0xFF, 0x09, 10) + _clock_bytes(rng)
    elif choice == 3:
        payload = (
            b"\x30"
            + bytes([rng.choice([0x41, 0x41, 0x38])])
            + _block_number_text(rng)
            + b"A"
        )
        data = struct.pack(">BBH", 0xFF, 0x09, len(payload)) + payload
    elif choice == 4:
        payload = (
            bytes([rng.choice([0x41, 0x30, 0x38])])
            + struct.pack(">H", rng.choice([0, 1, 2]))
            + b"A"
        )
        data = (
            struct.pack(
                ">BBH",
                0x00,
                rng.choice([0x09, 0x04, 0x00]),
                len(payload) * rng.choice([1, 8]),
            )
            + payload
        )
    else:
        payload = struct.pack(">HH", rng.choice([0x0011, 0x0424, 0x001C, 7]), 0)
        data = struct.pack(">BBH", 0xFF, 0x09, 4) + payload
    params = bytes(
        [
            0x00,
            0x01,
            0x12,
            rng.choice([4, 8]),
            0x11,
            0x40 | group,
            sub,
            rng.randrange(256),
        ]
    )
    params = params[: rng.choice([8, 8, 8, 4, 0])]
    return (
        struct.pack(
            ">BBHHHH", 0x32, 7, 0, protocol._next_sequence(), len(params), len(data)
        )
        + params
        + data
    )


def mutate(pdu: bytes, rng: random.Random) -> bytes:
    data = bytearray(pdu)
    op = rng.randrange(5)
    position = rng.randrange(len(data) + 1)
    if op == 0 and data:
        data[min(position, len(data) - 1)] = rng.randrange(256)
    elif op == 1:
        data.insert(position, rng.randrange(256))
    elif op == 2 and data:
        del data[min(position, len(data) - 1)]
    elif op == 3:
        del data[position:]
    elif len(data) > 13:
        data[rng.choice([1, 7, 9, 11, 13])] = rng.randrange(256)
    return bytes(data)


class _FixedClock(datetime_module.datetime):
    reading = datetime_module.datetime(2026, 12, 16, 17, 5, 9, 123000)  # noqa: DTZ001  (naive, like the server's now())

    @classmethod
    def now(cls, tz: datetime_module.tzinfo | None = None) -> _FixedClock:
        r = cls.reading
        return cls(r.year, r.month, r.day, r.hour, r.minute, r.second, r.microsecond)


def _clock_text(reading: datetime_module.datetime) -> str:
    fields = [
        reading.year,
        reading.month,
        reading.day,
        reading.hour,
        reading.minute,
        reading.second,
    ]
    return ".".join(
        str(f)
        for f in [*fields, reading.microsecond // 1000, reading.isoweekday() % 7 + 1]
    )


ADDRESS = ("127.0.0.1", 1)


def new_server(cpu: int, areas: list[tuple[int, int, bool, bytes]]) -> Server:
    server = Server(log=False)
    server.cpu_state = CPUState(cpu)
    for code, index, read_only, data in areas:
        key = (S7Area(code), index)
        server.memory_areas[key] = bytearray(data)
        server.area_locks[key] = threading.Lock()
        if read_only:
            server._read_only_areas.add(key)
    return server


def python_turn(server: Server, pdu: bytes) -> list[bytes]:
    """One turn of ``Server._handle_client``: the reply, then the first fragment request."""
    try:
        reply = server._process_request(pdu, ADDRESS)
    except Exception:
        reply = None
    frames = [reply] if reply else []
    context = server._download_contexts.get(ADDRESS)
    if context is not None and context["phase"] == "start_ack":
        context["phase"] = "awaiting_fragment"
        frames.append(server._build_download_service_request(context, 0x1B))
    return frames


def control_job(
    rng: random.Random, areas: list[tuple[int, int, bool, bytes]], protocol: S7Protocol
) -> bytes:
    kind = rng.randrange(10)
    dbs = [index for code, index, _, _ in areas if code == S7Area.DB] or [1]
    if kind == 0:
        return protocol.build_plc_control_request(
            rng.choice(
                ["stop", "hot_start", "cold_start", "compress", "copy_ram_to_rom"]
            )
        )
    if kind == 1:
        return protocol.build_delete_block_request(0x41, rng.choice(dbs))
    if kind == 2:
        return protocol.build_start_upload_request(
            rng.choice([0x41, 0x41, 0x38]), rng.choice([*dbs, 7])
        )
    if kind == 3:
        return protocol.build_upload_request(rng.choice([1, 1, 1, 2]))
    if kind == 4:
        return protocol.build_end_upload_request(rng.choice([1, 1, 2]))
    if kind == 5:
        size = rng.choice([0, 1, 2, 5, 40, 100, 500])
        return protocol.build_download_request(
            rng.choice([0x41, 0x41, 0x38]), rng.choice([*dbs, 7]), bytes(size)
        )
    if kind == 6:
        # request download with odd number text
        params = bytearray(
            protocol.build_download_request(
                0x41, rng.choice(dbs), bytes(rng.choice([1, 8]))
            )
        )
        for position in rng.sample(range(22, 42), rng.randint(1, 3)):
            params[position] = rng.choice(b"0123456789 +-_A\x80")
        return bytes(params)
    function = rng.choice([0x28, 0x29, 0x1D, 0x1E, 0x1F, 0x1A, 0x1B, 0x1C])
    params = bytes([function]) + bytes(
        rng.randrange(256) for _ in range(rng.choice([0, 1, 7, 17, 31]))
    )
    if rng.random() < 0.3:
        params += rng.choice([b"P_PROGRAM", b"_MODU", b"_GARB", b"_DELE", b"C "])
    return (
        struct.pack(">BBHHHH", 0x32, 1, 0, protocol._next_sequence(), len(params), 0)
        + params
    )


def download_answer(
    rng: random.Random, request: bytes, sent: int, total: int
) -> tuple[bytes, int]:
    """The client's ACK_DATA to a PLC fragment or end request, sometimes wrong."""
    sequence = int.from_bytes(request[4:6], "big") + rng.choice([0, 0, 0, 0, 0, 1])
    if request[10] == 0x1C:
        return S7Protocol.build_download_ended_response(sequence & 0xFFFF), sent
    size = min(total - sent, rng.choice([1, 2, 100, 462, 463, 1000]))
    is_last = sent + size >= total if rng.random() < 0.9 else rng.random() < 0.5
    pdu = S7Protocol.build_download_fragment_response(
        sequence & 0xFFFF, is_last, bytes(rng.randrange(256) for _ in range(size))
    )
    return pdu, sent + size


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--count", type=int, default=400)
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
        base = datetime_module.date(1990, 1, 1).toordinal()
        day = datetime_module.date.fromordinal(base + rng.randrange(365 * 100))
        _FixedClock.reading = datetime_module.datetime(  # noqa: DTZ001  (naive, like the server's now())
            day.year,
            day.month,
            day.day,
            rng.randrange(24),
            rng.randrange(60),
            rng.randrange(60),
            rng.randrange(1000) * 1000,
        )
        clock = _clock_text(_FixedClock.reading)
        line = f"serverjob {cpu} {clock} {_show(areas)} "
        server = new_server(cpu, areas)
        protocol = S7Protocol()
        protocol.sequence = rng.randrange(0x10000)
        pdus: list[bytes] = []
        sent: list[str] = []
        pending: bytes | None = None
        progress, total = 0, 0
        for _ in range(rng.randint(1, 10)):
            if pending is not None and rng.random() < 0.85:
                pdu, progress = download_answer(rng, pending, progress, total)
            else:
                roll = rng.random()
                if roll < 0.3:
                    pdu = control_job(rng, areas, protocol)
                elif roll < 0.55:
                    pdu = userdata_job(rng, protocol)
                else:
                    pdu = job(rng, areas, protocol)
                if pdu[1] == 1 and len(pdu) > 10 and pdu[10] == 0x1A:
                    total = int(pdu[30:36]) if pdu[30:36].isdigit() else 0
                    progress = 0
            if rng.random() < 0.2:
                pdu = mutate(pdu, rng)
            frames = python_turn(server, pdu)
            pending = next(
                (f for f in frames if f[1] == 1 and f[10] in (0x1B, 0x1C)), None
            )
            pdus.append(pdu)
            sent.append("+".join(f.hex() for f in frames) or "-")
        after = [
            (c, i, ro, bytes(server.memory_areas[(S7Area(c), i)]))
            for c, i, ro, _ in areas
        ]
        lines.append(line + ",".join(p.hex() or "-" for p in pdus))
        expected.append(
            f"accept {';'.join(sent)} {int(server.cpu_state)} {_show(after)}"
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
    for line, python, lean in zip(lines, expected, answers):
        group = "equal" if python == lean else "different"
        counts[group] += 1
        examples[group].append(f"{line}: lean {lean} | python {python}")

    print(
        f"{len(lines)} conversations, {sum(line.count(',') + 1 for line in lines)} jobs, seed {args.seed}"
    )
    for group, count in sorted(counts.items()):
        print(f"  {group:24} {count}")
        if group == "different":
            for example in sorted(examples[group], key=len)[: args.examples]:
                print(f"      {example}")
    return 1 if counts["different"] else 0


if __name__ == "__main__":
    raise SystemExit(main())
