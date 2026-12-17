# ruff: noqa: BLE001  (any python-snap7 exception, whatever its type, is the outcome being recorded)
"""Replay the counterexample of PartnerBug.cfg against python-snap7's Partner.

python-snap7's own b_send splits a 300-byte block into two BSEND fragments (PDU 240). The
first fragment's announced length is changed to 301, as a peer whose fragments do not add
up would send it, and both frames are fed to Partner._b_recv_loop on a stand-in
connection. The loop acknowledges both fragments, so the sender is told the block arrived,
and then raises "Incorrect bsend-lenght". TLC's trace with AckBeforeCheck = TRUE: the
sender is done, the receiver refused.

Exits 0 when python-snap7 behaves as the model predicts. Needs python-snap7; optional,
local, not run in CI.

    python tla/trace/partner.py
"""

from __future__ import annotations

import threading

from snap7.partner import Partner


class Sequence:
    def __init__(self) -> None:
        self.value = 0

    def _next_sequence(self) -> int:
        self.value = (self.value + 1) & 0xFFFF
        return self.value


class Connection:
    """Records what is sent; answers b_send with acknowledgements, b_recv with frames."""

    def __init__(self, partner: Partner, frames: list[bytes] | None = None) -> None:
        self.partner = partner
        self.frames = list(frames or [])
        self.sent: list[bytes] = []
        self.socket = self

    def settimeout(self, timeout: float) -> None:
        pass

    def send_data(self, data: bytes) -> None:
        self.sent.append(bytes(data))

    def receive_data(self) -> bytes:
        if self.frames:
            return self.frames.pop(0)
        last = self.sent[-1]
        return self.partner._build_partner_ack(int.from_bytes(last[4:6], "big"), 1)


def partner() -> Partner:
    p = Partner.__new__(Partner)
    p.r_id = 0
    p._protocol = Sequence()  # type: ignore[assignment]
    p.bsend_param_sequence = 1
    p.du_ref_nr = 1
    p.connected = True
    p.send_errors = 0
    p.bytes_sent = 0
    p.last_error = 0
    p.pdu_length = 240
    p._io_lock = threading.Lock()
    return p


def main() -> int:
    sender = partner()
    sender._send_data = bytes(range(256)) + bytes(44)
    sending = Connection(sender)
    sender._connection = sending  # type: ignore[assignment]
    sender.b_send()
    frames = [bytearray(frame) for frame in sending.sent]
    frames[0][34:36] = (301).to_bytes(2, "big")

    receiver = partner()
    receiving = Connection(receiver, [bytes(frame) for frame in frames])
    try:
        receiver._b_recv_loop(receiving)  # type: ignore[arg-type]
        outcome = "delivered"
    except Exception as error:
        outcome = f"{type(error).__name__}: {error}"
    print(
        f"{len(frames)} fragments sent, {len(receiving.sent)} acknowledged; b_recv: {outcome}"
    )
    acked_then_refused = len(receiving.sent) == len(frames) and outcome != "delivered"
    print(
        "every fragment was acknowledged, then the block refused"
        if acked_then_refused
        else "not seen"
    )
    return 0 if acked_then_refused else 1


if __name__ == "__main__":
    raise SystemExit(main())
