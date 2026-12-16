"""Differential test of the Lean routed connection request against python-snap7's.

For random routing targets (S7 subnet IDs, MPI/PROFIBUS and IPv4 addresses, connection types,
racks and slots, local TSAPs and TPDU sizes), the Lean encoder (``s7-lean-decode``, ``enc
routedcr``) and python-snap7's ``ISOTCPConnection._build_cotp_cr`` must send the same bytes,
and the Lean decoder (``routedtsap``) must read python-snap7's called TSAP back as the target.
Needs python-snap7 with the routing fix (TSAP layout of libnodave). Optional, local, not run in CI.

    lake build s7-lean-decode
    python integration/routing_fuzz.py [--seed 1] [--cases 2000]
"""

from __future__ import annotations

import argparse
import random
import subprocess
import sys
from pathlib import Path

from snap7.connection import ISOTCPConnection, TPDUSize

ROOT = Path(__file__).resolve().parent.parent
DECODER = ROOT / ".lake" / "build" / "bin" / "s7-lean-decode"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--cases", type=int, default=2000)
    args = parser.parse_args()
    rng = random.Random(args.seed)

    requests, expected = [], []
    for _ in range(args.cases):
        first, second = rng.randrange(0x10000), rng.randrange(0x10000)
        address: int | str = (
            rng.randrange(128)
            if rng.random() < 0.5
            else ".".join(str(rng.randrange(256)) for _ in range(4))
        )
        rack, slot, kind = rng.randrange(8), rng.randrange(32), rng.choice([1, 2, 3])
        local_tsap = rng.choice([0x0100, 0x0200, 0x1000 + rng.randrange(0x100)])
        tpdu = rng.choice(list(TPDUSize))
        connection = ISOTCPConnection(
            "127.0.0.1", local_tsap=local_tsap, tpdu_size=tpdu
        )
        connection.set_routing(f"{first:04x}-{second:04x}", rack, slot, address, kind)
        connection.src_ref = rng.randrange(1, 0x10000)
        pdu = connection._build_cotp_cr()
        address_hex = connection._routing_address.hex()
        target_tsap = (kind << 8) | (rack << 5) | slot
        requests.append(
            f"enc routedcr {connection.src_ref} {local_tsap} {first} {second} {address_hex} {target_tsap} {int(tpdu)}\n"
        )
        expected.append(f"accept {pdu.hex()}")
        requests.append(f"routedtsap {pdu[39:67].hex()}\n")
        expected.append(f"accept {first} {second} {address_hex} {target_tsap}")

    answers = subprocess.run(
        [str(DECODER)],
        input="".join(requests),
        capture_output=True,
        text=True,
        check=True,
    ).stdout.splitlines()
    failures = [
        (r.strip(), a, e) for r, a, e in zip(requests, answers, expected) if a != e
    ]
    if len(answers) != len(requests):
        print(
            f"oracle answered {len(answers)} of {len(requests)} lines", file=sys.stderr
        )
        return 2
    print(
        f"{args.cases} routed requests, seed {args.seed}: {len(requests) - len(failures)} of {len(requests)} equal"
    )
    for request, answer, want in failures[:3]:
        print(f"  {request}\n    lean   {answer}\n    python {want}")
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
