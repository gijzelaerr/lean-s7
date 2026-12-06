"""Export standard-access DB declarations and offsets from s7-ground-truth.

Writes ``integration/db_layout_ground_truth.json``, which the Lean test module
``LeanS7.DbLayoutConformance`` reads to check ``LeanS7.DbLayout`` against every
leaf of every non-optimized DB of the public s7-ground-truth project
(https://github.com/gijzelaerr/s7-ground-truth).

Declarations come from ``groundtruth/blocks.py`` (UDTs inlined as structs, a UDT
DB as the members of its UDT). Expected offsets come from the committed
``expected_values.json``, not from a fresh run of the reference model, and the
script fails if the two disagree. A block is ``plc_confirmed`` when it was read
from a PLC of a target in its ``requires`` (``PLC_EVIDENCE``), and ``plc_evidence``
says how: offsets browsed by s7commplus on the S7-1500s, and on the other targets
values read by python-snap7 at the expected absolute offsets
(reports/ground-truth-layout-2026-12-05.md).

Usage (standard library only; needs a checkout of s7-ground-truth)::

    python integration/db_layout_ground_truth.py PATH/TO/s7-ground-truth
    python integration/db_layout_ground_truth.py PATH/TO/s7-ground-truth --check
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path
from typing import Any

OUTPUT = Path(__file__).resolve().parent / "db_layout_ground_truth.json"

# How the offsets of each target's standard DBs were checked on a real PLC; see
# reports/ground-truth-layout-2026-12-05.md. A block counts as PLC-confirmed when
# one of the targets in its ``requires`` is listed here.
PLC_EVIDENCE = {
    "S7-1500": "offsets browsed by s7commplus, values read there by python-snap7 (S7-1500 FW V2.9, V3.0)",
    "S7-1500 V1.8": "offsets browsed by s7commplus, values read there by python-snap7 (S7-1500 FW V1.8)",
    "S7-1200": "offsets browsed by s7commplus, values read there by python-snap7 (CPU 1211C FW V4.5)",
    "S7-1200 V4.0": "values read by python-snap7 at the expected offsets (CPU 1215C FW V4.0)",
    "S7-300": "values read by python-snap7 at the expected offsets (CPU 315-2 DP FW V2.0.8)",
}


def _type_json(typ: Any, model: Any, udts: dict[str, Any]) -> dict[str, Any]:
    if isinstance(typ, model.Elem):
        return {"elem": typ.datatype}
    if isinstance(typ, model.Arr):
        return {
            "array": [list(d) for d in typ.dims],
            "of": _type_json(typ.elem, model, udts),
        }
    if isinstance(typ, model.Struct):
        return {"struct": _fields_json(typ.members, model, udts)}
    if isinstance(typ, model.UdtRef):
        return {
            "struct": _fields_json(udts[typ.name].members, model, udts),
            "udt": typ.name,
        }
    raise TypeError(typ)


def _fields_json(
    members: Any, model: Any, udts: dict[str, Any]
) -> list[dict[str, Any]]:
    return [{"name": m.name, "type": _type_json(m.type, model, udts)} for m in members]


def build(root: Path) -> dict[str, Any]:
    sys.dont_write_bytecode = True  # leave the ground-truth checkout untouched
    sys.path.insert(0, str(root))
    from groundtruth import blocks, generate, model

    expected = json.loads((root / "expected_values.json").read_text(encoding="utf-8"))
    by_name = {b["name"]: b for b in expected["blocks"]}
    commit = subprocess.run(
        ["git", "-C", str(root), "rev-parse", "HEAD"],
        capture_output=True,
        text=True,
        check=True,
    ).stdout.strip()

    out_blocks = []
    for block, requires, _header in generate._all_blocks():
        if block.optimized:
            continue
        if block.kind == "global DB":
            members = block.members
        elif block.kind == "UDT DB":
            members = blocks.UDTS[block.type_name].members
        else:
            raise ValueError(f"{block.name}: unexpected non-optimized {block.kind}")
        entry = by_name[block.name]
        leaves = [
            {
                "path": leaf["path"],
                "datatype": leaf["datatype"],
                "byte_offset": leaf["byte_offset"],
                "bit": leaf["bit"],
                "size": leaf["size"],
            }
            for leaf in entry["leaves"]
        ]
        # The committed JSON must agree with the reference model on this checkout.
        model_leaves, model_size = model.flatten(block, blocks.UDTS)
        recomputed = [
            (lf.path, lf.datatype, lf.byte_offset, lf.bit) for lf in model_leaves
        ]
        committed = [
            (lf["path"], lf["datatype"], lf["byte_offset"], lf["bit"]) for lf in leaves
        ]
        if recomputed != committed or model_size != entry["size"]:
            raise SystemExit(
                f"{block.name}: expected_values.json is out of date with groundtruth/"
            )
        out_blocks.append(
            {
                "name": block.name,
                "kind": block.kind,
                "requires": requires,
                "plc_confirmed": any(target in PLC_EVIDENCE for target in requires),
                "plc_evidence": [
                    PLC_EVIDENCE[t] for t in requires if t in PLC_EVIDENCE
                ],
                "size": entry["size"],
                "fields": _fields_json(members, model, blocks.UDTS),
                "leaves": leaves,
            }
        )
    return {
        "format_version": 1,
        "source": {
            "repository": "https://github.com/gijzelaerr/s7-ground-truth",
            "commit": commit,
            "files": ["groundtruth/blocks.py", "expected_values.json"],
        },
        "note": (
            "Non-optimized (standard access) DBs only. plc_confirmed blocks were read from "
            "a PLC of a target they require, as plc_evidence says. A value read at its "
            "expected offset confirms the offset only as far as the value differs from what "
            "is next to it. Array-element offsets on the S7-1500s were derived by s7commplus "
            "from the array base and element size, not reported per element."
        ),
        "blocks": out_blocks,
    }


def render(data: dict[str, Any]) -> str:
    return json.dumps(data, indent=1, ensure_ascii=True) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("ground_truth", type=Path, help="checkout of s7-ground-truth")
    parser.add_argument(
        "--check", action="store_true", help="fail if the committed JSON differs"
    )
    args = parser.parse_args(argv)
    text = render(build(args.ground_truth.resolve()))
    data = json.loads(text)
    confirmed = [b for b in data["blocks"] if b["plc_confirmed"]]
    summary = (
        f"{sum(len(b['leaves']) for b in data['blocks'])} leaves in {len(data['blocks'])} blocks; "
        f"{sum(len(b['leaves']) for b in confirmed)} in {len(confirmed)} PLC-confirmed blocks"
    )
    if args.check:
        if OUTPUT.read_text(encoding="utf-8") != text:
            print(
                f"{OUTPUT.name} is out of date; rerun without --check", file=sys.stderr
            )
            return 1
        print(f"{OUTPUT.name} is up to date: {summary}")
        return 0
    OUTPUT.write_text(text, encoding="utf-8", newline="\n")
    print(f"wrote {OUTPUT.name}: {summary}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
