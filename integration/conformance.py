"""Uniform conformance corpus of the classic S7 codecs, with the Lean oracle's answers.

The corpus is for implementations in other languages: each one ships an oracle that
speaks the line protocol of DecodeMain.lean and must give the same answer as the Lean
oracle on every case (conformance/v1/README.md, "decode.json").

The seeds are the accepted cases of the existing corpus files, the tag and LOGO!
addresses of the differential fuzzers, and fixed frames for the kinds the other files
do not hold. Each decoder seed is extended with every truncation (at most 24 for long
seeds), two one-byte extensions and 24 mutations drawn from a 64-bit linear
congruential generator seeded with the SHA-256 of the case id, so the list does not
depend on Python's ``random``. The request encoders are checked on a fixed grid of
arguments. Every expected answer is the Lean oracle's (s7-lean-decode), never
python-snap7's; this script needs only the Python standard library.

usage:
  conformance.py generate                 write conformance/v1/decode.json
  conformance.py verify                   fail if the checked-in decode.json differs from a regenerated one
  conformance.py check-oracle [--kinds K,K] CMD [ARG...]
                                          run any oracle against the corpus; every answer must match.
                                          --kinds limits the run to the kinds an implementation has so far

After `generate`, run `python integration/corpus_package.py --write` to update MANIFEST.json.
"""

from __future__ import annotations

import ast
import hashlib
import json
import struct
import subprocess
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CORPUS = ROOT / "conformance" / "v1"
DECODE = CORPUS / "decode.json"
# Seeds of the newer kinds, recorded from the fuzzers by integration/conformance_seeds.py.
EXTRA_SEEDS = ROOT / "integration" / "conformance_seeds.json"
MANIFEST = CORPUS / "MANIFEST.json"
ORACLE = (
    ROOT
    / ".lake"
    / "build"
    / "bin"
    / ("s7-lean-decode.exe" if sys.platform == "win32" else "s7-lean-decode")
)

MUTATIONS_PER_SEED = 24
# Truncations of long seeds are taken at this many evenly spaced lengths, plus the last
# byte off, so that long USER_DATA and upload seeds do not dominate the corpus.
MAX_TRUNCATIONS = 24

# Block type codes as the oracle takes them (decimal): OB DB SDB FC SFC FB SFB.
BLOCK_TYPES = (0x38, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46)
# Codes the encoders must refuse because no block type has them.
BAD_BLOCK_TYPES = (0x00, 0x40, 0x47, 0xFF)


class Lcg:
    """A 64-bit linear congruential generator (Knuth's MMIX constants).

    The same generator as s7commplus-lean's corpus, simple enough to reproduce in any
    language, so the mutated inputs are a fixed list.
    """

    def __init__(self, seed: int) -> None:
        self.state = seed & 0xFFFFFFFFFFFFFFFF

    def below(self, bound: int) -> int:
        self.state = (
            self.state * 6364136223846793005 + 1442695040888963407
        ) & 0xFFFFFFFFFFFFFFFF
        return (self.state >> 33) % bound


def mutate(rng: Lcg, data: bytes) -> bytes:
    """Replace a byte, truncate, insert a byte or flip a bit."""
    choice = rng.below(4)
    buffer = bytearray(data)
    if choice == 0 and buffer:
        buffer[rng.below(len(buffer))] = rng.below(256)
    elif choice == 1 and buffer:
        del buffer[rng.below(len(buffer)) :]
    elif choice == 2:
        buffer.insert(rng.below(len(buffer) + 1), rng.below(256))
    elif buffer:
        buffer[rng.below(len(buffer))] ^= 1 << rng.below(8)
    return bytes(buffer)


def truncation_lengths(size: int) -> list[int]:
    if size <= MAX_TRUNCATIONS:
        return list(range(size))
    lengths = {size * i // MAX_TRUNCATIONS for i in range(MAX_TRUNCATIONS)}
    lengths.add(size - 1)
    return sorted(lengths)


# --- seeds -------------------------------------------------------------------------


def ack_data(reference: int, parameters: bytes, data: bytes) -> bytes:
    """An S7 ACK_DATA PDU with a clear error class and code."""
    header = struct.pack(
        ">BBHHHHBB", 0x32, 3, 0, reference, len(parameters), len(data), 0, 0
    )
    return header + parameters + data


def job(reference: int, parameters: bytes) -> bytes:
    """An S7 JOB PDU without a data section."""
    return (
        struct.pack(">BBHHHH", 0x32, 1, 0, reference, len(parameters), 0) + parameters
    )


def block_address(block_type: int, number: int) -> bytes:
    """The `_0TNNNNNP` block address of upload and download services."""
    return b"_0" + bytes([block_type]) + f"{number:05d}".encode() + b"P"


def bsend(
    pdu_ref: int,
    sequence: int,
    du_ref: int,
    last: bool,
    r_id: int,
    block_length: int | None,
    payload: bytes,
) -> bytes:
    """A partner BSEND data frame, laid out as Partner.encodeBsend (LeanS7/Partner.lean)."""
    var_spec = b"\x12\x06\x13\x00" + struct.pack(">I", r_id)
    if block_length is not None:
        var_spec += struct.pack(">H", block_length)
    item = var_spec + payload
    data = b"\xff\x09" + struct.pack(">H", len(item)) + item
    parameters = bytes(
        [0x00, 0x01, 0x12, 0x08, 0x12, 0x46, 0x01, sequence, du_ref, 0 if last else 1]
    )
    parameters += b"\x00\x00"
    header = b"\x32\x07\x00\x00" + struct.pack(">HHH", pdu_ref, 12, len(data))
    return header + parameters + data


def partner_ack(pdu_ref: int, sequence: int, error_code: int) -> bytes:
    """A partner acknowledgement, laid out as Partner.encodeAck."""
    return (
        b"\x32\x07\x00\x00"
        + struct.pack(">H", pdu_ref)
        + b"\x00\x0c\x00\x04\x00\x01\x12\x08\x12\x86\x01"
        + bytes([sequence, 0, 0])
        + struct.pack(">H", error_code)
        + b"\x0a\x00\x00\x00"
    )


def fuzzer_seeds(name: str) -> list[str]:
    """The SEEDS list of a differential fuzzer, read without importing python-snap7."""
    tree = ast.parse((ROOT / "integration" / name).read_text(encoding="utf-8"))
    for node in tree.body:
        if isinstance(node, ast.Assign) and any(
            isinstance(target, ast.Name) and target.id == "SEEDS"
            for target in node.targets
        ):
            seeds: list[str] = ast.literal_eval(node.value)
            return seeds
    raise SystemExit(f"integration/{name} has no SEEDS list")


def logo_size(address: str) -> int:
    return {"VW": 2, "VD": 4}.get(address[:2], 1)


def chunks(value: dict[str, list[dict[str, list[int]]]]) -> bytes:
    return b"".join(bytes(chunk["bytes"]) for chunk in value["chunks"])


# A decoder seed: kind, the arguments before the mutated input, the input, and the
# arguments after it.
Seed = tuple[str, tuple[str, ...], bytes, tuple[str, ...]]


def decoder_seeds() -> list[Seed]:
    def load(name: str) -> dict[str, list[dict[str, object]]]:
        document: dict[str, list[dict[str, object]]] = json.loads(
            (CORPUS / name).read_text(encoding="utf-8")
        )
        return document

    def accepted(case: dict[str, object]) -> bool:
        expected = case["expected"]
        return isinstance(expected, dict) and expected.get("status") == "accept"

    s7 = load("s7.json")
    management = load("management.json")
    values = load("values.json")
    out: list[Seed] = []

    for case in s7["userdata_cases"]:
        if accepted(case):
            arguments = (
                "1",
                str(case["expected_group"]),
                str(case["expected_subfunction"]),
            )
            out.append(("userdata", arguments, bytes(case["pdu"]), ()))  # type: ignore[arg-type]
    for case in management["decoder_cases"]:
        if accepted(case):
            arguments = (
                str(case["reference"]),
                str(case["group"]),
                str(case["subfunction"]),
            )
            out.append(("userdata", arguments, bytes(case["pdu"]), ()))  # type: ignore[arg-type]
    for case in s7["upload_cases"]:
        if accepted(case):
            out.append(("upload", ("1",), bytes(case["pdu"]), ()))  # type: ignore[arg-type]
    for case in s7["response_cases"]:
        if case["operation"] == "read" and accepted(case):
            pdu = ack_data(1, bytes(case["parameters"]), bytes(case["data"]))  # type: ignore[arg-type]
            out.append(("read", ("1", str(case["requested_bytes"])), pdu, ()))
    for kind, array in (
        ("blockcounts", "block_count_cases"),
        ("blocklist", "block_list_cases"),
        ("blockinfo", "block_info_cases"),
    ):
        for case in s7[array]:
            if accepted(case):
                out.append((kind, (), bytes(case["payload"]), ()))  # type: ignore[arg-type]
    for case in values["clock_codec_cases"]:
        if accepted(case):
            out.append(("clock", (), chunks(case["data"]), ()))  # type: ignore[arg-type]

    for strict in ("1", "0"):
        for address in fuzzer_seeds("tag_address_fuzz.py"):
            out.append(("tag", (strict,), address.encode(), ()))
    for address in fuzzer_seeds("logo_address_fuzz.py"):
        data = bytes([0x12, 0x34, 0x56, 0x78][: logo_size(address)])
        out.append(("logo", (), address.encode(), (data.hex(),)))

    # The frames of Tests.lean's testPartner, then edge values of every field.
    out.append(
        ("partner", (), bsend(0x1234, 0, 5, True, 0x11223344, 3, b"\x01\x02\x03"), ())
    )
    out.append(("partner", (), bsend(0x1235, 7, 5, False, 1, None, b"\xaa\xbb"), ()))
    out.append(("partner", (), bsend(0, 0, 0, True, 0, 0, b""), ()))
    out.append(
        ("partner", (), bsend(0xFFFF, 255, 255, False, 0xFFFFFFFF, None, b""), ())
    )
    out.append(
        ("partner", (), bsend(0x0102, 0, 9, False, 0x10, 200, bytes(range(200))), ())
    )
    out.append(("partnerack", (), partner_ack(0x1234, 7, 0), ()))
    out.append(("partnerack", (), partner_ack(0, 0, 0xFFFF), ()))
    out.append(("partnerack", (), partner_ack(0xFFFF, 255, 0x8104), ()))

    # PLC-sent download service jobs (Tests.lean's serviceParams, then other blocks).
    for function, block_type, number in (
        (0x1B, 0x41, 7),
        (0x1C, 0x41, 7),
        (0x1B, 0x45, 99999),
        (0x1C, 0x38, 0),
    ):
        parameters = bytes([function, 0, 0, 0, 0, 0, 0, 0, 9]) + block_address(
            block_type, number
        )
        arguments = (str(function), str(block_type), str(number))
        out.append(("dlreq", arguments, job(0x1234, parameters), ()))
    # Upload start and end acknowledgements (Tests.lean's testUploadResponseValidation).
    start = bytes([0x1D, 0, 0, 0, 0, 0, 0, 0x78, 0, 0, 0]) + b"00123"
    out.append(("startupresp", ("1",), ack_data(1, start, b""), ()))
    out.append(("startupresp", ("1",), ack_data(1, start[:8], b""), ()))
    out.append(("endupresp", ("1",), ack_data(1, b"\x1f", b""), ()))
    # PLC control acknowledgements: stop (0x29), hot and cold start (0x28).
    out.append(("ctrlresp", ("1", "41"), ack_data(1, b"\x29", b""), ()))
    out.append(("ctrlresp", ("1", "40"), ack_data(1, b"\x28", b""), ()))
    out.append(("ctrlresp", ("1", "40"), ack_data(1, b"\x28\x00", b""), ()))
    return out


def encoder_requests() -> list[tuple[str, tuple[str, ...]]]:
    """(kind, arguments) for every request-encoder case, a fixed grid of edge values."""
    references = (0, 1, 0x1234, 0xFFFF)
    out: list[tuple[str, tuple[str, ...]]] = []

    def add(kind: str, *arguments: int | str) -> None:
        out.append((kind, tuple(str(a) for a in arguments)))

    for verb in (
        "readclock",
        "listblocks",
        "compress",
        "copyramrom",
        "plcstop",
        "plchot",
        "plccold",
        "dlended",
    ):
        for reference in references:
            add(f"enc-{verb}", reference)
    for block_type in BLOCK_TYPES + BAD_BLOCK_TYPES:
        add("enc-listblocksoftype", 1, block_type)
        for number in (0, 1, 7, 99999, 100000):
            add("enc-blockinfo", 1, block_type, number)
            add("enc-startupload", 2, block_type, number)
            add("enc-insert", 3, block_type, number)
        for number, load, mc7 in (
            (1, 0, 0),
            (7, 128, 38),
            (99999, 999999, 999999),
            (1, 1000000, 0),
            (1, 0, 1000000),
            (100000, 1, 1),
        ):
            add("enc-download", 4, block_type, number, load, mc7)
    for reference in references:
        add("enc-szl", reference, 0x0011, 0)
    for szl_id, index in (
        (0x001C, 0),
        (0x0424, 0),
        (0x0131, 1),
        (0x0000, 0),
        (0xFFFF, 0xFFFF),
    ):
        add("enc-szl", 5, szl_id, index)
    for sequence in (0, 1, 2, 255):
        add("enc-szlnext", 6, sequence)
    for upload_id in (0, 1, 0x78, 255):
        add("enc-upload", 7, upload_id)
        add("enc-endupload", 7, upload_id)
    for db, start, size in (
        (1, 0, 1),
        (1, 0, 4),
        (0, 0, 1),
        (65535, 65535, 2),
        (1, 0, 0),
        (1, 0x1FFFFF, 1),
        (1, 0x200000, 1),
        (1, 0, 222),
        (1, 0, 462),
        (1, 0, 65535),
        (1, 0, 65536),
    ):
        add("enc-dbread", 8, db, start, size)
    for last in (0, 1):
        for size in (0, 1, 200, 462):
            add(
                "enc-dlfrag", 9, last, bytes(i & 0xFF for i in range(size)).hex() or "-"
            )
    return out


# --- the corpus --------------------------------------------------------------------


def request_line(kind: str, arguments: tuple[str, ...]) -> str:
    """The oracle line of a case: `enc-VERB` kinds are sent as `enc VERB`."""
    words = kind.split("-", 1) if kind.startswith("enc-") else [kind]
    return " ".join([*words, *arguments])


def inputs() -> list[tuple[str, str, str]]:
    """Every case as (id, kind, request), in a stable order; ids stay put when seeds are appended."""
    out: list[tuple[str, str, str]] = []
    numbers: Counter[str] = Counter()
    seen: set[str] = set()

    def add(case_id: str, kind: str, request: str) -> None:
        if request not in seen:
            seen.add(request)
            out.append((case_id, kind, request))

    for kind, before, seed, after in decoder_seeds():
        number = numbers[kind]
        numbers[kind] += 1
        base = f"{kind}-{number:03d}"

        def line(data: bytes) -> str:
            return request_line(kind, (*before, data.hex() or "-", *after))  # noqa: B023

        add(base, kind, line(seed))
        for length in truncation_lengths(len(seed)):
            add(f"{base}-truncated-{length}", kind, line(seed[:length]))
        add(f"{base}-extended-00", kind, line(seed + b"\x00"))
        add(f"{base}-extended-ff", kind, line(seed + b"\xff"))
        rng = Lcg(int.from_bytes(hashlib.sha256(base.encode()).digest()[:8], "big"))
        for index in range(MUTATIONS_PER_SEED):
            add(f"{base}-mutated-{index:02d}", kind, line(mutate(rng, seed)))
    for kind, arguments in encoder_requests():
        number = numbers[kind]
        numbers[kind] += 1
        add(f"{kind}-{number:03d}", kind, request_line(kind, arguments))
    for kind, before, seed, after in extra_seeds():
        number = numbers[kind]
        numbers[kind] += 1
        base = f"{kind}-{number:03d}"
        if seed is None:
            add(base, kind, request_line(kind, before))
            continue

        def extra_line(data: bytes) -> str:
            return request_line(kind, (*before, data.hex() or "-", *after))  # noqa: B023

        add(base, kind, extra_line(seed))
        for length in truncation_lengths(len(seed)):
            add(f"{base}-truncated-{length}", kind, extra_line(seed[:length]))
        add(f"{base}-extended-00", kind, extra_line(seed + b"\x00"))
        add(f"{base}-extended-ff", kind, extra_line(seed + b"\xff"))
        rng = Lcg(int.from_bytes(hashlib.sha256(base.encode()).digest()[:8], "big"))
        for index in range(MUTATIONS_PER_SEED):
            add(f"{base}-mutated-{index:02d}", kind, extra_line(mutate(rng, seed)))
    return out


def extra_seeds() -> list[tuple[str, tuple[str, ...], bytes | None, tuple[str, ...]]]:
    """The recorded seeds of the newer kinds: a decoder seed with the argument to mutate,
    or (seed None) a request kept as it is."""
    document = json.loads(EXTRA_SEEDS.read_text(encoding="utf-8"))
    out: list[tuple[str, tuple[str, ...], bytes | None, tuple[str, ...]]] = []
    for seed in document["seeds"]:
        arguments = tuple(seed["arguments"])
        position = seed.get("mutated")
        if position is None:
            out.append((seed["kind"], arguments, None, ()))
        else:
            data = (
                b""
                if arguments[position] == "-"
                else bytes.fromhex(arguments[position])
            )
            out.append(
                (seed["kind"], arguments[:position], data, arguments[position + 1 :])
            )
    return out


def run_oracle(command: list[str], requests: list[str]) -> list[str]:
    answers = subprocess.run(
        command,
        input="".join(f"{request}\n" for request in requests),
        capture_output=True,
        text=True,
        check=True,
        timeout=600,
    ).stdout.splitlines()
    if len(answers) != len(requests):
        raise SystemExit(
            f"the oracle answered {len(answers)} of {len(requests)} inputs"
        )
    return [answer.strip() for answer in answers]


def expectation(answer: str) -> dict[str, object]:
    if answer == "reject":
        return {"status": "reject"}
    parts = answer.split(" ")
    if parts[0] != "accept":
        raise SystemExit(f"unexpected oracle answer {answer!r}")
    return {"status": "accept", "fields": parts[1:]}


def answer_of(expected: dict[str, object]) -> str:
    if expected["status"] == "reject":
        return "reject"
    fields = expected["fields"]
    assert isinstance(fields, list)
    return " ".join(["accept", *fields])


def dump(document: object) -> str:
    return json.dumps(document, indent=1, ensure_ascii=True) + "\n"


def build() -> str:
    """decode.json as the generator writes it."""
    if not ORACLE.exists():
        raise SystemExit(f"{ORACLE} is missing: run `lake build s7-lean-decode` first")
    cases = inputs()
    answers = run_oracle([str(ORACLE)], [request for _, _, request in cases])
    by_kind: Counter[tuple[str, str]] = Counter()
    for (_, kind, _), answer in zip(cases, answers, strict=True):
        by_kind[(kind, answer.split(" ")[0])] += 1
    unproven = sorted(
        {kind for _, kind, _ in cases} - {k for k, v in by_kind if v == "accept"}
    )
    if unproven:
        raise SystemExit(
            f"no case of {', '.join(unproven)} is accepted: check the seeds"
        )
    return dump(
        {
            "schema_version": 1,
            "protocol": "classic S7 decoder and encoder oracle",
            "cases": [
                {
                    "id": case_id,
                    "kind": kind,
                    "request": request,
                    "expected": expectation(answer),
                }
                for (case_id, kind, request), answer in zip(cases, answers, strict=True)
            ],
        }
    )


def generate() -> None:
    DECODE.write_text(build(), encoding="utf-8", newline="\n")
    print(f"wrote {DECODE}; now run `python integration/corpus_package.py --write`")


def verify() -> None:
    current = (
        DECODE.read_bytes().replace(b"\r\n", b"\n").decode()
        if DECODE.exists()
        else None
    )
    if current != build():
        raise SystemExit(
            "conformance/v1/decode.json is out of date: run `python integration/conformance.py generate`"
        )
    print("the checked-in decode.json equals the generator's output")


def load_cases() -> list[dict[str, object]]:
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    entries = [entry for entry in manifest["files"] if entry["name"] == DECODE.name]
    if not entries:
        raise SystemExit("MANIFEST.json does not list decode.json")
    data = DECODE.read_bytes().replace(b"\r\n", b"\n")
    if hashlib.sha256(data).hexdigest() != entries[0]["sha256"]:
        raise SystemExit("decode.json does not match its SHA-256 in MANIFEST.json")
    cases: list[dict[str, object]] = json.loads(data)["cases"]
    return cases


def check_oracle(arguments: list[str]) -> None:
    cases = load_cases()
    if arguments[:1] == ["--kinds"] and len(arguments) > 2:
        kinds = set(arguments[1].split(","))
        unknown = kinds - {str(case["kind"]) for case in cases}
        if unknown:
            raise SystemExit(f"the corpus has no kind {', '.join(sorted(unknown))}")
        cases = [case for case in cases if case["kind"] in kinds]
        arguments = arguments[2:]
    answers = run_oracle(arguments, [str(case["request"]) for case in cases])
    failures = [
        (case, answer)
        for case, answer in zip(cases, answers, strict=True)
        if answer != answer_of(case["expected"])  # type: ignore[arg-type]
    ]
    for case, answer in failures[:20]:
        expected = answer_of(case["expected"])  # type: ignore[arg-type]
        print(
            f"  FAIL {case['id']} ({case['request']}): expected {expected!r}, got {answer!r}"
        )
    print(f"{len(cases) - len(failures)} of {len(cases)} cases pass")
    if failures:
        raise SystemExit(f"{len(failures)} cases fail")


def main() -> None:
    if len(sys.argv) < 2:
        raise SystemExit(__doc__)
    match sys.argv[1]:
        case "generate":
            generate()
        case "verify":
            verify()
        case "check-oracle" if len(sys.argv) > 2:
            check_oracle(sys.argv[2:])
        case _:
            raise SystemExit(__doc__)


if __name__ == "__main__":
    main()
