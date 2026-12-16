# s7-lean

[![CI](https://github.com/gijzelaerr/s7-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/gijzelaerr/s7-lean/actions/workflows/ci.yml)

An exploratory Lean 4 implementation of Siemens classic S7 communication over ISO-on-TCP
(S7-300/400, and PUT/GET access on S7-1200/1500). Its codecs, transfer planners and client
state machines carry machine-checked properties (round trips, exact lengths, the bytes each
decoder accepts, gap-free chunking), a client built on them reads and writes controllers,
and a language-neutral conformance corpus generated from the model checks python-snap7 and
implementations in other languages.

The goal is to learn how an executable specification and machine-checked protocol
properties can improve python-snap7 and other S7 implementations; the client is the
vehicle that tests the model against emulators, captures and real controllers. It does not
share python-snap7's API and needs no Python at runtime.

> [!WARNING]
> Experimental, unofficial and not a Siemens product. Do not connect this software to
> production equipment.

## Status

The client covers the classic S7 surface:

- **Connection:** IPv4, IPv6 and host names, TSAP routing, COTP and PDU negotiation,
  deadlines on every exchange, serialized requests and bounded, conservative reconnects.
- **Memory:** data blocks, inputs, outputs, markers, counters and timers, split to the
  negotiated PDU; multi-variable reads and writes with per-item results; typed DB values
  (8- to 64-bit integers, REAL, LREAL, bits, STRING, WSTRING).
- **Management:** SZL reads and the typed queries built on them (order code, CPU and CP
  information, protection, CPU state), the PLC clock, hot and cold start, stop, and session
  passwords.
- **Blocks:** counts, lists and metadata, MC7 and full uploads, PLC-driven downloads,
  delete, compress, RAM-to-ROM copy, the force table and process-image overrides, and a
  validated raw exchange.
- **Modelled with proofs, not used by the client:** PLC4X and nodeS7 tag addresses, LOGO!
  VM addresses, partner BSEND frames and the layout of standard-access data blocks.

Controllers: read-only runs on a CPU 315-2 DP and on S7-1200/1500 CPUs in a remote lab
(reads, counters and timers, block metadata and a 12-fragment upload), and replays of
public S7-300 captures. Nothing has been written to a controller yet: writes, downloads,
CPU control, clock setting and passwords must be validated on each target CPU and firmware
before operational use. S7CommPlus is a different protocol; see
[s7commplus-lean](https://github.com/gijzelaerr/s7commplus-lean).

[docs/CLIENT.md](docs/CLIENT.md) describes the operations, deadlines, retries and write
outcomes in detail, [the completion matrix](docs/COMPLETENESS.md) what is checked for each,
and [docs/RELEASE.md](docs/RELEASE.md) the supported profiles and release gates.

## What is proved

Every theorem cited here, in [docs/COMPLETENESS.md](docs/COMPLETENESS.md) and in the other
documents the audit reads is checked by `lake exe s7-lean-axioms`, which also fails if a
project theorem depends on an axiom beyond `propext`, `Classical.choice` and `Quot.sound`
(no `sorry`). `LeanS7.CoreProtocolAssurance` states the boundary of the classic S7 core in
one proposition, proved by `LeanS7.coreProtocolAssurance`.

| Area | Modules | Main theorems |
| --- | --- | --- |
| TPKT, COTP and S7 framing | `TPKT`, `COTP`, `S7`, `Protocol`, `Assurance` | Round trips (`TPKT.decode_encode`, `COTP.decodeData_encodeData`), canonical forms (`TPKT.decode_canonical`, `Protocol.decodeJob_canonical`, `Protocol.decodeResponse_canonical`) |
| Response decoders | `ResponseDecoderAssurance`, `MultiResponseAssurance`, `CanonicalResponseAssurance` | Extent contracts (`decodeSetupCommunication_contract`, `decodeUploadFragment_contract`, `decodeSzl_contract`), `S7.decodeAreaRead_size`, `S7.decodeAreaReadMany_canonical` |
| Chunking and the IO loops | `Chunking`, `MultiValidation`, `IOPlan`, `IOPlanAssurance` | `Chunking.writeSlices_complete`, `MultiValidation.counterTimer_chunk_addresses`, `IOPlan.readAreaLoop_complete`, `IOPlan.writeAreaLoop_complete` |
| Request correlation and serialization | `Correlation`, `Lifecycle`, `RetryPolicy` | `Gate.mayStart_unique`, `Gate.mayStart_after_earlier`, `Gate.submit_sequence` |
| Typed values and the clock | `Value`, `ValueCodecAssurance`, `ClockCodecAssurance` | `Value.decodeString_canonical`, `Value.decodeWString_canonical`, `getReal_putReal_surrounded_bits`, `S7.decodePlcDateTime_canonical` |
| Tag addresses, LOGO!, partner frames | `TagAddress`, `Logo`, `Partner` | `TagAddress.parsePlc4x_renderPlc4x`, `Logo.parseVm_renderVm`, `Partner.decodeBsend_encodeBsend`, `Partner.decodeBsend_canonical` |
| Standard-access DB layout | `DbLayout` | `DbLayout.layoutDb_disjoint`, `DbLayout.layoutDb_inside`, `DbLayout.layoutDb_aligned` |

**Not proved:** the sockets and the exchange each IO loop calls (encoding, PDU checks,
retransmission, decoding) beyond the loops themselves; that the IO promise chain realizes
the proved gate order (a runtime check guards it); NaN payloads of REAL and LREAL; and
anything only a controller decides, such as field semantics, timezone and firmware
behaviour. Those rest on the evidence below.

## Testing

Every claim above rests on a layer of evidence; none of them is controller qualification.
Optional checks need extra tools and are not part of the library.

| Evidence | How to run | What it shows | Report |
| --- | --- | --- | --- |
| Checked theorems | `lake exe s7-lean-axioms` | Every theorem (1,437) uses only standard axioms; every theorem the docs cite exists; every codec is stated in a theorem or listed in [COVERAGE.md](docs/COVERAGE.md). | [completeness matrix](docs/COMPLETENESS.md) |
| Conformance corpus | `lake exe s7-lean-conformance ...`, [release](https://github.com/gijzelaerr/s7-lean/releases/tag/corpus-v1-1.1.0) | Versioned, language-neutral vectors generated from the Lean model. | [corpus README](conformance/v1/README.md) |
| Emulator, peers, native Snap7 | `python integration/run.py` (also on Windows) | The client against python-snap7's emulator, scripted fault peers and the official native Snap7 server. | [native interop](reports/native-interop-2026-09-24.md) |
| python-snap7 differential | `python integration/python_snap7_consumer.py` | 590 corpus cases (every array; 113 added for conversations, continuations and operations) against python-snap7; a reviewed baseline per version. | [3.8.0](reports/python-snap7-3.8.0-2026-12-09.md), [3.5.0](reports/python-snap7-3.5.0-2026-11-19.md), [3.4.0](reports/python-snap7-3.4.0-2026-11-08.md), [3.3.1](reports/python-snap7-3.3.1-2026-11-02.md), [3.2.1](reports/python-snap7-3.2.1-2026-10-07.md), [fixes verified](reports/python-snap7-fixes-verified-2026-10-07.md) |
| Native Snap7 client | `python integration/native_client_requests.py --library <native library> --check`, `python integration/native_client_chunks.py ... --check` | The official native client's recorded requests for 60 operations, their follow-up requests and the chunk sequences of multi-request transfers; the Lean encoders match 59 request vectors byte for byte. Found the follow-up method error, and that counters and timers advance chunk addresses differently across implementations; an S7-300 has since shown that the native client's byte step is wrong. | [request audit](reports/native-client-request-audit-2026-10-08.md), [sweep](reports/native-client-sweep-2026-10-10.md) |
| Differential fuzzing | `lake build s7-lean-decode`, `python integration/python_snap7_fuzz.py` | Mutated PDUs: python-snap7 never decodes a different value from an input both accept. | [fuzzing](reports/python-snap7-fuzz-2026-10-07.md) |
| Wireshark dissector | `python integration/wireshark_corpus.py` (needs `tshark`) | An independent decoder agrees on 73 accepted probes, with no disagreement. | [Wireshark](reports/wireshark-corpus-2026-10-07.md) |
| Real controller captures | `python integration/real_captures.py` (downloads public captures) | 351 checks agree on five S7-300 captures and one block-upload trace; also run weekly in CI. | [real captures](reports/real-s7-300-captures-2026-10-07.md) |
| Counters and timers on an S7-300 | Offline vectors in `lake exe s7-lean-tests` (`RealS7300CounterTimerTests`) | One CPU 315-2 DP: the address of a counter or timer is its number, odd numbers included; a long read advances by elements; numbers above 255 are refused. Read with python-snap7 and s7-lean, reads only. | [counters and timers](reports/real-s7-300-counters-timers-2026-12-01.md) |
| Block upload from an S7-300 | Offline vectors in `lake exe s7-lean-tests` (`RealS7300UploadTests`) | One CPU 315-2 DP at PDU 240: s7-lean and python-snap7 uploaded a 12-fragment block with identical bytes. The vectors hold no block contents. | [block upload](reports/real-s7-300-block-upload-2026-12-02.md) |

Differences found this way were reported upstream and fixed in python-snap7 (see the
reports). `s7-lean-cli` and `s7-lean-decode` are tools outside the library import graph.

[docs/EVIDENCE.md](docs/EVIDENCE.md) describes the corpora, the transfer properties and the
seeded campaigns in detail.

## Build and use

The toolchain is pinned in `lean-toolchain`. Install [Lean through
`elan`](https://lean-lang.org/install/), then run:

```console
lake build s7-lean s7-lean-tests s7-lean-conformance s7-lean-fuzz s7-lean-axioms s7-lean-cli s7-lean-decode
lake exe s7-lean-tests
lake exe s7-lean-axioms
python -m pip install "python-snap7==3.0.0"
python integration/run.py
```

[`conformance/v1/`](conformance/v1/README.md) is the language-neutral corpus generated
from the model, with its versioning rules; `lake exe s7-lean-conformance` regenerates it and
`python integration/conformance.py check-oracle ORACLE` checks any implementation's decoder
oracle against it. [docs/RELEASE.md](docs/RELEASE.md) shows how to depend on the library
from another Lake package.

Reading a data block from Lean:

```lean
import LeanS7

open LeanS7 Std.Net

def readBytes : IO ByteArray := do
  let some address := IPv4Addr.ofString "192.168.1.10"
    | throw <| IO.userError "invalid PLC address"
  let client ← Client.connect {
    endpoint := .ipv4 address
    rack := 0
    slot := 2
    connectTimeoutMs := some 5000
    operationTimeoutMs := some 5000
    reconnectRetries := 2
  }
  try
    let value ← client.dbRead 1 0 4
    let markers ← client.markersRead 0 16
    let temperature ← client.dbReadReal 1 32
    let label ← client.dbReadString 1 64
    let cpu ← client.getCpuInfo
    let state ← client.getCpuState
    let clock ← client.getPlcDateTime
    client.disconnect
    return value
  catch error =>
    try client.disconnect catch _ => pure ()
    throw error
```

`s7-lean-cli` is a read-only-by-default command-line tool for hands-on testing; writes,
CPU control and block deletion need `--allow-write`:

```console
lake exe s7-lean-cli --host 192.0.2.10 --slot 2 info
lake exe s7-lean-cli --host 192.0.2.10 read db 1 0 16
lake exe s7-lean-cli --host 192.0.2.10 read c 0 256
```

[docs/CLI.md](docs/CLI.md) is its full contract, which ports to other languages follow.

## Documentation

- [docs/CLIENT.md](docs/CLIENT.md): the client's operations, deadlines, retries, write
  outcomes and design.
- [docs/COMPLETENESS.md](docs/COMPLETENESS.md): the completeness contract, a feature and
  assurance matrix, the decoder inventory and its gates.
- [docs/COVERAGE.md](docs/COVERAGE.md): the codecs not yet stated in a theorem, which the
  axiom audit checks.
- [docs/EVIDENCE.md](docs/EVIDENCE.md): the corpora, transfer properties and seeded
  campaigns.
- [docs/CLI.md](docs/CLI.md): the command-line contract.
- [docs/RELEASE.md](docs/RELEASE.md): package usage, supported profiles and release gates.
- [docs/plans/](docs/plans/): the coverage plan and the canonical-decoding plan, with the
  owner's decisions.
- [docs/releases/](docs/releases/) and [reports/](reports/): release notes and dated
  evidence reports.

## Related projects

This project is one of a family of open-source Siemens S7 libraries and tools:

**Classic S7 (S7-300/400, and PUT/GET on S7-1200/1500)**

- [python-snap7](https://github.com/gijzelaerr/python-snap7): Python client, server emulator and tools (`pip install python-snap7`).

**S7CommPlus (S7-1200/1500)**

- [s7commplus-python](https://github.com/gijzelaerr/s7commplus-python): Python client and server emulator (`pip install s7commplus`); the behavioural reference for the other implementations.
- [s7commplus-lean](https://github.com/gijzelaerr/s7commplus-lean): Lean 4 implementation with machine-checked codec properties; its conformance corpus checks the other implementations.
- [s7commplus-c](https://github.com/gijzelaerr/s7commplus-c): C11 client with a header-only C++17 wrapper.
- [s7commplus-go](https://github.com/gijzelaerr/s7commplus-go): Go client.
- [s7commplus-rust](https://github.com/gijzelaerr/s7commplus-rust): Rust client.
- [s7commplus-java](https://github.com/gijzelaerr/s7commplus-java): Java client.

**Applications, research and test material**

- [ha-s7](https://github.com/gijzelaerr/ha-s7): Home Assistant integration built on python-snap7 and s7commplus-python.
- [s7-ground-truth](https://github.com/gijzelaerr/s7-ground-truth): TIA Portal test project with expected values, for checking S7 client libraries against real PLCs.
- [s7commplus-research](https://github.com/gijzelaerr/s7commplus-research): Research behind the V1 SessionKey implementation of s7commplus-python.

## License

MIT; see [LICENSE](LICENSE). Siemens, S7, SIMATIC and TIA Portal are trademarks of
Siemens AG. This project is not affiliated with or endorsed by Siemens.
