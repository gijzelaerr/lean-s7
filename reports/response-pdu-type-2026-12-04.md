# PDU type of classic S7 job responses — 2026-12-04

`S7.validateResponse` used to check the reference, the error status and the function
code of a job response, but not its PDU type, so every decoder built on it accepted a
plain ACK (type 2) and ACK_DATA (type 3) alike (the former witness
`S7.decodeDbWrite_ack_type_not_injective`). This report records which type real and
reference endpoints send for each response kind, and why lean-s7 now requires ACK_DATA
for error-free replies.

## Evidence

Counts are PLC-to-client responses only (replies the engineering tool sends to
PLC-driven download jobs are excluded). "Real" rows are controller traffic; the
emulator and native rows are source reviews of the pinned servers.

| Response kind (function) | Public real captures (`integration/real_captures.py`) | Pinned real-controller vectors | python-snap7 emulator 3.0.0 / 3.5.0 | Native Snap7 server (rev. `30f37da`) |
| --- | --- | --- | --- | --- |
| Setup communication (`0xF0`) | ACK_DATA ×12 (all six captures) | ACK_DATA: CPU 1211C, S7-1500 (`RealControllerTests`) | ACK_DATA | ACK_DATA |
| Read variable (`0x04`) | ACK_DATA ×5 (libnodave demo, CISA trace) | ACK_DATA: S7-1200/1500 DB reads and per-item refusals; S7-300 counter/timer reads ×8 | ACK_DATA | ACK_DATA |
| Write variable (`0x05`) | ACK_DATA ×6 | ACK_DATA: S7-1200/1500 write and per-item refusal | ACK_DATA | ACK_DATA |
| Start upload (`0x1D`) | ACK_DATA ×4; one refusal as ACK, error `0xD20C`, no parameters | ACK_DATA ×2 (S7-300 block upload) | ACK_DATA | refusal only: ACK, "need password" |
| Upload (`0x1E`) | ACK_DATA ×4 | ACK_DATA ×2 | ACK_DATA | refusal only: ACK |
| End upload (`0x1F`) | ACK_DATA ×4 | ACK_DATA ×1 | ACK_DATA | refusal only: ACK |
| Request download (`0x1A`) | ACK_DATA ×1 | none | ACK_DATA | refusal only: ACK |
| PI service / start (`0x28`) | ACK_DATA ×4 (one in the download capture, three in the CISA trace) | none | ACK_DATA | ACK_DATA |
| Stop (`0x29`) | ACK_DATA ×1 (CISA trace) | none | ACK_DATA | ACK_DATA |
| Any refusal (non-zero error class or code) | ACK, no parameters (the start-upload refusal above) | — | ACK, no parameters (`_build_error_response`, every call has a non-zero code) | ACK, no parameters (upload and download) |

The real captures are the five Wireshark S7-300 samples and the CISA icsnpp-s7comm
trace replayed by `integration/real_captures.py` (the controller behind the CISA trace
is not identified). The pinned real-controller vectors are those in
`RealDeviceTests`, `RealControllerTests`, `RealS7300CounterTimerTests` and
`RealS7300UploadTests`.

Not endpoint evidence: the conformance corpus (`conformance/v1`) is generated from the
Lean model and holds only ACK_DATA job responses; the Wireshark corpus cross-check
dissects those same generated PDUs. Native Snap7's client does not check the response
PDU type, and python-snap7's client accepts ACK, ACK_DATA and USER_DATA alike; neither
says what a PLC sends.

## Conclusion

No source sends an error-free reply to any of these jobs as a plain ACK. A plain ACK
appears only as a refusal with a non-zero error and no parameters, which
`validateResponse` already rejected through the error check. The evidence is thin for
request download (one real reply) and for stop (one real reply, from the unidentified
controller of the CISA trace), but it is consistent everywhere and no source
contradicts it.

## Change

`validateResponse` now rejects an error-free response whose PDU type is not ACK_DATA
with `invalidField 1`. The check comes after the error check, so a plain-ACK refusal is
still reported as the PLC error (`remoteFailure`). It applies to every decoder built
on `validateResponse`: DB and area reads and writes, the multi-item decoders, setup
communication, start upload, upload, end upload and request download.

PLC control is the exception. Stop, hot and cold start, compress, copy RAM to ROM,
delete and insert block have already run when the reply arrives, and only two real
replies (one stop, one start) back the stricter check; there is none for compress,
copy RAM to ROM or delete. Rejecting an error-free plain ACK there would report a
failure for a command that took effect, and could lead an operator to repeat it. So
`decodePlcControl` validates with `validateAcknowledgement`, which makes the same
checks apart from the PDU type and accepts ACK and ACK_DATA alike, as before
(`S7.decodePlcControl_accepts_ack`).
USER_DATA responses (type 7) are decoded separately and are unaffected.

Theorems: `S7.validateResponse_ackData`, `S7.validateResponse_rejects_pduType`, the
per-decoder `…_ackData` lemmas, `S7.decodeResponse_ackData_injective` and the
injectivity of the fully determined decoders (`S7.decodeDbWrite_injective`,
`S7.decodeDbRead_injective`, `S7.decodeAreaWriteMany_injective`,
`S7.decodeEndUpload_injective`, `S7.decodeRequestDownloadAck_injective`,
`S7.decodeUploadFragment_injective`). The former witness is replaced by
`S7.decodeDbWrite_rejects_ack` and `S7.decodeDbWrite_ack_refusal`. Regression tests flip
real captured replies to type 2 and expect the PDU-type rejection, and check that the
captured plain-ACK refusal still reports the PLC error.

## Limits

The pinned read and write evidence comes from S7-300, S7-1200 and S7-1500 controllers
and the two emulators. A search of public issue threads, library fixtures and capture
collections (2026-12-04) found, for the other families:

- LOGO!: an error-free read-variable reply logged by nodeS7 is ACK_DATA
  (<https://github.com/st-one-io/node-red-contrib-s7/issues/30#issuecomment-450216522>).
  nodeS7 rejects any read or write reply that is not ACK_DATA and lists LOGO! 0BA8
  as supported.
- S7-200 SMART (inferred from V memory, the device is not named): setup and read
  replies are ACK_DATA (<https://github.com/robinson/gos7/issues/19>).
- S7-200 with a CP 243-1, and most gateways: no reply bytes found.
- An IBH Link S7++ gateway in front of an S7-300 answered a read with an error-free
  plain ACK without parameters or data
  (<https://github.com/S7NetPlus/s7netplus/issues/439>), and the read failed. No
  decoder can accept that reply: it carries no function code and no items, so it
  was rejected before this change too, at the function check. It is now rejected at
  the PDU type, with a clearer message. nodeS7 lists IBH units as tested while
  requiring ACK_DATA, so this looks like a routing failure, not the gateway's normal
  reply.

Every other plain ACK found in those sources is a refusal with a non-zero error
(PUT/GET disabled `0x8104`, PDU size `0x8500`). If a controller is ever seen sending
an error-free plain ACK with parameters for one of these jobs, that kind should be
made lenient again (as PLC control is) and the capture added here.
