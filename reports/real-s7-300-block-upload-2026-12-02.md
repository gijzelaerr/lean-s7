# Block upload from a physical S7-300 — 2026-12-02

A multi-fragment block upload from a real controller, for issue #24. Uploading only reads: nothing
on the CPU was changed, and the controller's owner agreed to it beforehand.

## What was run

- **Controller:** CPU 315-2 DP (6ES7 315-2AG10-0AB0, FW V2.0.8) with a CP 343-1, rack 0 slot 2, in
  RUN. Negotiated PDU 240.
- **Clients:** python-snap7 (`3c69cdb`, after 3.6.0) `full_upload`, and lean-s7 (`7745248`)
  `Client.fullUpload` and `Client.upload`, from a small program, since `lean-s7-cli` has no
  upload command.
- **Blocks:** OB1 and FC12. Both are logic blocks of the owner's test program; their contents are
  not published.

## Results

| Block | Load size | MC7 size | Fragments | python-snap7 and lean-s7 |
|---|---|---|---|---|
| OB1 | 144 | 34 | 1 (144 bytes) | identical 144 bytes |
| FC12 | 2658 | 2572 | 12 (11 × 222, then 216) | identical 2658 bytes |

The load sizes appear in three places that agree: the ASCII length in the start-upload reply, the
sum of the fragments, and the CPU's block info (read with python-snap7). The MC7 sizes in the block header
and in the block info agree too.

On the wire, for both clients:

- The start-upload request names the block as `_0800001A` (OB1) and `_0C00012A` (FC12). The reply
  gives upload id 7 and the load size: `...0007 07 30303032363538` is id 7 and `"0002658"`.
- Each fragment but the last fills the PDU: 240 bytes, of which 222 are block data. Parameter byte 1
  is `01` while more follows and `00` on the last fragment.
- The end-upload reply is the bare function code `1f`. The CPU was still in RUN after python-snap7's
  uploads.
- Later the same morning, after further sessions that also read the clock, the CP accepted TCP but
  closed each new connection right after the COTP connection request. The owner's engineering software
  could not reach the CPU either, and a power cycle fixed it. The cause is unknown; nothing here shows
  that the uploads caused it or that they did not.

## MC7 and full upload

This run does **not** show a separate MC7 upload. `Client.upload` sends the same requests as
`Client.fullUpload` and cuts the MC7 part out of the result (bytes 36 to 36 + MC7 size). What the run
supports is that the header field it reads is right: the size at offset 34 equals the CPU's own
block info for both blocks.

## What it does not establish

- PDU 240 only. This CPU does not offer 480, so that half of #24 is open.
- One CPU and firmware, two logic blocks. No DB (the CPU had none), SDB, FB or system block.
- Interrupted, concurrent or password-protected uploads, and downloads.
- This is not a qualified profile in the sense of [docs/RELEASE.md](../docs/RELEASE.md); gate H1 as a
  whole stays open.

## Regression vectors

`LeanS7/RealS7300UploadTests.lean` pins the start, fragment and end requests and the start and end
replies as lean-s7 sent and received them. The fragment replies keep the captured header; the block
bytes after it are replaced by zeros, so the vectors contain no program code, IP address or serial
number.
