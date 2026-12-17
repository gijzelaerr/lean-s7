# TLA+ models

Lean proves properties of bytes and of single-threaded state machines. These models cover
what Lean cannot state well: tasks sharing a connection, acknowledgements lost with a
connection, transfers that end half-way, a peer that is told one thing while the other side
does another. TLC checks them in CI (`.github/workflows/ci.yml`, job "TLA+ models").

| Model | What it covers | Properties |
| --- | --- | --- |
| [Replay](Replay.tla) | a write whose acknowledgement is lost with the connection, in python-snap7's `Client` with `auto_reconnect` (`_send_receive_with_reconnect` reconnects and sends the request once more), while another party writes the same bytes | `NoReplayOverwrite`, `AppliedAtMostOnce`, `SuccessMeansApplied` |
| [AsyncClient](AsyncClient.tla) | python-snap7's `AsyncClient._send_receive`: tasks behind the `asyncio.Lock`, sequence numbers taken before the lock, replies skipped by sequence number (at most `max_stale_retries`), tasks cancelled after sending | `NoWrongReply`, `OneAtATime`, `SeqUnique`, `StaleOnlyWhenLost` |
| [Transfer](Transfer.tla) | a block upload or download (`Client.upload`, `Client.download`) with the PLC's transfer state, refused replies and dropped connections | `EndedOrClosed`, `OkIsComplete` |
| [Partner](Partner.tla) | a fragmented BSEND block into `Partner.b_recv` (`_b_recv_loop`), with a peer that may announce a wrong length and connections that drop | `DoneMeansDelivered`, `InOrderNoDuplicates`, `DeliveredIsWhole` |

Each passing configuration is the design s7-lean's client follows; each configuration that
must fail is python-snap7 as it is.

## python-snap7 behaviour found

TLC finds each of these, and a script in [trace/](trace) replays the counterexample against
python-snap7 itself (its `Server` as the PLC, a proxy on localhost to delay, corrupt or drop
frames). Each script exits 0 while python-snap7 still behaves as the model predicts.

- **A replayed write overwrites a later write** (`ReplayBug.cfg`, `NoReplayOverwrite`;
  [trace/replay.py](trace/replay.py)). With `auto_reconnect=True`, `db_write` whose
  acknowledgement is lost with the connection is sent again after the reconnect. If another
  party wrote the same bytes in between, its value is overwritten, and `db_write` returns
  success. s7-lean's client does not replay a potentially mutating request unless
  `allowPotentiallyMutatingRetries` is set (`RetryPolicy`, `retryBudgetAfter_mutating_default`)
  and reports the write as uncertain instead.
- **Cancelled requests make a later one fail** (`AsyncClientStale.cfg`, `StaleOnlyWhenLost`;
  [trace/stale.py](trace/stale.py)). A task cancelled after sending (for example by
  `asyncio.wait_for`) leaves its reply in the stream. After four such cancellations the next
  task skips three replies (`max_stale_retries`) and fails with "Max stale packet retries
  exceeded" although its own reply is the next frame. No task ever returns another task's
  reply (`NoWrongReply` holds). The model scales the limit down to one skip.
- **A failed transfer stays open on a live connection** (`TransferBug.cfg`, `EndedOrClosed`;
  [trace/transfer.py](trace/transfer.py)). When `Client.download` (or `Client.upload`)
  refuses a reply half-way it raises and keeps the connection, with the PLC's transfer still
  in progress; python-snap7's server then refuses every further job on that connection with
  0x8104. s7-lean ends the upload and closes, or closes after a failed download.
- **A BSEND block is acknowledged before it is checked** (`PartnerBug.cfg`,
  `DoneMeansDelivered`; [trace/partner.py](trace/partner.py)). `_b_recv_loop` acknowledges
  every fragment, the last one included, before it compares the reassembled length with the
  announced one; a peer whose fragments do not add up is told the block arrived while
  `b_recv` raises. Between python-snap7 peers, which announce the true length, every
  property holds (`PartnerHonest.cfg`).

## Trace validation

s7commplus-lean validates traces of s7commplus's subscription registry against its
`Resubscribe` model. The events of these models are timing on a socket (a cancelled task, a
lost acknowledgement, a frame corrupted in flight), which no python-snap7 object records, so
here the counterexamples are replayed against python-snap7 instead: each script in
[trace/](trace) forces the trace TLC printed and checks that python-snap7 ends in the state
the model predicts. They need python-snap7 and are not run in CI, because they pass while
python-snap7 keeps the behaviour.

## Running

```console
curl -sSLfO https://github.com/tlaplus/tlaplus/releases/download/v1.7.4/tla2tools.jar
python3 tla/check.py tla2tools.jar
python tla/trace/replay.py      # each needs python-snap7
python tla/trace/stale.py
python tla/trace/transfer.py
python tla/trace/partner.py
```

`check.py` runs every configuration: those without a recorded invariant must pass, the
others must fail on exactly the invariant listed for them.
