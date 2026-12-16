---------------------------- MODULE Replay ----------------------------
(* A write whose acknowledgement is lost, in python-snap7's synchronous Client with
   auto_reconnect: _send_receive_with_reconnect catches the connection error, reconnects
   and sends the rebuilt request once more. Another party (the PLC program, an HMI)
   writes the same DB bytes at any time. With ReplayWrites the client replays its write;
   without it the client reports that the write may or may not have been applied, as
   s7-lean's RetryPolicy does by default. *)
EXTENDS Naturals, Sequences

CONSTANT ReplayWrites   \* TRUE: python-snap7 with auto_reconnect=True

VARIABLES
  history,   \* the writes the PLC applied, in order: "C" the client's, "O" the other party's
  toPlc,     \* the client's request in flight (TRUE/FALSE)
  toClient,  \* the acknowledgement in flight
  conn,      \* "up" or "down"
  pc,        \* client: "send", "wait", "done", "uncertain", "failed"
  attempts,  \* requests the client sent
  otherDone  \* the other party wrote once

vars == <<history, toPlc, toClient, conn, pc, attempts, otherDone>>

Init ==
  /\ history = <<>>
  /\ toPlc = FALSE
  /\ toClient = FALSE
  /\ conn = "up"
  /\ pc = "send"
  /\ attempts = 0
  /\ otherDone = FALSE

Send ==
  /\ pc = "send" /\ conn = "up"
  /\ toPlc' = TRUE /\ pc' = "wait" /\ attempts' = attempts + 1
  /\ UNCHANGED <<history, toClient, conn, otherDone>>

PlcApplies ==
  /\ toPlc /\ conn = "up"
  /\ history' = Append(history, "C") /\ toPlc' = FALSE /\ toClient' = TRUE
  /\ UNCHANGED <<conn, pc, attempts, otherDone>>

Ack ==
  /\ pc = "wait" /\ toClient /\ conn = "up"
  /\ toClient' = FALSE /\ pc' = "done"
  /\ UNCHANGED <<history, toPlc, conn, attempts, otherDone>>

\* The connection drops: whatever is in flight is lost (the request may or may not have
\* been applied already).
Drop ==
  /\ conn = "up" /\ pc = "wait"
  /\ conn' = "down" /\ toPlc' = FALSE /\ toClient' = FALSE
  /\ UNCHANGED <<history, pc, attempts, otherDone>>

\* The client sees the connection error.
Fail ==
  /\ pc = "wait" /\ conn = "down"
  /\ IF ReplayWrites /\ attempts = 1
       THEN pc' = "send" /\ conn' = "up"       \* _do_reconnect, then the request once more
       ELSE /\ pc' = (IF attempts = 1 THEN "uncertain" ELSE "failed")
            /\ conn' = conn
  /\ UNCHANGED <<history, toPlc, toClient, attempts, otherDone>>

Other ==
  /\ ~otherDone
  /\ history' = Append(history, "O") /\ otherDone' = TRUE
  /\ UNCHANGED <<toPlc, toClient, conn, pc, attempts>>

\* The operation has ended and the other party has written: nothing left to happen.
Finished ==
  /\ pc \in {"done", "uncertain", "failed"} /\ otherDone
  /\ UNCHANGED vars

Next == Send \/ PlcApplies \/ Ack \/ Drop \/ Fail \/ Other \/ Finished

Spec == Init /\ [][Next]_vars

\* The client's write is never applied again after another party's later write: no
\* C .. O .. C in the PLC's history.
NoReplayOverwrite ==
  ~ \E i, j, k \in 1..Len(history) :
      i < j /\ j < k /\ history[i] = "C" /\ history[j] = "O" /\ history[k] = "C"

\* The client's write is applied at most once.
AppliedAtMostOnce ==
  Len(SelectSeq(history, LAMBDA w : w = "C")) <= 1

\* Success is reported only for a write the PLC applied.
SuccessMeansApplied == pc = "done" => \E i \in 1..Len(history) : history[i] = "C"
=============================================================================
