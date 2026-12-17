--------------------------- MODULE AsyncClient ---------------------------
(* python-snap7's AsyncClient._send_receive: tasks share one connection behind an
   asyncio.Lock. A task takes the next sequence number when it builds its request, takes
   the lock, sends, and reads replies until one carries its sequence number, skipping at
   most MaxStale replies of other requests. A task can be cancelled (asyncio.wait_for, a
   caller's timeout) after sending and before its reply is read: the lock is released and
   the reply stays in the stream for a later task to skip. The PLC answers in order. *)
EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS Tasks, MaxStale

VARIABLES
  pc,        \* task -> "idle", "built", "sent", "done", "stale", "cancelled"
  mySeq,     \* task -> the sequence number in its request
  got,       \* task -> the sequence number of the reply it returned
  tries,     \* task -> replies it skipped
  nextSeq,   \* the protocol's shared counter
  lock,      \* the task holding the lock, or 0
  plc,       \* requests the PLC has not answered yet, in order
  stream,    \* replies waiting to be read, in order
  sends      \* number of frames sent while the lock was held by the sender

vars == <<pc, mySeq, got, tries, nextSeq, lock, plc, stream, sends>>

Init ==
  /\ pc = [t \in Tasks |-> "idle"]
  /\ mySeq = [t \in Tasks |-> 0]
  /\ got = [t \in Tasks |-> 0]
  /\ tries = [t \in Tasks |-> 0]
  /\ nextSeq = 1
  /\ lock = 0
  /\ plc = <<>>
  /\ stream = <<>>
  /\ sends = 0

\* Build the request: the shared counter is read before the lock is taken.
Build(t) ==
  /\ pc[t] = "idle"
  /\ pc' = [pc EXCEPT ![t] = "built"] /\ mySeq' = [mySeq EXCEPT ![t] = nextSeq]
  /\ nextSeq' = nextSeq + 1
  /\ UNCHANGED <<got, tries, lock, plc, stream, sends>>

\* Take the lock and send.
Send(t) ==
  /\ pc[t] = "built" /\ lock = 0
  /\ lock' = t /\ pc' = [pc EXCEPT ![t] = "sent"]
  /\ plc' = Append(plc, mySeq[t]) /\ sends' = sends + 1
  /\ UNCHANGED <<mySeq, got, tries, nextSeq, stream>>

Answer ==
  /\ plc /= <<>>
  /\ stream' = Append(stream, Head(plc)) /\ plc' = Tail(plc)
  /\ UNCHANGED <<pc, mySeq, got, tries, nextSeq, lock, sends>>

Receive(t) ==
  /\ pc[t] = "sent" /\ lock = t /\ stream /= <<>>
  /\ stream' = Tail(stream)
  /\ IF Head(stream) = mySeq[t]
       THEN /\ pc' = [pc EXCEPT ![t] = "done"] /\ got' = [got EXCEPT ![t] = Head(stream)]
            /\ lock' = 0 /\ UNCHANGED tries
       ELSE IF tries[t] < MaxStale
              THEN /\ tries' = [tries EXCEPT ![t] = tries[t] + 1] /\ UNCHANGED <<pc, got, lock>>
              ELSE /\ pc' = [pc EXCEPT ![t] = "stale"] /\ lock' = 0 /\ UNCHANGED <<got, tries>>
  /\ UNCHANGED <<mySeq, nextSeq, plc, sends>>

\* The caller cancels the task while it waits for its reply; `async with` releases the lock.
Cancel(t) ==
  /\ pc[t] = "sent" /\ lock = t
  /\ pc' = [pc EXCEPT ![t] = "cancelled"] /\ lock' = 0
  /\ UNCHANGED <<mySeq, got, tries, nextSeq, plc, stream, sends>>

Finished ==
  /\ \A t \in Tasks : pc[t] \in {"done", "stale", "cancelled"}
  /\ UNCHANGED vars

Next ==
  \/ \E t \in Tasks : Build(t) \/ Send(t) \/ Receive(t) \/ Cancel(t)
  \/ Answer
  \/ Finished

Spec == Init /\ [][Next]_vars

Range(s) == {s[i] : i \in 1..Len(s)}

\* A task returns only the reply to its own request.
NoWrongReply == \A t \in Tasks : pc[t] = "done" => got[t] = mySeq[t]

\* At most one task is between sending and its reply (or giving up).
OneAtATime == \A t, u \in Tasks : (pc[t] = "sent" /\ pc[u] = "sent") => t = u

\* Sequence numbers are never shared by two requests.
SeqUnique == \A t, u \in Tasks : (pc[t] /= "idle" /\ pc[u] /= "idle" /\ t /= u) => mySeq[t] /= mySeq[u]

\* A task gives up on stale replies only when its own reply cannot arrive any more.
StaleOnlyWhenLost ==
  \A t \in Tasks : pc[t] = "stale" => mySeq[t] \notin Range(stream) \cup Range(plc)
=============================================================================
