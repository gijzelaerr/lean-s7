---------------------------- MODULE Partner ----------------------------
(* A BSEND block sent in fragments to python-snap7's Partner.b_recv (_b_recv_loop). The
   sender sends a fragment and waits for its acknowledgement before the next; the first
   fragment announces the block length. The receiver acknowledges every fragment as it
   arrives and checks the reassembled length when the last one comes. A peer can announce a
   length that its fragments do not add up to (Lying). With AckBeforeCheck (python-snap7)
   the last fragment is acknowledged before the check, so the sender reports the block
   delivered while b_recv raises; otherwise the receiver refuses the last fragment. TCP
   keeps order; the connection can drop, which ends the transfer on both sides. *)
EXTENDS Naturals, Sequences

CONSTANTS AckBeforeCheck, Fragments, Lying

VARIABLES
  sent,       \* fragments the sender has sent
  acked,      \* fragments acknowledged to the sender
  wire,       \* fragments in flight (count; TCP keeps order)
  acks,       \* acknowledgements in flight
  got,        \* fragments the receiver reassembled
  announced,  \* the length the first fragment announced (in fragments)
  sender,     \* "sending", "done", "failed"
  receiver,   \* "receiving", "delivered", "refused", "failed"
  conn        \* "up" or "down"

vars == <<sent, acked, wire, acks, got, announced, sender, receiver, conn>>

Init ==
  /\ sent = 0 /\ acked = 0 /\ wire = 0 /\ acks = 0 /\ got = 0
  /\ announced \in IF Lying THEN {Fragments, Fragments + 1} ELSE {Fragments}
  /\ sender = "sending" /\ receiver = "receiving" /\ conn = "up"

\* Send the next fragment once the previous one is acknowledged.
Send ==
  /\ sender = "sending" /\ conn = "up" /\ sent = acked /\ sent < Fragments
  /\ sent' = sent + 1 /\ wire' = wire + 1
  /\ UNCHANGED <<acked, acks, got, announced, sender, receiver, conn>>

Receive ==
  /\ receiver = "receiving" /\ conn = "up" /\ wire > 0
  /\ wire' = wire - 1 /\ got' = got + 1
  /\ LET last == got + 1 = Fragments
         bad == last /\ got + 1 /= announced
     IN IF bad /\ ~AckBeforeCheck
          THEN /\ receiver' = "refused" /\ UNCHANGED acks
          ELSE /\ acks' = acks + 1
               /\ receiver' = IF ~last THEN "receiving" ELSE IF bad THEN "refused" ELSE "delivered"
  /\ UNCHANGED <<sent, acked, announced, sender, conn>>

Ack ==
  /\ sender = "sending" /\ conn = "up" /\ acks > 0
  /\ acks' = acks - 1 /\ acked' = acked + 1
  /\ sender' = IF acked + 1 = Fragments THEN "done" ELSE "sending"
  /\ UNCHANGED <<sent, wire, got, announced, receiver, conn>>

Drop ==
  /\ conn = "up" /\ (sender = "sending" \/ receiver = "receiving")
  /\ conn' = "down" /\ wire' = 0 /\ acks' = 0
  /\ sender' = IF sender = "sending" THEN "failed" ELSE sender
  /\ receiver' = IF receiver = "receiving" THEN "failed" ELSE receiver
  /\ UNCHANGED <<sent, acked, got, announced>>

\* The receiver refused: the sender waits for an acknowledgement that does not come and
\* times out.
Timeout ==
  /\ sender = "sending" /\ receiver \in {"refused", "failed"} /\ acks = 0
  /\ sender' = "failed"
  /\ UNCHANGED <<sent, acked, wire, acks, got, announced, receiver, conn>>

Finished ==
  /\ sender /= "sending" /\ receiver /= "receiving"
  /\ UNCHANGED vars

Next == Send \/ Receive \/ Ack \/ Drop \/ Timeout \/ Finished

Spec == Init /\ [][Next]_vars

\* The sender reports a block delivered only when the receiver delivered it.
DoneMeansDelivered == sender = "done" => receiver = "delivered"

\* No fragment is reassembled twice or lost: what the receiver holds is what was sent and
\* has arrived.
InOrderNoDuplicates == got + wire = sent \/ conn = "down"

\* A delivered block holds every fragment.
DeliveredIsWhole == receiver = "delivered" => got = Fragments
=============================================================================
