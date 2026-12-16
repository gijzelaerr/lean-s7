---------------------------- MODULE Transfer ----------------------------
(* One block upload or download on a connection, as python-snap7's Client.upload and
   Client.download run them, with the PLC's transfer state. Upload: START_UPLOAD, UPLOAD
   until the last fragment, END_UPLOAD. Download: REQUEST_DOWNLOAD, then the PLC asks for
   each fragment and finally sends DOWNLOAD_ENDED, which the client answers. Any reply or
   PLC request can be one the client refuses (a protocol error), and the connection can
   drop at any time; a dropped connection ends the PLC's transfer. With CloseOnError the
   client closes the connection when the operation fails (s7-lean: Client.uploadBlockValue
   ends the upload and closes, Client.downloadBlock closes); without it the operation raises
   and the connection stays open (python-snap7). *)
EXTENDS Naturals

CONSTANTS CloseOnError, Fragments

VARIABLES
  op,        \* "upload" or "download"
  pc,        \* client: "start", "transfer", "end", "ok", "error"
  sent,      \* fragments transferred
  conn,      \* "up" or "down"
  plcOpen    \* the PLC holds an open transfer for this connection

vars == <<op, pc, sent, conn, plcOpen>>

Init ==
  /\ op \in {"upload", "download"}
  /\ pc = "start" /\ sent = 0 /\ conn = "up" /\ plcOpen = FALSE

\* The first exchange: the PLC opens the transfer and the client accepts the reply.
Start ==
  /\ pc = "start" /\ conn = "up"
  /\ plcOpen' = TRUE /\ pc' = "transfer"
  /\ UNCHANGED <<op, sent, conn>>

\* One fragment: an UPLOAD exchange, or a PLC fragment request and the client's answer.
Fragment ==
  /\ pc = "transfer" /\ conn = "up" /\ sent < Fragments
  /\ sent' = sent + 1
  /\ pc' = IF sent + 1 = Fragments THEN "end" ELSE "transfer"
  /\ UNCHANGED <<op, conn, plcOpen>>

\* END_UPLOAD, or the answer to DOWNLOAD_ENDED: the PLC closes the transfer.
End ==
  /\ pc = "end" /\ conn = "up"
  /\ plcOpen' = FALSE /\ pc' = "ok"
  /\ UNCHANGED <<op, sent, conn>>

\* The client refuses a reply or PLC request (a corrupt frame, an error code, a fragment
\* limit): the PLC's transfer was opened by the first exchange, or is opened by this one.
Refuse ==
  /\ pc \in {"start", "transfer", "end"} /\ conn = "up"
  /\ plcOpen' = (pc /= "start" \/ plcOpen)
  /\ IF CloseOnError
       THEN /\ conn' = "down" /\ pc' = "error"
       ELSE /\ pc' = "error" /\ UNCHANGED conn
  /\ UNCHANGED <<op, sent>>

\* The connection drops; the PLC ends any transfer of it.
Drop ==
  /\ conn = "up" /\ pc \in {"start", "transfer", "end"}
  /\ conn' = "down" /\ pc' = "error" /\ plcOpen' = FALSE
  /\ UNCHANGED <<op, sent>>

\* After a close the PLC ends the transfer of that connection.
PlcNotices ==
  /\ conn = "down" /\ plcOpen
  /\ plcOpen' = FALSE
  /\ UNCHANGED <<op, pc, sent, conn>>

Finished == pc \in {"ok", "error"} /\ ~(conn = "down" /\ plcOpen) /\ UNCHANGED vars

Next == Start \/ Fragment \/ End \/ Refuse \/ Drop \/ PlcNotices \/ Finished

Spec == Init /\ [][Next]_vars /\ WF_vars(PlcNotices)

\* Once the operation has returned and the connection is still open, the PLC holds no
\* transfer for it: the next request on that connection is not refused for a transfer in
\* progress (python-snap7's server answers every job but a download step with 0x8104 then).
EndedOrClosed == (pc \in {"ok", "error"} /\ conn = "up") => ~plcOpen

\* A successful operation transferred every fragment.
OkIsComplete == pc = "ok" => sent = Fragments
=============================================================================
