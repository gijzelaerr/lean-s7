import LeanS7.Transport

/-! Gate H2: a send to a peer that has stopped reading ends within its budget,
    and closing a socket cancels a send that has no budget. Every case runs
    against a loopback listener that accepts and then never reads, so the
    payload fills the socket buffers and the send cannot complete. -/

namespace LeanS7.HardCloseTests

open Std Std.Net Std.Async

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw <| IO.userError message

private def await (operation : Async α) : IO α := do
  (← operation.toIO).block

/-- Sent repeatedly until the socket buffers are full. Windows buffers more
    than one such chunk, so no single send is assumed to block. -/
private def chunk : ByteArray := ByteArray.mk (Array.replicate (4 * 1024 * 1024) 0x5A)

/-- Upper bound on what any platform buffers for a peer that never reads. -/
private def maxChunks : Nat := 512

/-- Keep sending without a budget; this only ends when a send fails. -/
private def sendForever (socket : TCP.Socket.Client) : IO Unit := do
  for _ in [0:maxChunks] do
    await (socket.send chunk)
  throw <| IO.userError s!"{maxChunks} chunks were sent to a peer that never reads"

/-- A connected client socket whose peer accepted the connection and never
    reads from it. The peer socket is returned so it stays open. -/
private def stalledPair : IO (TCP.Socket.Server × TCP.Socket.Client × TCP.Socket.Client) := do
  let server ← TCP.Socket.Server.mk
  server.bind (SocketAddressV4.mk (IPv4Addr.ofParts 127 0 0 1) 0)
  server.listen 1
  let port := (← server.getSockName).port
  let accepted ← server.accept.toIO
  let client ← TCP.Socket.Client.mk
  await (client.connect (SocketAddressV4.mk (IPv4Addr.ofParts 127 0 0 1) port))
  let peer ← accepted.block
  return (server, client, peer)

private def closeAll (server : TCP.Socket.Server) (sockets : List TCP.Socket.Client) : IO Unit := do
  for socket in sockets do socket.close
  server.close

private def elapsedSince (start : Nat) : IO Nat := do
  return (← IO.monoMsNow) - start

/-- `sendBytes` with a budget ends with a timeout and leaves the socket closed. -/
private def boundedSendTimesOut : IO Unit := do
  let (server, client, peer) ← stalledPair
  try
    let start ← IO.monoMsNow
    let deadline := some (start + 300)
    let mut outcome := none
    for _ in [0:maxChunks] do
      try Transport.sendBytesUntil client chunk deadline
      catch error =>
        outcome := some error
        break
    let elapsed ← elapsedSince start
    let some error := outcome
      | throw <| IO.userError s!"{maxChunks} chunks were sent to a peer that never reads"
    require (classifyClientError error == .timeout) s!"stuck send failed with {error}, not a timeout"
    require (elapsed < 5000) s!"stuck send took {elapsed} ms against a 300 ms budget"
    let reused ← try
      Transport.sendBytes client (ByteArray.mk #[1]) (some 1000)
      pure true
    catch _ => pure false
    require (!reused) "the socket still accepted a send after its send timed out"
    IO.println s!"hard close: bounded stuck send timed out after {elapsed} ms"
  finally
    closeAll server [client, peer]

/-- `close` cancels a send that has no budget at all. -/
private def closeCancelsUnboundedSend : IO Unit := do
  let (server, client, peer) ← stalledPair
  try
    let pending ← IO.asTask (sendForever client)
    IO.sleep 500
    require (!(← IO.hasFinished pending)) "the unbounded send finished before the close"
    let start ← IO.monoMsNow
    Transport.close client
    let result ← IO.wait pending
    let elapsed ← elapsedSince start
    match result with
    | .ok _ => throw <| IO.userError "the cancelled send reported success"
    | .error _ => pure ()
    require (elapsed < 5000) s!"close took {elapsed} ms to cancel the pending send"
    IO.println s!"hard close: close cancelled an unbounded send after {elapsed} ms"
  finally
    closeAll server [client, peer]

/-- `disconnect` with a budget returns in bounded time while an earlier send is
    stuck, and it cancels that send. -/
private def disconnectEndsStuckConnection : IO Unit := do
  let (server, client, peer) ← stalledPair
  try
    let pending ← IO.asTask (sendForever client)
    IO.sleep 500
    let connection : Transport.Connection := {
      socket := client, localReference := 1, remoteReference := 2, tpduSizeExponent := 10 }
    let start ← IO.monoMsNow
    try Transport.disconnect connection (some 300) catch _ => pure ()
    let elapsed ← elapsedSince start
    require (elapsed < 5000) s!"disconnect took {elapsed} ms against a 300 ms budget"
    match ← IO.wait pending with
    | .ok _ => throw <| IO.userError "the stuck send reported success after disconnect"
    | .error _ => pure ()
    IO.println s!"hard close: disconnect ended a stuck connection after {elapsed} ms"
  finally
    closeAll server [client, peer]

def run : IO Unit := do
  boundedSendTimesOut
  closeCancelsUnboundedSend
  disconnectEndsStuckConnection
  IO.println "hard close tests passed"

end LeanS7.HardCloseTests
