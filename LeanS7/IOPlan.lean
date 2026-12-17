import LeanS7.S7
import LeanS7.Chunking
import LeanS7.MultiValidation

/-!
The chunk loops of `Client.readArea`, `Client.writeArea`, `Client.readMulti` and
`Client.writeMulti`, generic over the monad and the per-chunk exchange. The client runs
these definitions in `IO` with its real exchange (reference allocation, encoding, PDU
checks, `exchangeWithRetries`, decoding); `IOPlanAssurance` runs the same definitions with
a recording exchange and proves which requests they issue. Each loop passes `retries` to
its first exchange and `0` to the later ones, and stops at the first exchange that fails
(a thrown error, or an item failure for the multi-item loops).
-/

namespace LeanS7.IOPlan

/-- The chunk loop of `Client.readArea`: request `count` elements at
    `result.nextStart start` for each planned chunk, appending each response. -/
def readAreaLoop {m : Type → Type} [Monad m] (area : S7.Area) (dbNumber : UInt16) (start : Nat)
    (exchange : (range : S7.MemoryRange) → Nat →
      m { data : ByteArray // data.size = range.count * range.area.elementSize })
    (consumed : Nat) (chunks : List Nat)
    (result : Chunking.ReadAssembly area.elementSize consumed) (retries : Nat) :
    m (Chunking.ReadAssembly area.elementSize (consumed + chunks.sum)) := do
  match hchunks : chunks with
  | [] => return (by simpa [hchunks] using result)
  | count :: rest =>
      let chunk ← exchange { area, dbNumber, start := result.nextStart start, count } retries
      let assembled ← readAreaLoop area dbNumber start exchange (consumed + count) rest
        (result.append chunk) 0
      return (by simpa [hchunks, List.sum_cons, Nat.add_assoc] using assembled)

/-- The chunk loop of `Client.writeArea`: write each planned chunk's slice of `payload`,
    `offset` counting payload bytes and `start` counting elements. -/
def writeAreaLoop {m : Type → Type} [Monad m] (area : S7.Area) (dbNumber : UInt16)
    (start : Nat) (payload : ByteArray)
    (exchange : S7.MemoryRange → ByteArray → Nat → Nat → m Unit)
    (offset : Nat) (chunks : List Nat)
    (hcoverage : offset + chunks.sum * area.elementSize = payload.size) (retries : Nat) :
    m Unit := do
  match hchunks : chunks with
  | [] => pure ()
  | count :: rest =>
      let byteCount := count * area.elementSize
      have htail : offset + byteCount + rest.sum * area.elementSize = payload.size := by
        simpa [hchunks, byteCount, Nat.add_mul, Nat.add_assoc] using hcoverage
      let chunk := Chunking.writeSlice payload offset count area.elementSize (by omega)
      -- `offset` counts payload bytes; `start` counts elements (numbers for counters/timers).
      exchange { area, dbNumber, start := start + offset / area.elementSize, count }
        chunk.val retries offset
      writeAreaLoop area dbNumber start payload exchange (offset + byteCount) rest htail 0

/-- The per-item chunk loop of `Client.readMulti`: read the given chunk requests in
    order, stopping at the first item failure. The client passes
    `MultiValidation.chunkRanges`. -/
def readChunksLoop {m : Type → Type} [Monad m]
    (exchange : S7.MemoryRange → Nat → m S7.ReadItemResult) :
    List S7.MemoryRange → ByteArray → Nat → m S7.ReadItemResult
  | [], payload, _ => return .success payload
  | chunk :: rest, payload, retries => do
      match ← exchange chunk retries with
      | .failure code => return .failure code
      | .success fragment => readChunksLoop exchange rest (payload ++ fragment) 0

/-- The per-item chunk loop of `Client.writeMulti`: write each planned chunk's slice of
    `item.payload`, stopping at the first item failure. The exchange also receives the
    chunk's byte offset within the item. -/
def writeChunksLoop {m : Type → Type} [Monad m]
    (exchange : S7.WriteItem → Nat → Nat → m S7.WriteItemResult) (item : S7.WriteItem) :
    Nat → List Nat → Nat → m S7.WriteItemResult
  | _, [], _ => return .success
  | offset, count :: rest, retries => do
      let byteCount := count * item.range.area.elementSize
      let chunk : S7.WriteItem := {
        range := { item.range with
          start := item.range.start + offset / item.range.area.elementSize, count }
        payload := item.payload.extract offset (offset + byteCount)
      }
      match ← exchange chunk retries offset with
      | .failure code => return .failure code
      | .success => writeChunksLoop exchange item (offset + byteCount) rest 0

/-- The batching loop of `Client.readMulti` and `Client.writeMulti`: at each step read the
negotiated PDU length, plan the longest batch of the pending items that fits it (`plan`, the
client's `planReadBatch` or `planWriteBatch`, which returns the batch and the rest of the list),
and send it with `batch`; when not even the first item fits, send that item alone in chunks
with `single`. Both get the retries for this step and the number of results so far. Each step
consumes at least one item, so the loop ends. -/
def batchLoop {m : Type → Type} [Monad m] {α R : Type} (pduLength : m Nat)
    (plan : Nat → (pending : List α) → { p : List α × List α // p.1 ++ p.2 = pending })
    (single : Nat → α → Nat → Nat → m R) (batch : List α → Nat → Nat → m (Array R)) :
    List α → Array R → Nat → m (Array R)
  | [], results, _ => pure results
  | x :: rest, results, retries => do
    let p ← pduLength
    let planned := plan p (x :: rest)
    match h : planned.val.1 with
    | [] =>
      let r ← single p x retries results.size
      batchLoop pduLength plan single batch rest (results.push r) 0
    | y :: ys =>
      let rs ← batch (y :: ys) retries results.size
      have : planned.val.2.length < (x :: rest).length := by
        have hp := congrArg List.length planned.property
        rw [h] at hp
        simp only [List.length_append, List.length_cons] at hp ⊢
        omega
      batchLoop pduLength plan single batch planned.val.2 (results ++ rs) 0
termination_by pending => pending.length

/-- The retry loop of `Client.exchangeWithRetries`: run `attempt` (the first time without a
reconnect, afterwards with one); on a failure ask `next` for the budget left after it, which is
`none` to give up or a number below `remaining`. The loop returns the first success or the
failure it gave up on. Each retry lowers the budget, so the loop ends. -/
def retryLoop {m : Type → Type} [Monad m] {ε β : Type} (attempt : Bool → m (Except ε β))
    (next : ε → (remaining : Nat) → m (Option (Fin remaining))) :
    Nat → Bool → m (Except ε β)
  | remaining, reconnectFirst => do
    match ← attempt reconnectFirst with
    | .ok b => pure (.ok b)
    | .error e =>
      match ← next e remaining with
      | none => pure (.error e)
      | some n =>
        have : n.val < remaining := n.isLt
        retryLoop attempt next n.val true
termination_by remaining => remaining

end LeanS7.IOPlan
