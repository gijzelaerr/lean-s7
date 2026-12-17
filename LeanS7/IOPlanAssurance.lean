import LeanS7.IOPlan

/-!
Which requests the client's chunk loops issue. `Client.readArea`, `Client.writeArea`,
`Client.readMulti` (for an item read in several requests) and `Client.writeMulti` (for an
item written in several requests) run the generic loops of `IOPlan` in `IO`. Here the same
definitions run in `Trace`, a monad that records every request and models a thrown error
as a missing result, with an arbitrary `respond` function standing for whatever the PLC,
the transport and the local checks inside the client's exchange do. `respond` is an
arbitrary function of the request: the model does not let an answer depend on earlier
exchanges.

The theorems state that the requests issued are exactly the planned requests up to and
including the first one that fails (`throughFirstFailure`), so they are a prefix of the
plan, and the whole plan when every request succeeds. They do not cover the exchange
itself (encoding, retransmission inside `exchangeWithRetries`, sockets).

The batching loop `batchLoop` of `Client.readMultiLoop` and `Client.writeMultiLoop` sends the
items in order, each in exactly one request, each request the client's planned batch of what
is still pending (or the first pending item alone): `batchLoop_log`.

The retry loop `retryLoop` of `Client.exchangeWithRetries` and `Client.exchangeBytesWithRetries`
makes one attempt and at most `remaining` reconnecting retries (`retryLoop_log`), and exactly one
attempt when the retry policy refuses (`retryLoop_no_retry`).
-/

namespace LeanS7.IOPlan

/-- A recording model of a failing computation: the requests issued, in order, and the
    result, or `none` once a request threw. -/
structure Trace (σ α : Type) where
  log : List σ
  result : Option α

namespace Trace

def bind (x : Trace σ α) (f : α → Trace σ β) : Trace σ β :=
  match x.result with
  | none => ⟨x.log, none⟩
  | some a => ⟨x.log ++ (f a).log, (f a).result⟩

instance : Monad (Trace σ) where
  pure a := ⟨[], some a⟩
  bind := Trace.bind

@[simp] theorem log_pure (a : α) : (pure a : Trace σ α).log = [] := rfl

@[simp] theorem bind_eq (x : Trace σ α) (f : α → Trace σ β) : x >>= f = x.bind f := rfl

@[simp] theorem bind_none (log : List σ) (f : α → Trace σ β) :
    (⟨log, none⟩ : Trace σ α).bind f = ⟨log, none⟩ := rfl

@[simp] theorem bind_some (log : List σ) (a : α) (f : α → Trace σ β) :
    (⟨log, some a⟩ : Trace σ α).bind f = ⟨log ++ (f a).log, (f a).result⟩ := rfl

@[simp] theorem pure_bind (a : α) (f : α → Trace σ β) : (pure a : Trace σ α).bind f = f a := by
  show (⟨[], some a⟩ : Trace σ α).bind f = f a
  simp only [bind_some, List.nil_append]

end Trace

/-- The planned requests up to and including the first one that fails. -/
def throughFirstFailure (ok : α → Bool) : List α → List α
  | [] => []
  | a :: rest => if ok a then a :: throughFirstFailure ok rest else [a]

/-- The issued requests are always a prefix of the plan. -/
theorem throughFirstFailure_prefix (ok : α → Bool) (plan : List α) :
    throughFirstFailure ok plan <+: plan := by
  induction plan with
  | nil => exact List.prefix_refl _
  | cons a rest ih =>
    by_cases h : ok a
    · simp only [throughFirstFailure, h, ite_true]
      exact List.prefix_cons_inj a |>.mpr ih
    · simp only [throughFirstFailure, h]
      exact ⟨rest, rfl⟩

/-- When every planned request succeeds, the whole plan is issued. -/
theorem throughFirstFailure_all (ok : α → Bool) (plan : List α)
    (hall : ∀ a ∈ plan, ok a = true) : throughFirstFailure ok plan = plan := by
  induction plan with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hall
    simp [throughFirstFailure, hall.1, ih hall.2]

/-! ### `Client.readArea` -/

/-- The read loop issues exactly the planned ranges `MultiValidation.chunkRanges` up to
    and including the first exchange that fails: the start of each request is the
    logical start plus the elements already read. -/
theorem readAreaLoop_log (area : S7.Area) (dbNumber : UInt16) (start total : Nat)
    (respond : (range : S7.MemoryRange) →
      Option { data : ByteArray // data.size = range.count * range.area.elementSize })
    (consumed : Nat) (chunks : List Nat)
    (result : Chunking.ReadAssembly area.elementSize consumed) (retries : Nat) :
    (readAreaLoop (m := Trace S7.MemoryRange) area dbNumber start
        (fun range _ => ⟨[range], respond range⟩) consumed chunks result retries).log =
      throughFirstFailure (fun range => (respond range).isSome)
        (MultiValidation.chunkRanges { area, dbNumber, start, count := total } chunks consumed) := by
  induction chunks generalizing consumed retries with
  | nil => simp [readAreaLoop, MultiValidation.chunkRanges, throughFirstFailure]
  | cons count rest ih =>
    simp only [readAreaLoop, MultiValidation.chunkRanges, throughFirstFailure,
      Chunking.ReadAssembly.nextStart, Trace.bind_eq]
    cases hrespond : respond { area, dbNumber, start := start + consumed, count } with
    | none => simp
    | some chunk =>
      simp only [Option.isSome_some, ite_true, Trace.bind_some, List.singleton_append]
      congr 1
      have := ih (consumed + count) (result.append chunk) 0
      cases hloop : readAreaLoop (m := Trace S7.MemoryRange) area dbNumber start
          (fun range _ => ⟨[range], respond range⟩) (consumed + count) rest
          (result.append chunk) 0 with
      | mk log res =>
        rw [hloop] at this
        cases res <;> simp_all

/-- When every planned chunk exchange succeeds, `Client.readArea`'s loop requests exactly
    the planned ranges of its logical range, in order. -/
theorem readAreaLoop_complete (area : S7.Area) (dbNumber : UInt16) (start count maximum : Nat)
    (respond : (range : S7.MemoryRange) →
      Option { data : ByteArray // data.size = range.count * range.area.elementSize })
    (retries : Nat)
    (hok : ∀ range ∈ MultiValidation.chunkRanges { area, dbNumber, start, count }
      (Chunking.counts count maximum), (respond range).isSome = true) :
    (readAreaLoop (m := Trace S7.MemoryRange) area dbNumber start
        (fun range _ => ⟨[range], respond range⟩) 0 (Chunking.counts count maximum)
        (Chunking.ReadAssembly.empty area.elementSize) retries).log =
      MultiValidation.chunkRanges { area, dbNumber, start, count }
        (Chunking.counts count maximum) := by
  rw [readAreaLoop_log area dbNumber start count]
  exact throughFirstFailure_all _ _ hok

/-! ### `Client.readMulti`, one item in several requests -/

/-- A singleton multi-read answer that lets the loop continue. -/
def readSucceeded : Option S7.ReadItemResult → Bool
  | some (.success _) => true
  | _ => false

/-- The per-item read loop issues exactly the given chunk requests up to and including the
    first one that throws or returns an item failure. -/
theorem readChunksLoop_log (respond : S7.MemoryRange → Option S7.ReadItemResult)
    (chunks : List S7.MemoryRange) (payload : ByteArray) (retries : Nat) :
    (readChunksLoop (m := Trace S7.MemoryRange) (fun chunk _ => ⟨[chunk], respond chunk⟩)
        chunks payload retries).log =
      throughFirstFailure (fun chunk => readSucceeded (respond chunk)) chunks := by
  induction chunks generalizing payload retries with
  | nil => rfl
  | cons chunk rest ih =>
    simp only [readChunksLoop, Trace.bind_eq, throughFirstFailure, Trace.bind]
    split
    · next hr => simp [hr, readSucceeded]
    · next r hr => cases r <;> simp [hr, readSucceeded, ih]

/-- When every planned chunk succeeds, the per-item read loop that `Client.readMulti` runs
    on `MultiValidation.chunkRanges` requests exactly those ranges, and so (with a positive
    maximum) exactly the elements of the logical range, each once and in order. -/
theorem readChunksLoop_complete (respond : S7.MemoryRange → Option S7.ReadItemResult)
    (range : S7.MemoryRange) (maximum : Nat) (payload : ByteArray) (retries : Nat)
    (hmaximum : maximum ≠ 0)
    (hok : ∀ chunk ∈ MultiValidation.chunkRanges range (Chunking.counts range.count maximum),
      readSucceeded (respond chunk) = true) :
    (readChunksLoop (m := Trace S7.MemoryRange) (fun chunk _ => ⟨[chunk], respond chunk⟩)
        (MultiValidation.chunkRanges range (Chunking.counts range.count maximum))
        payload retries).log =
      MultiValidation.chunkRanges range (Chunking.counts range.count maximum) ∧
    MultiValidation.elementsOf (readChunksLoop (m := Trace S7.MemoryRange)
        (fun chunk _ => ⟨[chunk], respond chunk⟩)
        (MultiValidation.chunkRanges range (Chunking.counts range.count maximum))
        payload retries).log =
      List.range' range.start range.count := by
  have hlog := (readChunksLoop_log respond _ payload retries).trans
    (throughFirstFailure_all _ _ hok)
  refine ⟨hlog, ?_⟩
  rw [hlog, MultiValidation.chunkRanges_elements, Chunking.counts_sum _ _ hmaximum]
  simp

/-! ### Write plans -/

/-- Every memory area has positive element width. -/
theorem elementSize_pos (area : S7.Area) : 0 < area.elementSize := by
  cases area <;> decide

/-- The requests of a chunked write, in order: the range, the payload slice and the byte
    offset of the slice within the payload. -/
def writePlan (base : S7.MemoryRange) (payload : ByteArray) :
    List Nat → Nat → List (S7.MemoryRange × ByteArray × Nat)
  | [], _ => []
  | count :: rest, offset =>
    ({ base with start := base.start + offset / base.area.elementSize, count },
      payload.extract offset (offset + count * base.area.elementSize), offset) ::
      writePlan base payload rest (offset + count * base.area.elementSize)

/-- A write plan addresses the same ranges as the read plan `MultiValidation.chunkRanges`. -/
theorem writePlan_ranges (base : S7.MemoryRange) (payload : ByteArray) (chunks : List Nat)
    (consumed : Nat) :
    (writePlan base payload chunks (consumed * base.area.elementSize)).map (·.1) =
      MultiValidation.chunkRanges base chunks consumed := by
  induction chunks generalizing consumed with
  | nil => rfl
  | cons count rest ih =>
    have hdiv : consumed * base.area.elementSize / base.area.elementSize = consumed :=
      Nat.mul_div_cancel consumed (elementSize_pos base.area)
    have hnext : consumed * base.area.elementSize + count * base.area.elementSize =
        (consumed + count) * base.area.elementSize := (Nat.add_mul _ _ _).symm
    simp only [writePlan, MultiValidation.chunkRanges, List.map_cons, hdiv, hnext, ih]

/-- The payload slices of a write plan, concatenated in request order, are
    `Chunking.writeSlices`. -/
theorem writePlan_bytes (base : S7.MemoryRange) (payload : ByteArray) (chunks : List Nat)
    (offset : Nat) :
    (writePlan base payload chunks offset).foldr (fun request bytes => request.2.1 ++ bytes)
        ByteArray.empty =
      Chunking.writeSlices payload base.area.elementSize offset chunks := by
  induction chunks generalizing offset with
  | nil => rfl
  | cons count rest ih => simp only [writePlan, List.foldr_cons, Chunking.writeSlices, ih]

/-- The byte offsets of a write plan start at the given offset and advance by each chunk's
    bytes, so each recorded offset is the position of its slice in the payload. -/
theorem writePlan_offset_slice (base : S7.MemoryRange) (payload : ByteArray)
    (chunks : List Nat) (offset : Nat) (request : S7.MemoryRange × ByteArray × Nat)
    (hmem : request ∈ writePlan base payload chunks offset) :
    request.2.1 = payload.extract request.2.2
      (request.2.2 + request.1.count * base.area.elementSize) := by
  induction chunks generalizing offset with
  | nil => simp [writePlan] at hmem
  | cons count rest ih =>
    simp only [writePlan, List.mem_cons] at hmem
    rcases hmem with heq | htail
    · subst heq; rfl
    · exact ih _ htail

/-! ### `Client.writeArea` -/

/-- The write loop issues exactly the planned requests (range, slice, byte offset) up to
    and including the first exchange that fails. -/
theorem writeAreaLoop_log (area : S7.Area) (dbNumber : UInt16) (start total : Nat)
    (payload : ByteArray) (respond : S7.MemoryRange × ByteArray × Nat → Option Unit)
    (offset : Nat) (chunks : List Nat)
    (hcoverage : offset + chunks.sum * area.elementSize = payload.size) (retries : Nat) :
    (writeAreaLoop (m := Trace (S7.MemoryRange × ByteArray × Nat)) area dbNumber start payload
        (fun range bytes _ chunkOffset =>
          ⟨[(range, bytes, chunkOffset)], respond (range, bytes, chunkOffset)⟩)
        offset chunks hcoverage retries).log =
      throughFirstFailure (fun request => (respond request).isSome)
        (writePlan { area, dbNumber, start, count := total } payload chunks offset) := by
  induction chunks generalizing offset retries with
  | nil => rfl
  | cons count rest ih =>
    simp only [writeAreaLoop, writePlan, throughFirstFailure, Trace.bind_eq,
      Chunking.writeSlice]
    cases hr : respond ({ area, dbNumber, start := start + offset / area.elementSize, count },
        payload.extract offset (offset + count * area.elementSize), offset) with
    | none => simp
    | some u => simp [ih]

/-- When every planned chunk write succeeds, `Client.writeArea`'s loop sends exactly the
    planned requests: the ranges of `MultiValidation.chunkRanges` and slices that
    concatenate to the whole payload. -/
theorem writeAreaLoop_complete (area : S7.Area) (dbNumber : UInt16) (start : Nat)
    (payload : ByteArray) (respond : S7.MemoryRange × ByteArray × Nat → Option Unit)
    (maximum : Nat) (hmaximum : maximum ≠ 0)
    (haligned : payload.size % area.elementSize = 0)
    (hcoverage : 0 + (Chunking.counts (payload.size / area.elementSize) maximum).sum *
      area.elementSize = payload.size) (retries : Nat)
    (hok : ∀ request ∈ writePlan { area, dbNumber, start, count := payload.size / area.elementSize }
      payload (Chunking.counts (payload.size / area.elementSize) maximum) 0,
      (respond request).isSome = true) :
    let log := (writeAreaLoop (m := Trace (S7.MemoryRange × ByteArray × Nat)) area dbNumber
        start payload
        (fun range bytes _ chunkOffset =>
          ⟨[(range, bytes, chunkOffset)], respond (range, bytes, chunkOffset)⟩)
        0 (Chunking.counts (payload.size / area.elementSize) maximum) hcoverage retries).log
    log = writePlan { area, dbNumber, start, count := payload.size / area.elementSize }
        payload (Chunking.counts (payload.size / area.elementSize) maximum) 0 ∧
    log.map (·.1) = MultiValidation.chunkRanges
        { area, dbNumber, start, count := payload.size / area.elementSize }
        (Chunking.counts (payload.size / area.elementSize) maximum) ∧
    log.foldr (fun request bytes => request.2.1 ++ bytes) ByteArray.empty = payload := by
  intro log
  have hlog : log = _ := (writeAreaLoop_log area dbNumber start _ payload respond 0 _
    hcoverage retries).trans (throughFirstFailure_all _ _ hok)
  refine ⟨hlog, ?_, ?_⟩
  · rw [hlog]
    simpa using writePlan_ranges { area, dbNumber, start, count := payload.size / area.elementSize }
      payload (Chunking.counts (payload.size / area.elementSize) maximum) 0
  · rw [hlog, writePlan_bytes]
    exact Chunking.writeSlices_complete payload area.elementSize maximum haligned hmaximum

/-! ### `Client.writeMulti`, one item in several requests -/

/-- A singleton multi-write answer that lets the loop continue. -/
def writeSucceeded : Option S7.WriteItemResult → Bool
  | some .success => true
  | _ => false

/-- The per-item write loop issues exactly the planned requests (range, slice, byte offset)
    up to and including the first one that throws or returns an item failure. -/
theorem writeChunksLoop_log (respond : S7.MemoryRange × ByteArray × Nat → Option S7.WriteItemResult)
    (item : S7.WriteItem) (offset : Nat) (chunks : List Nat) (retries : Nat) :
    (writeChunksLoop (m := Trace (S7.MemoryRange × ByteArray × Nat))
        (fun chunk _ chunkOffset =>
          ⟨[(chunk.range, chunk.payload, chunkOffset)],
            respond (chunk.range, chunk.payload, chunkOffset)⟩)
        item offset chunks retries).log =
      throughFirstFailure (fun request => writeSucceeded (respond request))
        (writePlan item.range item.payload chunks offset) := by
  induction chunks generalizing offset retries with
  | nil => rfl
  | cons count rest ih =>
    simp only [writeChunksLoop, writePlan, throughFirstFailure, Trace.bind_eq]
    cases hr : respond ({ item.range with
        start := item.range.start + offset / item.range.area.elementSize, count },
        item.payload.extract offset (offset + count * item.range.area.elementSize), offset) with
    | none => simp [writeSucceeded]
    | some r =>
      cases r with
      | failure code => simp [writeSucceeded]
      | success => simp [writeSucceeded, ih]

/-- When every planned chunk write succeeds, the per-item write loop that
    `Client.writeMulti` runs sends exactly the planned requests: the ranges of
    `MultiValidation.chunkRanges` and slices that concatenate to the item's payload. -/
theorem writeChunksLoop_complete
    (respond : S7.MemoryRange × ByteArray × Nat → Option S7.WriteItemResult)
    (item : S7.WriteItem) (maximum : Nat) (retries : Nat) (hmaximum : maximum ≠ 0)
    (hsize : item.payload.size = item.range.count * item.range.area.elementSize)
    (hok : ∀ request ∈ writePlan item.range item.payload
      (Chunking.counts item.range.count maximum) 0, writeSucceeded (respond request) = true) :
    let log := (writeChunksLoop (m := Trace (S7.MemoryRange × ByteArray × Nat))
        (fun chunk _ chunkOffset =>
          ⟨[(chunk.range, chunk.payload, chunkOffset)],
            respond (chunk.range, chunk.payload, chunkOffset)⟩)
        item 0 (Chunking.counts item.range.count maximum) retries).log
    log = writePlan item.range item.payload (Chunking.counts item.range.count maximum) 0 ∧
    log.map (·.1) = MultiValidation.chunkRanges item.range
        (Chunking.counts item.range.count maximum) ∧
    log.foldr (fun request bytes => request.2.1 ++ bytes) ByteArray.empty = item.payload := by
  intro log
  have hlog : log = _ := (writeChunksLoop_log respond item 0 _ retries).trans
    (throughFirstFailure_all _ _ hok)
  refine ⟨hlog, ?_, ?_⟩
  · rw [hlog]
    simpa using writePlan_ranges item.range item.payload
      (Chunking.counts item.range.count maximum) 0
  · rw [hlog, writePlan_bytes, Chunking.writeSlices_eq_extract,
      Chunking.counts_sum _ _ hmaximum, ← hsize]
    simp

/-! ### `Client.readMulti` and `Client.writeMulti`: batching -/

/-- The batching loop's requests, each recorded as the items it carries: they cover the items
    in order (their concatenation is a prefix of the pending list, and the whole list when no
    request fails), and each is the plan's batch for the items still pending, or the first
    pending item alone when the plan's batch is empty. -/
theorem batchLoop_log {α R : Type} (p : Nat)
    (plan : Nat → (pending : List α) → { q : List α × List α // q.1 ++ q.2 = pending })
    (single : α → Option R) (batch : List α → Option (Array R))
    (pending : List α) (results : Array R) (retries : Nat) :
    let loop := batchLoop (m := Trace (List α)) (pure p) plan (fun _ x _ _ => ⟨[[x]], single x⟩)
      (fun b _ _ => ⟨[b], batch b⟩) pending results retries
    loop.log.flatten <+: pending ∧ (loop.result.isSome → loop.log.flatten = pending) ∧
      ∀ b ∈ loop.log, ∃ s, s <:+ pending ∧
        ((plan p s).val.1 = b ∨ ((plan p s).val.1 = [] ∧ s.take 1 = b)) := by
  induction hn : pending.length using Nat.strongRecOn generalizing pending results retries with
  | _ n ih =>
  match pending with
  | [] =>
    simp only [batchLoop]
    refine ⟨List.prefix_refl _, fun _ => rfl, ?_⟩
    simp [pure]
  | x :: rest =>
    rw [batchLoop]
    simp only [Trace.bind_eq, Trace.pure_bind]
    split
    · rename_i hplan
      cases hs : single x with
      | none =>
        simp only [Trace.bind_none]
        refine ⟨by simp, by simp, ?_⟩
        intro b hb
        simp only [List.mem_singleton] at hb
        exact ⟨x :: rest, List.suffix_refl _, .inr ⟨hplan, by simp [hb]⟩⟩
      | some r =>
        simp only [Trace.bind_some]
        obtain ⟨h1, h2, h3⟩ := ih rest.length (by simp at hn; omega) rest (results.push r) 0 rfl
        refine ⟨?_, ?_, ?_⟩
        · simpa using (List.prefix_cons_inj x).mpr h1
        · intro hsome; simp [h2 hsome]
        · intro b hb
          simp only [List.singleton_append, List.mem_cons] at hb
          rcases hb with rfl | hb
          · exact ⟨x :: rest, List.suffix_refl _, .inr ⟨hplan, by simp⟩⟩
          · obtain ⟨s, hs', hp⟩ := h3 b hb
            exact ⟨s, hs'.trans (List.suffix_cons _ _), hp⟩
    · rename_i y ys hplan
      have hpart := (plan p (x :: rest)).property
      rw [hplan] at hpart
      cases hb : batch (y :: ys) with
      | none =>
        simp only [Trace.bind_none]
        refine ⟨by simp only [List.flatten_cons, List.flatten_nil, List.append_nil]; exact ⟨_, hpart⟩, by simp, ?_⟩
        intro b hb'
        simp only [List.mem_singleton] at hb'
        exact ⟨x :: rest, List.suffix_refl _, .inl (hplan.trans hb'.symm)⟩
      | some rs =>
        simp only [Trace.bind_some]
        have hlen : (plan p (x :: rest)).val.2.length < n := by
          have := congrArg List.length hpart
          simp only [List.length_append, List.length_cons] at this hn
          omega
        obtain ⟨h1, h2, h3⟩ := ih _ hlen (plan p (x :: rest)).val.2 (results ++ rs) 0 rfl
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.singleton_append, List.flatten_cons]
          have := (List.prefix_append_right_inj (y :: ys)).mpr h1
          rw [hpart] at this
          exact this
        · intro hsome
          simp only [List.singleton_append, List.flatten_cons]
          rw [h2 hsome]; exact hpart
        · intro b hb'
          simp only [List.singleton_append, List.mem_cons] at hb'
          rcases hb' with rfl | hb'
          · exact ⟨x :: rest, List.suffix_refl _, .inl hplan⟩
          · obtain ⟨s, hs', hp⟩ := h3 b hb'
            refine ⟨s, hs'.trans ?_, hp⟩
            have := List.suffix_append (y :: ys) (plan p (x :: rest)).val.2
            rw [hpart] at this
            exact this

/-- `Client.exchangeWithRetries` makes one attempt, without a reconnect when it starts without
    one, and then at most `remaining` more, each after a reconnect: whatever each attempt and
    the retry decision return, as long as an attempt records itself and the decision records
    nothing. -/
theorem retryLoop_log {ε β : Type} (attempt : Bool → Trace Bool (Except ε β))
    (next : ε → (remaining : Nat) → Trace Bool (Option (Fin remaining)))
    (hattempt : ∀ r, (attempt r).log = [r]) (hnext : ∀ e k, (next e k).log = [])
    (remaining : Nat) (reconnectFirst : Bool) :
    ∃ k ≤ remaining, (retryLoop attempt next remaining reconnectFirst).log =
      reconnectFirst :: List.replicate k true := by
  induction remaining using Nat.strongRecOn generalizing reconnectFirst with
  | _ remaining ih =>
  rw [retryLoop]
  simp only [Trace.bind_eq]
  cases ha : attempt reconnectFirst with
  | mk log result =>
  have hl : log = [reconnectFirst] := by have := hattempt reconnectFirst; rw [ha] at this; exact this
  subst hl
  cases result with
  | none => exact ⟨0, Nat.zero_le _, rfl⟩
  | some r =>
    cases r with
    | ok b => exact ⟨0, Nat.zero_le _, by simp [Trace.bind_some, pure]⟩
    | error e =>
      simp only [Trace.bind_some]
      cases hn : next e remaining with
      | mk nlog nresult =>
      have hnl : nlog = [] := by have := hnext e remaining; rw [hn] at this; exact this
      subst hnl
      cases nresult with
      | none => exact ⟨0, Nat.zero_le _, by simp [Trace.bind]⟩
      | some o =>
        cases o with
        | none => exact ⟨0, Nat.zero_le _, by simp [Trace.bind, pure]⟩
        | some n =>
          obtain ⟨k, hk, hlog⟩ := ih n.val n.isLt true
          refine ⟨k + 1, by have := n.isLt; omega, ?_⟩
          simp [Trace.bind, hlog, List.replicate_succ]

/-- When the retry decision never grants a retry (a non-retryable failure, a closed session,
    a mutating request without the opt-in, or no budget), the loop makes exactly one attempt. -/
theorem retryLoop_no_retry {ε β : Type} (attempt : Bool → Trace Bool (Except ε β))
    (next : ε → (remaining : Nat) → Trace Bool (Option (Fin remaining)))
    (hattempt : ∀ r, (attempt r).log = [r]) (hnext : ∀ e k, next e k = ⟨[], some none⟩)
    (remaining : Nat) (reconnectFirst : Bool) :
    (retryLoop attempt next remaining reconnectFirst).log = [reconnectFirst] := by
  rw [retryLoop]
  simp only [Trace.bind_eq]
  cases ha : attempt reconnectFirst with
  | mk log result =>
  have hl : log = [reconnectFirst] := by have := hattempt reconnectFirst; rw [ha] at this; exact this
  subst hl
  cases result with
  | none => rfl
  | some r =>
    cases r with
    | ok b => simp [Trace.bind_some, pure]
    | error e => simp [hnext, Trace.bind, pure]


end LeanS7.IOPlan
