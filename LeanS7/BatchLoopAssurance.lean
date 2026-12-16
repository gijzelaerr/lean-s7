import LeanS7.Client
import LeanS7.IOPlanAssurance

/-!
The batching loops of `Client.readMulti` and `Client.writeMulti` are `IOPlan.batchLoop` with the
client's planners `planReadBatch` and `planWriteBatch`. Run in `IOPlan.Trace`, with a fixed
negotiated PDU length and arbitrary answers, they send the items in order, each in exactly one
request, and every request with more than one item fits the negotiated PDU both ways.
-/

namespace LeanS7


/-- Every request `Client.readMulti`'s batching loop sends carries either one item (one too
    large for a batch, which is then read in chunks) or a batch that fits the negotiated PDU,
    request and response; and the requests carry the items in order, all of them when none
    fails. -/
theorem readMultiLoop_batches (p : Nat) (hp : 14 ≤ p)
    (single : S7.MemoryRange → Option S7.ReadItemResult)
    (batch : List S7.MemoryRange → Option (Array S7.ReadItemResult))
    (pending : List S7.MemoryRange) :
    let loop := IOPlan.batchLoop (m := IOPlan.Trace (List S7.MemoryRange)) (pure p)
      (fun pduLength pending =>
        let plan := planReadBatch pduLength pending
        ⟨(plan.selected, plan.remaining), plan.partition⟩)
      (fun _ x _ _ => ⟨[[x]], single x⟩) (fun b _ _ => ⟨[b], batch b⟩) pending #[] 0
    loop.log.flatten <+: pending ∧ (loop.result.isSome → loop.log.flatten = pending) ∧
      ∀ b ∈ loop.log, b.length ≤ 1 ∨
        (12 + 12 * b.length ≤ p ∧ 14 + readResponseContributions b ≤ p) := by
  intro loop
  obtain ⟨h1, h2, h3⟩ := IOPlan.batchLoop_log p _ single batch pending #[] 0
  refine ⟨h1, h2, fun b hb => ?_⟩
  obtain ⟨s, _, hplan | ⟨_, htake⟩⟩ := h3 b hb
  · right; rw [← hplan]; exact (planReadBatch p s).budgets hp
  · left; rw [← htake]; simp only [List.length_take]; omega

/-- Every request `Client.writeMulti`'s batching loop sends carries either one item (one too
    large for a batch, which is then written in chunks) or a batch that fits the negotiated
    PDU, request and response; and the requests carry the items in order, all of them when
    none fails. -/
theorem writeMultiLoop_batches (p : Nat) (hp : 14 ≤ p)
    (single : S7.WriteItem → Option S7.WriteItemResult)
    (batch : List S7.WriteItem → Option (Array S7.WriteItemResult))
    (pending : List S7.WriteItem) :
    let loop := IOPlan.batchLoop (m := IOPlan.Trace (List S7.WriteItem)) (pure p)
      (fun pduLength pending =>
        let plan := planWriteBatch pduLength pending
        ⟨(plan.selected, plan.remaining), plan.partition⟩)
      (fun _ x _ _ => ⟨[[x]], single x⟩) (fun b _ _ => ⟨[b], batch b⟩) pending #[] 0
    loop.log.flatten <+: pending ∧ (loop.result.isSome → loop.log.flatten = pending) ∧
      ∀ b ∈ loop.log, b.length ≤ 1 ∨
        (12 + writeRequestContributions b ≤ p ∧ 14 + b.length ≤ p) := by
  intro loop
  obtain ⟨h1, h2, h3⟩ := IOPlan.batchLoop_log p _ single batch pending #[] 0
  refine ⟨h1, h2, fun b hb => ?_⟩
  obtain ⟨s, _, hplan | ⟨_, htake⟩⟩ := h3 b hb
  · right; rw [← hplan]; exact (planWriteBatch p s).budgets hp
  · left; rw [← htake]; simp only [List.length_take]; omega


end LeanS7
