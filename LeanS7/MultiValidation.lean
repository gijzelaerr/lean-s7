import LeanS7.S7
import LeanS7.Chunking

namespace LeanS7.MultiValidation

/-- Validate a logical range without imposing the per-packet count limit.
    Chunking may split the count, but cannot repair an invalid final address. -/
def range (value : S7.MemoryRange) : Except S7.EncodeError Unit := do
  S7.validateMemoryRange { value with count := 1 }
  if value.count = 0 then
    throw (.invalidSize value.count)
  if value.lastWireAddress > 0xffffff then
    throw (.addressTooLarge value.start)

def readMaximum (pduLength : Nat) (area : S7.Area) : Nat :=
  let lengthLimit := if area.dataTransportSize == S7.octetTransportSize then
    S7.maxSectionSize else S7.maxSectionSize / 8
  if pduLength < 24 then 0 else
    min S7.maxSectionSize (min (pduLength - 18) lengthLimit / area.elementSize)

/-- Successful read payloads use a UInt16 length, measured in bits for byte
    transport and in bytes for octet transport. PDU space alone is insufficient. -/
def readLengthRepresentable (range : S7.MemoryRange) : Bool :=
  let limit := if range.area.dataTransportSize == S7.octetTransportSize then
    S7.maxSectionSize else S7.maxSectionSize / 8
  range.count * range.area.elementSize ≤ limit

/-- Counter and timer writes must fit one request. Reads may span several requests: a CPU
    315-2 DP (FW V2.0.8) answered three requests of 111, 111 and 34 counters at addresses 0,
    111 and 222 with exactly counters 0 to 255, so the next request starts at the previous
    number plus the elements transferred (`chunkRanges`), not plus the bytes
    (`reports/real-s7-300-counters-timers-2026-12-01.md`). No controller has been written to
    yet, so a write that needs more than one request is still rejected before any IO. -/
def singleRequestOnly (area : S7.Area) : Bool :=
  area == .counters || area == .timers

def writeMaximum (pduLength : Nat) (area : S7.Area) : Nat :=
  let lengthLimit := if area.dataTransportSize == S7.octetTransportSize then
    S7.maxSectionSize else S7.maxSectionSize / 8
  min S7.maxSectionSize (min (pduLength - 28) lengthLimit / area.elementSize)

/-- A counter or timer write must fit the negotiated PDU in one request. -/
def writeFits (pduLength : Nat) (range : S7.MemoryRange) : Except S7.EncodeError Unit :=
  if singleRequestOnly range.area && writeMaximum pduLength range.area < range.count then
    throw (.counterTimerSpansRequests range.count (writeMaximum pduLength range.area))
  else
    pure ()

/-- Validate every logical write before any packet is sent. This avoids local
    validation failures after earlier writes; remote writes are not atomic. -/
def writes (pduLength : Nat) (items : Array S7.WriteItem) : Except S7.EncodeError Unit := do
  for item in items do
    range item.range
    writeFits pduLength item.range
    let expected := item.range.count * item.range.area.elementSize
    if item.payload.size != expected then
      throw (.invalidSize item.payload.size)
    if writeMaximum pduLength item.range.area = 0 then
      throw (.invalidSize pduLength)

/-- An accepted counter or timer write is planned as exactly one request. -/
theorem writeFits_single_request (pduLength : Nat) (range : S7.MemoryRange)
    (hfits : writeFits pduLength range = .ok ()) (harea : singleRequestOnly range.area = true)
    (hpositive : 0 < range.count) :
    Chunking.counts range.count (writeMaximum pduLength range.area) = [range.count] := by
  apply Chunking.counts_single _ _ hpositive
  by_cases hbig : writeMaximum pduLength range.area < range.count
  · simp [writeFits, harea, hbig] at hfits
  · omega

/-- The requests of a chunked read, in order: chunk `count` starts `consumed` elements after
    the first. `Client.readMulti` sends these ranges; `Client.readArea` computes the same
    starts through `Chunking.ReadAssembly.nextStart` (`nextStart_eq`). -/
def chunkRanges (range : S7.MemoryRange) : List Nat → (consumed : Nat := 0) → List S7.MemoryRange
  | [], _ => []
  | count :: rest, consumed =>
    { range with start := range.start + consumed, count } :: chunkRanges range rest (consumed + count)

/-- The element numbers a list of ranges asks for, in request order. -/
def elementsOf (ranges : List S7.MemoryRange) : List Nat :=
  ranges.flatMap fun chunk => List.range' chunk.start chunk.count

/-- Chunk requests are contiguous and non-overlapping: in order, they ask for exactly the
    elements `start + consumed` to `start + consumed + chunks.sum - 1`. -/
theorem chunkRanges_elements (range : S7.MemoryRange) (chunks : List Nat) (consumed : Nat) :
    elementsOf (chunkRanges range chunks consumed) =
      List.range' (range.start + consumed) chunks.sum := by
  induction chunks generalizing consumed with
  | nil => simp [chunkRanges, elementsOf]
  | cons count rest ih =>
    have htail := ih (consumed + count)
    simp only [elementsOf] at htail
    simp only [chunkRanges, elementsOf, List.flatMap_cons, List.sum_cons, htail]
    rw [← Nat.add_assoc, List.range'_append_1]

/-- Every chunk keeps the area and DB number of the logical range. -/
theorem chunkRanges_area (range : S7.MemoryRange) (chunks : List Nat) (consumed : Nat)
    (chunk : S7.MemoryRange) (hmem : chunk ∈ chunkRanges range chunks consumed) :
    chunk.area = range.area ∧ chunk.dbNumber = range.dbNumber := by
  induction chunks generalizing consumed with
  | nil => simp [chunkRanges] at hmem
  | cons count rest ih =>
    simp only [chunkRanges, List.mem_cons] at hmem
    rcases hmem with heq | htail
    · subst heq; exact ⟨rfl, rfl⟩
    · exact ih (consumed + count) htail

/-- The planned counter or timer reads ask for exactly the numbers of the logical range,
    each once and in order: their S7 address fields and counts cover `range.wireAddress`
    to `range.lastWireAddress` with neither gaps nor overlap. Previously the plan advanced
    by the bytes transferred and skipped half of the numbers. -/
theorem counterTimer_chunk_addresses (range : S7.MemoryRange) (maximum : Nat)
    (harea : range.area.usesElementAddress = true) (hmaximum : maximum ≠ 0) :
    ((chunkRanges range (Chunking.counts range.count maximum)).flatMap fun chunk =>
        List.range' chunk.wireAddress chunk.count) =
      List.range' range.wireAddress range.count := by
  have hwire : ∀ (chunks : List Nat) (consumed : Nat),
      ((chunkRanges range chunks consumed).flatMap fun chunk =>
          List.range' chunk.wireAddress chunk.count) =
        elementsOf (chunkRanges range chunks consumed) := by
    intro chunks
    induction chunks with
    | nil => intro _; simp [chunkRanges, elementsOf]
    | cons count rest ih =>
      intro consumed
      have htail := ih (consumed + count)
      simp only [elementsOf] at htail ⊢
      simp only [chunkRanges, List.flatMap_cons, htail]
      simp [S7.MemoryRange.wireAddress, harea]
  rw [hwire, chunkRanges_elements, Chunking.counts_sum _ _ hmaximum]
  simp [S7.MemoryRange.wireAddress, harea]

/-- Each planned chunk is a nonempty request within the per-request maximum. -/
theorem chunkRanges_bounds (range : S7.MemoryRange) (maximum : Nat) (hmaximum : maximum ≠ 0)
    (chunk : S7.MemoryRange) (hmem : chunk ∈ chunkRanges range (Chunking.counts range.count maximum)) :
    0 < chunk.count ∧ chunk.count ≤ maximum := by
  have hcounts : ∀ (chunks : List Nat) (consumed : Nat), chunk ∈ chunkRanges range chunks consumed →
      chunk.count ∈ chunks := by
    intro chunks
    induction chunks with
    | nil => intro _ h; simp [chunkRanges] at h
    | cons count rest ih =>
      intro consumed h
      simp only [chunkRanges, List.mem_cons] at h
      rcases h with heq | htail
      · subst heq; simp
      · exact List.mem_cons_of_mem _ (ih _ htail)
  exact Chunking.counts_bounds _ _ _ hmaximum (hcounts _ 0 hmem)

end LeanS7.MultiValidation
