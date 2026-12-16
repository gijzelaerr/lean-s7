/-!
# python-snap7's multi-variable read optimizer

A model of `snap7/optimizer.py` (python-snap7 3.8 and master as of 2026-12-16), which
`Client.read_multi_vars` and `read_tags` use to read scattered items in few requests,
and which ha-s7 relies on: items are sorted, merged into contiguous blocks when they share
a byte-addressed area and lie close together, oversized blocks are split at item
boundaries, and blocks are packed greedily into packets that fit the negotiated PDU.
Each item's bytes are then cut out of its block's reply. Not used by the client.
-/

namespace LeanS7.Optimizer

/-- One read item, as python-snap7's `ReadItem`. -/
structure ReadItem where
  area : Nat
  db : Nat
  offset : Nat
  bit : Nat
  length : Nat
  index : Nat
  deriving DecidableEq, Repr

def ReadItem.endOffset (i : ReadItem) : Nat := i.offset + i.length

/-- A contiguous block read with one address specification. -/
structure ReadBlock where
  area : Nat
  db : Nat
  start : Nat
  length : Nat
  items : List ReadItem
  deriving DecidableEq, Repr

def ReadBlock.endOffset (b : ReadBlock) : Nat := b.start + b.length

def ReadBlock.ofItem (i : ReadItem) : ReadBlock :=
  { area := i.area, db := i.db, start := i.offset, length := i.length, items := [i] }

/-- The areas python-snap7 merges: process inputs, outputs, markers and data blocks.
    Counters and timers are addressed by element and never merged. -/
def mergeable (area : Nat) : Bool := area == 0x81 || area == 0x82 || area == 0x83 || area == 0x84

/-- `sort_items`' key order: area, DB, offset, bit, then longer first. -/
def before (a b : ReadItem) : Bool :=
  if a.area != b.area then a.area < b.area
  else if a.db != b.db then a.db < b.db
  else if a.offset != b.offset then a.offset < b.offset
  else if a.bit != b.bit then a.bit < b.bit
  else b.length ≤ a.length

/-- `sort_items`: a stable sort by `before`, like Python's `sorted`. -/
def sortItems (items : List ReadItem) : List ReadItem := items.mergeSort before

/-- Whether `merge_items` extends `b` by `i`. -/
def joins (maxGap maxBlock : Nat) (b : ReadBlock) (i : ReadItem) : Bool :=
  i.area == b.area && i.db == b.db && mergeable b.area &&
    -- `gap <= max_gap` with `gap = item.byte_offset - block_end`, which may be negative
    decide (i.offset ≤ b.endOffset + maxGap) &&
    decide (max b.endOffset i.endOffset - b.start ≤ maxBlock)

def extend (b : ReadBlock) (i : ReadItem) : ReadBlock :=
  { b with length := max b.endOffset i.endOffset - b.start, items := b.items ++ [i] }

def mergeFrom (maxGap maxBlock : Nat) (b : ReadBlock) : List ReadItem → List ReadBlock
  | [] => [b]
  | i :: rest =>
    if joins maxGap maxBlock b i then mergeFrom maxGap maxBlock (extend b i) rest
    else b :: mergeFrom maxGap maxBlock (ReadBlock.ofItem i) rest

/-- `merge_items` on already sorted items. -/
def mergeItems (maxGap maxBlock : Nat) : List ReadItem → List ReadBlock
  | [] => []
  | i :: rest => mergeFrom maxGap maxBlock (ReadBlock.ofItem i) rest

/-- `_split_block`'s loop: `start`/`stop` delimit the open sub-block holding `current`
    (in reverse order). -/
def splitFrom (b : ReadBlock) (maxBlock : Nat) (start stop : Nat) (current : List ReadItem) :
    List ReadItem → List ReadBlock
  | [] =>
    if current.isEmpty then []
    else [{ b with start, length := stop - start, items := current.reverse }]
  | i :: rest =>
    let newStop := max stop i.endOffset
    if !current.isEmpty && newStop - start > maxBlock then
      { b with start, length := stop - start, items := current.reverse } ::
        splitFrom b maxBlock i.offset i.endOffset [i] rest
    else splitFrom b maxBlock start newStop (i :: current) rest

/-- `_split_block`: split a block longer than `maxBlock` at item boundaries. -/
def splitBlock (maxBlock : Nat) (b : ReadBlock) : List ReadBlock :=
  if b.length ≤ maxBlock then [b]
  else match b.items with
    | [] => []
    | first :: _ => splitFrom b maxBlock first.offset first.offset [] b.items

def ceilEven (n : Nat) : Nat := n + n % 2

/-- A packet's request and reply sizes as `packetize` counts them. -/
def requestCost (blocks : List ReadBlock) : Nat := 14 + 12 * blocks.length
def replyCost (blocks : List ReadBlock) : Nat := 14 + (blocks.map fun b => 4 + ceilEven b.length).sum

/-- `packetize`'s greedy loop; `current` is the open packet in order. -/
def packFrom (pdu maxItems : Nat) (current : List ReadBlock) : List ReadBlock → List (List ReadBlock)
  | [] => if current.isEmpty then [] else [current]
  | b :: rest =>
    let fits := requestCost (current ++ [b]) ≤ pdu && replyCost (current ++ [b]) ≤ pdu &&
      current.length < maxItems
    if !current.isEmpty && !fits then current :: packFrom pdu maxItems [b] rest
    else packFrom pdu maxItems (current ++ [b]) rest

/-- `packetize`: split oversized blocks, then pack them greedily. -/
def packetize (pdu maxItems : Nat) (blocks : List ReadBlock) : List (List ReadBlock) :=
  packFrom pdu maxItems [] (blocks.flatMap (splitBlock (pdu - 18)))

/-- `extract_results` for one item of a block whose reply is `buffer`. -/
def extract (b : ReadBlock) (buffer : List UInt8) (i : ReadItem) : List UInt8 :=
  (buffer.drop (i.offset - b.start)).take i.length

/-- The whole plan for a list of items, as `_read_multi_vars_optimized` builds it. -/
def plan (maxGap maxBlock pdu maxItems : Nat) (items : List ReadItem) : List (List ReadBlock) :=
  packetize pdu maxItems (mergeItems maxGap maxBlock (sortItems items))

/-! ## Properties -/

theorem mergeFrom_items (g m : Nat) (b : ReadBlock) (rest : List ReadItem) :
    (mergeFrom g m b rest).flatMap (·.items) = b.items ++ rest := by
  induction rest generalizing b with
  | nil => simp [mergeFrom]
  | cons i rest ih =>
    simp only [mergeFrom]
    split
    · rw [ih]; simp [extend]
    · simp [ih, ReadBlock.ofItem]

/-- Merging keeps every item exactly once, in order. -/
theorem mergeItems_items (g m : Nat) (items : List ReadItem) :
    (mergeItems g m items).flatMap (·.items) = items := by
  cases items with
  | nil => rfl
  | cons i rest => simp [mergeItems, mergeFrom_items, ReadBlock.ofItem]

theorem packFrom_flatten (pdu k : Nat) (current : List ReadBlock) (blocks : List ReadBlock) :
    (packFrom pdu k current blocks).flatten = current ++ blocks := by
  induction blocks generalizing current with
  | nil => cases current <;> simp [packFrom]
  | cons b rest ih =>
    simp only [packFrom]
    split
    · simp [ih]
    · rw [ih]; simp

theorem packFrom_nonempty (pdu k : Nat) (current : List ReadBlock) (blocks : List ReadBlock) :
    ∀ p ∈ packFrom pdu k current blocks, p ≠ [] := by
  induction blocks generalizing current with
  | nil => intro p hp; cases current <;> simp_all [packFrom]
  | cons b rest ih =>
    intro p hp
    simp only [packFrom] at hp
    split at hp
    · rename_i h
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · intro hp0; subst hp0; simp at h
      · exact ih _ p hp
    · exact ih _ p hp

/-- Every packet of two or more blocks fits the PDU in both directions and holds at most
    `k` blocks; a packet of one block is sent alone whatever its size. -/
theorem packFrom_fits (pdu k : Nat) (hk : 1 ≤ k) (current : List ReadBlock) (blocks : List ReadBlock)
    (hcur : current.length ≤ k ∧ (2 ≤ current.length →
      requestCost current ≤ pdu ∧ replyCost current ≤ pdu)) :
    ∀ p ∈ packFrom pdu k current blocks, p.length ≤ k ∧
      (2 ≤ p.length → requestCost p ≤ pdu ∧ replyCost p ≤ pdu) := by
  induction blocks generalizing current with
  | nil => intro p hp; cases current <;> simp_all [packFrom]
  | cons b rest ih =>
    intro p hp
    simp only [packFrom] at hp
    split at hp
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hcur
      · exact ih [b] ⟨by simpa using hk, by simp⟩ p hp
    · rename_i h
      apply ih (current ++ [b]) _ p hp
      by_cases hc : current = []
      · subst hc; simp; omega
      · have h' : requestCost (current ++ [b]) ≤ pdu ∧ replyCost (current ++ [b]) ≤ pdu ∧
            current.length < k := by
          simp [hc] at h; omega
        refine ⟨?_, fun _ => ⟨h'.1, h'.2.1⟩⟩
        simp; omega

theorem extract_length (b : ReadBlock) (buffer : List UInt8) (i : ReadItem)
    (hbuf : buffer.length = b.length) (hstart : b.start ≤ i.offset)
    (hend : i.endOffset ≤ b.endOffset) :
    (extract b buffer i).length = i.length := by
  simp only [extract, List.length_take, List.length_drop, hbuf]
  simp only [ReadItem.endOffset, ReadBlock.endOffset] at hend
  omega


theorem splitFrom_items (b : ReadBlock) (m start stop : Nat) (current rest : List ReadItem) :
    (splitFrom b m start stop current rest).flatMap (·.items) = current.reverse ++ rest := by
  induction rest generalizing start stop current with
  | nil => cases current <;> simp [splitFrom]
  | cons i rest ih =>
    simp only [splitFrom]
    split
    · simp [ih]
    · simp [ih]

theorem splitBlock_items (m : Nat) (b : ReadBlock) (h : b.items ≠ []) :
    (splitBlock m b).flatMap (·.items) = b.items := by
  unfold splitBlock
  split
  · simp
  · cases hb : b.items with
    | nil => exact absurd hb h
    | cons f r => simp only; rw [splitFrom_items, ← hb]; simp

theorem mergeFrom_nonempty (g m : Nat) (b : ReadBlock) (rest : List ReadItem) (hb : b.items ≠ []) :
    ∀ c ∈ mergeFrom g m b rest, c.items ≠ [] := by
  induction rest generalizing b with
  | nil => simpa [mergeFrom] using hb
  | cons i rest ih =>
    simp only [mergeFrom]
    split
    · exact ih _ (by simp [extend])
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact hb
      · exact ih _ (by simp [ReadBlock.ofItem]) c hc

theorem mergeItems_nonempty (g m : Nat) (items : List ReadItem) :
    ∀ c ∈ mergeItems g m items, c.items ≠ [] := by
  cases items with
  | nil => simp [mergeItems]
  | cons i rest => exact mergeFrom_nonempty g m _ rest (by simp [ReadBlock.ofItem])

theorem flatMap_splitBlock (m : Nat) (blocks : List ReadBlock) (h : ∀ c ∈ blocks, c.items ≠ []) :
    (blocks.flatMap (splitBlock m)).flatMap (·.items) = blocks.flatMap (·.items) := by
  induction blocks with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.flatMap_append]
    rw [splitBlock_items m c (h c (by simp)), ih (fun d hd => h d (by simp [hd]))]

/-- The plan reads every item exactly once: its packets, in order, hold the sorted items. -/
theorem plan_items (g m pdu k : Nat) (items : List ReadItem) :
    ((plan g m pdu k items).flatten).flatMap (·.items) = sortItems items := by
  simp only [plan, packetize]
  rw [packFrom_flatten, List.nil_append, flatMap_splitBlock _ _ (mergeItems_nonempty _ _ _),
    mergeItems_items]

/-- … and the sorted items are a permutation of the requested ones. -/
theorem plan_items_perm (g m pdu k : Nat) (items : List ReadItem) :
    (((plan g m pdu k items).flatten).flatMap (·.items)).Perm items := by
  rw [plan_items]; exact List.mergeSort_perm _ _

theorem plan_fits (g m pdu k : Nat) (hk : 1 ≤ k) (items : List ReadItem) :
    ∀ p ∈ plan g m pdu k items, p ≠ [] ∧ p.length ≤ k ∧
      (2 ≤ p.length → requestCost p ≤ pdu ∧ replyCost p ≤ pdu) := by
  intro p hp
  exact ⟨packFrom_nonempty _ _ _ _ p hp, packFrom_fits pdu k hk [] _ (by simp) p hp⟩

end LeanS7.Optimizer
