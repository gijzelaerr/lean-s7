import LeanS7.Partner

/-!
# The BSEND fragment sequence

python-snap7's `Partner.b_send` sends a block of up to 65534 bytes as one data unit when it
fits, and otherwise as fragments: the first carries the block length and `pdu - 36` bytes,
the others `pdu - 34`, and every one waits for its acknowledgement. The first data unit has
sequence number 0; the receiver answers it with a new sequence number (its counter, stepped
past 0) and every following data unit carries that number back.

* `chunks` is how `b_send` splits the block, and `bsendUnits` the data units it sends, given
  the sequence number the receiver acknowledged the first one with.
* `recvLoop` is `Partner._b_recv_loop`: the acknowledgements it sends and the checks it makes
  while it reassembles (the announced length, at most 65534 bytes), as python-snap7 makes them.

Proved: the fragments are the block (`chunks_join`), each fits its PDU
(`bsendUnits_fit`), and the receiver reassembles exactly the block the sender split,
acknowledging every data unit with the sequence number the sender then uses
(`recvLoop_bsendUnits`).

`recvLoop` copies python-snap7's checks, not stricter ones: it does not compare the data-unit
reference or R-ID of following units with the first, does not check a following unit's
sequence number against the one it acknowledged, checks the announced length only for a
fragmented block, and a new first unit in the middle of a block restarts the length but
keeps the bytes already received. These are listed in docs/COMPLETENESS.md.
-/

namespace LeanS7.Partner

/-! ## Sending -/

/-- The fragments after the first, at most `size` bytes each (`size ≥ 1`). -/
def chunksRest (size : Nat) (data : List UInt8) : List (List UInt8) :=
  if data.length ≤ size ∨ size = 0 then [data]
  else data.take size :: chunksRest size (data.drop size)
termination_by data.length
decreasing_by simp; omega

/-- `b_send`'s split: the whole block when it fits `first` bytes, else `first` bytes and then
    pieces of `rest` bytes. -/
def chunks (first rest : Nat) (data : List UInt8) : List (List UInt8) :=
  if data.length ≤ first then [data] else data.take first :: chunksRest rest (data.drop first)

/-- The data units after the first: sequence number `s`, the last one flagged. -/
def tailUnits (pduRef duRef rId s : Nat) : List (List UInt8) → List BsendUnit
  | [] => []
  | [d] => [⟨pduRef, s, duRef, true, rId, none, d⟩]
  | d :: e :: r => ⟨pduRef, s, duRef, false, rId, none, d⟩ :: tailUnits pduRef duRef rId s (e :: r)

/-- The data units `b_send` sends for `data` with a negotiated PDU size `pdu`, when the receiver
    acknowledges the first one with sequence number `s`. One PDU reference for all of them
    (python-snap7 takes a new one each time; the receiver only echoes it). -/
def bsendUnits (pdu pduRef duRef rId s : Nat) (data : List UInt8) : List BsendUnit :=
  match chunks (pdu - 36) (pdu - 34) data with
  | [] => []
  | c :: cs => ⟨pduRef, 0, duRef, cs.isEmpty, rId, some data.length, c⟩ :: tailUnits pduRef duRef rId s cs

/-! ## Receiving -/

/-- `_next_bsend_param_sequence`: the counter plus one, modulo 256, never 0. -/
def nextSeq (c : Nat) : Nat := if (c + 1) % 256 = 0 then 1 else (c + 1) % 256

/-- A frame `_b_recv_loop` reads. -/
inductive Frame where
  | bsend (u : BsendUnit)
  | usend (f : UsendFrame)
  deriving DecidableEq, Repr

/-- What the loop ends with: a reassembled block, a USEND frame, or nothing yet (python-snap7
    waits for the next frame). -/
inductive Outcome where
  | block (data : List UInt8)
  | usend (f : UsendFrame)
  | incomplete
  deriving DecidableEq, Repr

structure RecvState where
  fragmented : Bool
  acc : List UInt8
  /-- The announced length (`bsend_lengh`). -/
  total : Nat
  /-- `bsend_param_sequence`. -/
  counter : Nat
  /-- The acknowledgements sent: PDU reference and sequence number. -/
  acks : List (Nat × Nat)
  deriving DecidableEq, Repr

def RecvState.init (counter : Nat) : RecvState := ⟨false, [], 0, counter, []⟩

/-- `Partner._b_recv_loop`, frame by frame. -/
def recvLoop : RecvState → List Frame → Except String (Outcome × RecvState)
  | st, [] => .ok (.incomplete, st)
  | st, .usend f :: _ =>
    if st.fragmented then .error "Received u_send data during a fragmented `bsend` reception"
    else .ok (.usend f, st)
  | st, .bsend u :: rest =>
    let counter := if u.sequence = 0 then nextSeq st.counter else st.counter
    let seq := if u.sequence = 0 then counter else u.sequence
    let total := if u.sequence = 0 then u.blockLength.getD 0 else st.total
    let acks := st.acks ++ [(u.pduRef, seq)]
    if u.last then
      let received := if st.fragmented then st.acc ++ u.payload else u.payload
      let reassembled := if st.fragmented then received else st.acc
      if st.fragmented ∧ total ≠ received.length then .error "Incorrect bsend-lenght"
      else if 65534 < reassembled.length ∨ 65534 < received.length then .error "too long"
      else if total < reassembled.length then .error "longer than announced"
      else .ok (.block received, ⟨st.fragmented, reassembled, total, counter, acks⟩)
    else
      let acc := st.acc ++ u.payload
      if 65534 < acc.length ∨ 65534 < u.payload.length then .error "too long"
      else if total < acc.length then .error "longer than announced"
      else recvLoop ⟨true, acc, total, counter, acks⟩ rest

/-! ## Proofs -/

theorem chunksRest_join (size : Nat) (data : List UInt8) : (chunksRest size data).flatten = data := by
  induction data using chunksRest.induct size with
  | case1 data h => rw [chunksRest, if_pos h]; simp
  | case2 data h ih => rw [chunksRest, if_neg h]; simp [ih]

theorem chunksRest_size (size : Nat) (hs : 1 ≤ size) (data : List UInt8) :
    ∀ c ∈ chunksRest size data, c.length ≤ size ∨ (c = data ∧ c.length ≤ size) := by
  induction data using chunksRest.induct size with
  | case1 data h =>
    rw [chunksRest, if_pos h]; simp only [List.mem_singleton]
    intro c hc; subst hc; left; omega
  | case2 data h ih =>
    rw [chunksRest, if_neg h]
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · left; simp [Nat.min_le_left]
    · rcases ih c hc with h1 | ⟨_, h1⟩ <;> exact Or.inl h1

theorem chunksRest_ne_nil (size : Nat) (data : List UInt8) : chunksRest size data ≠ [] := by
  rw [chunksRest]; split <;> simp

/-- The fragments are the block. -/
theorem chunks_join (first rest : Nat) (data : List UInt8) : (chunks first rest data).flatten = data := by
  unfold chunks; split
  · simp
  · simp [chunksRest_join]

theorem chunks_ne_nil (first rest : Nat) (data : List UInt8) : chunks first rest data ≠ [] := by
  unfold chunks; split <;> simp

theorem nextSeq_ne_zero (c : Nat) : nextSeq c ≠ 0 := by
  unfold nextSeq; split <;> omega

theorem nextSeq_lt (c : Nat) : nextSeq c < 256 := by
  unfold nextSeq; split <;> omega

theorem encodeBsend_length (u : BsendUnit) :
    (encodeBsend u).length = 34 + (if u.blockLength.isSome then 2 else 0) + u.payload.length := by
  cases h : u.blockLength <;>
    simp [encodeBsend, dataSection, bsendParameters, varSpec, be16_length, be32_length, h] <;> omega

theorem chunks_first (first rest : Nat) (data : List UInt8) (c : List UInt8) (cs : List (List UInt8))
    (h : chunks first rest data = c :: cs) : c.length ≤ first ∧ cs = chunksRest rest (data.drop first) ∨
      (c = data ∧ data.length ≤ first ∧ cs = []) := by
  unfold chunks at h
  split at h
  · simp at h; right; exact ⟨h.1.symm, by assumption, h.2⟩
  · simp at h; left; obtain ⟨rfl, rfl⟩ := h; exact ⟨by simp [Nat.min_le_left], rfl⟩

theorem tailUnits_mem (pduRef duRef rId s : Nat) : ∀ (ds : List (List UInt8)) (u : BsendUnit),
    u ∈ tailUnits pduRef duRef rId s ds → u.blockLength = none ∧ u.payload ∈ ds
  | [], u, h => by simp [tailUnits] at h
  | [d], u, h => by simp [tailUnits] at h; subst h; simp
  | d :: e :: r, u, h => by
    simp only [tailUnits, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · have := tailUnits_mem pduRef duRef rId s (e :: r) u h
      exact ⟨this.1, List.mem_cons_of_mem _ this.2⟩

theorem tailUnits_length (pduRef duRef rId s : Nat) : ∀ (ds : List (List UInt8)),
    (tailUnits pduRef duRef rId s ds).length = ds.length
  | [] => rfl
  | [_] => rfl
  | _ :: e :: r => by simp [tailUnits, tailUnits_length pduRef duRef rId s (e :: r)]

/-- Every data unit `b_send` sends fits the negotiated PDU. -/
theorem bsendUnits_fit (pdu pduRef duRef rId s : Nat) (hp : 37 ≤ pdu) (data : List UInt8) :
    ∀ u ∈ bsendUnits pdu pduRef duRef rId s data, (encodeBsend u).length ≤ pdu := by
  intro u hu
  unfold bsendUnits at hu
  split at hu
  · simp at hu
  · rename_i c cs hc
    simp only [List.mem_cons] at hu
    rcases hu with rfl | hu
    · rw [encodeBsend_length]
      simp only [Option.isSome_some, ite_true]
      rcases chunks_first _ _ _ _ _ hc with ⟨h1, _⟩ | ⟨rfl, h1, _⟩ <;> omega
    · obtain ⟨hb, hm⟩ := tailUnits_mem _ _ _ _ cs u hu
      rw [encodeBsend_length, hb]
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
      rcases chunks_first _ _ _ _ _ hc with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
      · rcases chunksRest_size (pdu - 34) (by omega) _ u.payload hm with h | ⟨_, h⟩ <;> omega
      · simp at hm

/-- What the following units leave: the bytes so far, the block length announced, the counter. -/
theorem recvLoop_tail (pduRef duRef rId s : Nat) (hs : s ≠ 0) :
    ∀ (ds : List (List UInt8)) (acc : List UInt8) (total counter : Nat) (acks : List (Nat × Nat)),
      ds ≠ [] → acc.length + ds.flatten.length = total → total ≤ 65534 →
      ∃ st, recvLoop ⟨true, acc, total, counter, acks⟩ ((tailUnits pduRef duRef rId s ds).map .bsend) =
        .ok (.block (acc ++ ds.flatten), st) ∧ st.counter = counter ∧
        st.acks = acks ++ ds.map fun _ => (pduRef, s)
  | [], _, _, _, _, h, _, _ => absurd rfl h
  | [d], acc, total, counter, acks, _, hl, ht => by
    simp at hl
    refine ⟨⟨true, acc ++ d, total, counter, acks ++ [(pduRef, s)]⟩, ?_, rfl, by simp⟩
    simp only [tailUnits, List.map_cons, List.map_nil, recvLoop, hs, ite_false, ite_true]
    rw [if_neg (by simp; omega), if_neg (by simp; omega), if_neg (by simp; omega)]
    simp
  | d :: e :: r, acc, total, counter, acks, _, hl, ht => by
    have hl' : (acc ++ d).length + (e :: r).flatten.length = total := by
      simp only [List.flatten_cons, List.length_append] at hl ⊢; omega
    obtain ⟨st, h1, h2, h3⟩ := recvLoop_tail pduRef duRef rId s hs (e :: r) (acc ++ d) total counter
      (acks ++ [(pduRef, s)]) (by simp) hl' ht
    refine ⟨st, ?_, h2, ?_⟩
    · simp only [tailUnits, List.map_cons, recvLoop, hs, ite_false, Bool.false_eq_true]
      simp only [List.flatten_cons, List.length_append] at hl
      rw [if_neg (by simp; omega), if_neg (by simp; omega)]
      rw [h1]; simp
    · rw [h3]; simp

/-- The receiver reassembles exactly the block the sender split, and acknowledges every data
    unit with the sequence number it gave the first, which the following units carry back. -/
theorem recvLoop_bsendUnits (pdu pduRef duRef rId counter : Nat) (data : List UInt8)
    (hd : data.length ≤ 65534) :
    ∃ st, recvLoop (.init counter) ((bsendUnits pdu pduRef duRef rId (nextSeq counter) data).map .bsend) =
      .ok (.block data, st) ∧
      st.acks = (bsendUnits pdu pduRef duRef rId (nextSeq counter) data).map fun _ => (pduRef, nextSeq counter) := by
  unfold bsendUnits
  split
  · rename_i h; exact absurd h (chunks_ne_nil _ _ _)
  · rename_i c cs hc
    have hj := chunks_join (pdu - 36) (pdu - 34) data
    rw [hc] at hj
    simp only [List.flatten_cons] at hj
    cases cs with
    | nil =>
      simp at hj; subst hj
      refine ⟨⟨false, [], c.length, nextSeq counter, [(pduRef, nextSeq counter)]⟩, ?_, by simp [tailUnits]⟩
      simp only [List.map_cons, List.map_nil, recvLoop, RecvState.init, ite_true, List.isEmpty_nil,
        tailUnits, Bool.false_eq_true, ite_false, List.nil_append, Option.getD_some]
      rw [if_neg (by simp), if_neg (by simp; omega), if_neg (by simp)]
    | cons c2 cs2 =>
      have hl : c.length + (c2 :: cs2).flatten.length = data.length := by rw [← hj]; simp
      obtain ⟨st, h1, _, h3⟩ := recvLoop_tail pduRef duRef rId (nextSeq counter) (nextSeq_ne_zero _) (c2 :: cs2)
        c data.length (nextSeq counter) [(pduRef, nextSeq counter)] (by simp) hl hd
      refine ⟨st, ?_, ?_⟩
      · simp only [List.map_cons, recvLoop, RecvState.init, ite_true, List.isEmpty_cons, Bool.false_eq_true,
          List.nil_append, Option.getD_some]
        have h65 : ¬ (65534 < c.length ∨ 65534 < c.length) := by omega
        have hlt : ¬ data.length < c.length := by omega
        simp only [h65, hlt, h1, hj, ite_false]
      · rw [h3]
        simp [List.map_const', tailUnits_length, List.replicate_succ]

end LeanS7.Partner
