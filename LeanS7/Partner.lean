/-!
# Partner (peer-to-peer) BSEND frames

python-snap7's `snap7.partner` exchanges BSEND/BRCV data between two stations in S7
USERDATA PDUs of function group 6 (program block communication). One data unit carries
up to a PDU's worth of the block; a longer block is split into fragments, each
acknowledged before the next is sent.

* `encodeBsend` is `Partner._build_partner_data_pdu`: the 10-byte USERDATA header, the
  12-byte parameter block (method 0x12, type/group 0x46, subfunction 1, sequence number,
  data-unit reference, last-unit flag, error code 0) and the data block (return code
  0xFF, transport size 0x09, its length, the variable specification `12 06 13 00`, the
  R-ID and, in the first data unit only, the length of the whole block), then the payload.
* `decodeBsend` is the strict reading of `Partner._parse_partner_data_pdu` for BSEND
  frames: every constant, both section lengths, the data block's own length and the
  last-unit flag (0 or 1) are checked, and nothing may follow the data section.
* `encodeAck` / `decodeAck` are `_build_partner_ack` and a strict `_parse_partner_ack`.

The first data unit of a block has sequence number 0 and carries the block length; the
following ones carry the sequence number the receiver acknowledged with, never 0, and no
length (`Partner.b_send`, `_b_recv_loop`). `BsendUnit.WellFormed` states this together
with the field ranges, and `decodeBsend_encodeBsend` proves that every well-formed data
unit is read back from its bytes. `decodeBsend_canonical` proves the converse: a frame
`decodeBsend` accepts is exactly the encoding of what it returns, so the decoder accepts
no other spelling of a data unit. `decodeAck_encodeAck` and `decodeAck_canonical` do the
same for acknowledgements.

Frames are byte lists here. USEND frames are not modelled.
-/

namespace LeanS7.Partner

/-- A big-endian 16-bit field. -/
def be16 (n : Nat) : List UInt8 := [UInt8.ofNat (n / 256), UInt8.ofNat (n % 256)]

/-- A big-endian 32-bit field. -/
def be32 (n : Nat) : List UInt8 := be16 (n / 65536) ++ be16 (n % 65536)

def val16 (hi lo : UInt8) : Nat := hi.toNat * 256 + lo.toNat

/-- One BSEND data unit. -/
structure BsendUnit where
  /-- The S7 header's PDU reference, which the acknowledgement echoes. -/
  pduRef : Nat
  /-- 0 in the first data unit of a block; the acknowledged sequence number after it. -/
  sequence : Nat
  /-- The data-unit reference shared by every fragment of one block. -/
  duRef : Nat
  /-- No data unit of this block follows. -/
  last : Bool
  /-- The R-ID that pairs BSEND with BRCV. -/
  rId : Nat
  /-- The length of the whole block, carried by the first data unit only. -/
  blockLength : Option Nat
  payload : List UInt8
  deriving DecidableEq, Repr

/-- The fields fit their wire widths, the block length is present exactly in the first
    data unit, and the data section's length fits its 16-bit field. -/
structure BsendUnit.WellFormed (u : BsendUnit) : Prop where
  pduRef : u.pduRef < 65536
  sequence : u.sequence < 256
  duRef : u.duRef < 256
  rId : u.rId < 4294967296
  first : u.sequence = 0 ↔ u.blockLength.isSome
  blockLength : ∀ n, u.blockLength = some n → n < 65536
  payload : u.payload.length + 12 + (if u.blockLength.isSome then 2 else 0) < 65536

/-- The variable specification, R-ID and (first unit) block length. -/
def varSpec (u : BsendUnit) : List UInt8 :=
  [0x12, 0x06, 0x13, 0x00] ++ be32 u.rId ++ (match u.blockLength with | some n => be16 n | none => [])

def dataSection (u : BsendUnit) : List UInt8 :=
  [0xFF, 0x09] ++ be16 ((varSpec u).length + u.payload.length) ++ varSpec u ++ u.payload

def bsendParameters (u : BsendUnit) : List UInt8 :=
  [0x00, 0x01, 0x12, 0x08, 0x12, 0x46, 0x01, UInt8.ofNat u.sequence, UInt8.ofNat u.duRef,
    if u.last then 0x00 else 0x01, 0x00, 0x00]

/-- `Partner._build_partner_data_pdu`. -/
def encodeBsend (u : BsendUnit) : List UInt8 :=
  [0x32, 0x07, 0x00, 0x00] ++ be16 u.pduRef ++ be16 12 ++ be16 (dataSection u).length ++
    bsendParameters u ++ dataSection u

/-- The strict reading of a BSEND data frame. -/
def decodeBsend : List UInt8 → Except String BsendUnit
  | 0x32 :: 0x07 :: 0x00 :: 0x00 :: r0 :: r1 :: p0 :: p1 :: d0 :: d1 :: rest =>
    if val16 p0 p1 ≠ 12 then .error "parameter length" else
    if rest.length ≠ 12 + val16 d0 d1 then .error "section lengths" else
    match rest with
    | 0x00 :: 0x01 :: 0x12 :: 0x08 :: 0x12 :: 0x46 :: 0x01 :: seq :: du :: lastByte :: 0x00 :: 0x00 ::
        0xFF :: 0x09 :: l0 :: l1 :: 0x12 :: 0x06 :: 0x13 :: 0x00 :: i0 :: i1 :: i2 :: i3 :: tail =>
      if val16 l0 l1 + 4 ≠ val16 d0 d1 then .error "data length" else
      if lastByte.toNat > 1 then .error "last-unit flag" else
      if seq.toNat = 0 then
        match tail with
        | b0 :: b1 :: payload => .ok (BsendUnit.mk (val16 r0 r1) seq.toNat du.toNat (lastByte.toNat = 0)
            (val16 i0 i1 * 65536 + val16 i2 i3) (some (val16 b0 b1)) payload)
        | _ => .error "first data unit without a block length"
      else .ok (BsendUnit.mk (val16 r0 r1) seq.toNat du.toNat (lastByte.toNat = 0)
          (val16 i0 i1 * 65536 + val16 i2 i3) none tail)
    | _ => .error "not a BSEND data frame"
  | _ => .error "not a USERDATA frame"

/-! ## Acknowledgements -/

/-- What an acknowledgement carries: the echoed PDU reference, the sequence number for
    the next fragment, and the error code (0 for success). -/
structure Ack where
  pduRef : Nat
  sequence : Nat
  errorCode : Nat
  deriving DecidableEq, Repr

structure Ack.WellFormed (a : Ack) : Prop where
  pduRef : a.pduRef < 65536
  sequence : a.sequence < 256
  errorCode : a.errorCode < 65536

/-- `Partner._build_partner_ack`, with the error code it always sends as 0 made a field. -/
def encodeAck (a : Ack) : List UInt8 :=
  [0x32, 0x07, 0x00, 0x00] ++ be16 a.pduRef ++ [0x00, 0x0C, 0x00, 0x04] ++
    [0x00, 0x01, 0x12, 0x08, 0x12, 0x86, 0x01, UInt8.ofNat a.sequence, 0x00, 0x00] ++
    be16 a.errorCode ++ [0x0A, 0x00, 0x00, 0x00]

def decodeAck : List UInt8 → Except String Ack
  | [0x32, 0x07, 0x00, 0x00, r0, r1, 0x00, 0x0C, 0x00, 0x04,
      0x00, 0x01, 0x12, 0x08, 0x12, 0x86, 0x01, seq, 0x00, 0x00, e0, e1, 0x0A, 0x00, 0x00, 0x00] =>
    .ok { pduRef := val16 r0 r1, sequence := seq.toNat, errorCode := val16 e0 e1 }
  | _ => .error "not a BSEND acknowledgement"

/-! ## Round trips -/

@[simp] theorem toNat_ofNat8 (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by simp

@[simp] theorem val16_be16_mod (n : Nat) :
    val16 (UInt8.ofNat (n / 256)) (UInt8.ofNat (n % 256)) = n % 65536 := by
  simp only [val16, toNat_ofNat8]
  omega

theorem be16_length (n : Nat) : (be16 n).length = 2 := rfl

theorem be32_length (n : Nat) : (be32 n).length = 4 := rfl

theorem uint8_ofNat_toNat_eq (b : UInt8) : UInt8.ofNat b.toNat = b := by
  simp

theorem be16_val16 (hi lo : UInt8) : be16 (val16 hi lo) = [hi, lo] := by
  have h1 := hi.toNat_lt
  have h2 := lo.toNat_lt
  simp only [be16, val16, List.cons.injEq, and_true]
  constructor
  · have : (hi.toNat * 256 + lo.toNat) / 256 = hi.toNat := by omega
    rw [this]; simp
  · have : (hi.toNat * 256 + lo.toNat) % 256 = lo.toNat := by omega
    rw [this]; simp

/-- Every well-formed BSEND data unit is read back from its frame. -/
theorem decodeBsend_encodeBsend (u : BsendUnit) (h : u.WellFormed) : decodeBsend (encodeBsend u) = .ok u := by
  obtain ⟨pduRef, sequence, duRef, last, rId, blockLength, payload⟩ := u
  obtain ⟨hr, hs, hd, hi, hfirst, hlen, hp⟩ := h
  simp only at hr hs hd hi hfirst hlen hp
  cases blockLength with
  | none =>
    have hs0 : sequence ≠ 0 := by simpa using hfirst
    simp only [Option.isSome_none, Bool.false_eq_true, if_false] at hp
    simp only [encodeBsend, dataSection, bsendParameters, varSpec, be32, be16, List.append_assoc,
      List.cons_append, List.nil_append, List.length_cons, List.length_append, List.length_nil]
    simp only [decodeBsend, val16_be16_mod, toNat_ofNat8]
    cases last <;> simp <;>
      (rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)]
       simp only [Except.ok.injEq, BsendUnit.mk.injEq]
       refine ⟨by omega, by omega, by omega, trivial, by omega, trivial, trivial⟩)
  | some n =>
    have hn := hlen n rfl
    simp only [Option.isSome_some, if_true] at hp
    have hs0 : sequence = 0 := by simpa using hfirst
    subst hs0
    simp only [encodeBsend, dataSection, bsendParameters, varSpec, be32, be16, List.append_assoc,
      List.cons_append, List.nil_append, List.length_cons, List.length_append, List.length_nil]
    simp only [decodeBsend, val16_be16_mod, toNat_ofNat8]
    cases last <;> simp <;>
      (rw [if_pos (by omega), if_pos (by omega)]
       simp only [Except.ok.injEq, BsendUnit.mk.injEq, Option.some.injEq]
       refine ⟨by omega, trivial, by omega, trivial, by omega, by omega, trivial⟩)

theorem be16_eq (n m : Nat) (h : n = m) : be16 n = be16 m := by rw [h]

theorem val16_lt (hi lo : UInt8) : val16 hi lo < 65536 := by
  have := hi.toNat_lt; have := lo.toNat_lt; simp only [val16]; omega

theorem be16_of_val16 (hi lo : UInt8) (n : Nat) (h : val16 hi lo = n) : be16 n = [hi, lo] := by
  rw [← h, be16_val16]

theorem be32_val (i0 i1 i2 i3 : UInt8) : be32 (val16 i0 i1 * 65536 + val16 i2 i3) = [i0, i1, i2, i3] := by
  have h1 := val16_lt i2 i3
  unfold be32
  rw [show (val16 i0 i1 * 65536 + val16 i2 i3) / 65536 = val16 i0 i1 by omega,
    show (val16 i0 i1 * 65536 + val16 i2 i3) % 65536 = val16 i2 i3 by omega, be16_val16, be16_val16]
  rfl

theorem lastByte_eq (b : UInt8) (h : ¬ b.toNat > 1) : (if (b.toNat = 0) then (0x00 : UInt8) else 0x01) = b := by
  have hb : b.toNat = 0 ∨ b.toNat = 1 := by omega
  rcases hb with hb | hb
  · rw [if_pos hb]; exact UInt8.toNat_inj.mp (by simp [hb])
  · rw [if_neg (by omega)]; exact UInt8.toNat_inj.mp (by simp [hb])

/-- A frame `decodeBsend` accepts is exactly the encoding of the data unit it returns, and
    that data unit is well formed: the decoder accepts no other spelling of a data unit. -/
theorem decodeBsend_canonical (bytes : List UInt8) (u : BsendUnit) (h : decodeBsend bytes = .ok u) :
    u.WellFormed ∧ encodeBsend u = bytes := by
  unfold decodeBsend at h
  split at h
  · rename_i r0 r1 p0 p1 d0 d1 rest
    split at h
    · cases h
    split at h
    · cases h
    rename_i hp hrest
    split at h
    · rename_i seq du lastByte l0 l1 i0 i1 i2 i3 tail
      split at h
      · cases h
      rename_i hl
      split at h
      · cases h
      rename_i hlast
      have hp12 : val16 p0 p1 = 12 := by omega
      simp only [List.length_cons] at hrest
      split at h
      · rename_i hseq
        split at h
        · rename_i b0 b1 payload
          cases h
          simp only [List.length_cons] at hrest
          refine ⟨⟨val16_lt _ _, seq.toNat_lt, du.toNat_lt, ?_, by simp [hseq], ?_, ?_⟩, ?_⟩
          · show val16 i0 i1 * 65536 + val16 i2 i3 < 4294967296
            have := val16_lt i0 i1; have := val16_lt i2 i3; omega
          · intro n hn; cases hn; exact val16_lt _ _
          · show payload.length + 12 + (if (some (val16 b0 b1)).isSome then 2 else 0) < 65536
            simp only [Option.isSome_some, if_true]
            have := val16_lt d0 d1; omega
          · simp only [encodeBsend, dataSection, bsendParameters, varSpec, be16_val16, be32_val,
              uint8_ofNat_toNat_eq, List.length_append, List.length_cons, List.length_nil, be32_length,
              be16_length]
            rw [be16_eq _ (val16 p0 p1) (by omega), be16_val16, be16_eq _ (val16 d0 d1) (by omega), be16_val16,
              be16_eq _ (val16 l0 l1) (by omega), be16_val16]
            simp [lastByte_eq lastByte hlast]
        · cases h
      · rename_i hseq
        cases h
        refine ⟨⟨val16_lt _ _, seq.toNat_lt, du.toNat_lt, ?_, by simp [hseq], ?_, ?_⟩, ?_⟩
        · show val16 i0 i1 * 65536 + val16 i2 i3 < 4294967296
          have := val16_lt i0 i1; have := val16_lt i2 i3; omega
        · intro n hn; cases hn
        · show tail.length + 12 + (if (none : Option Nat).isSome then 2 else 0) < 65536
          simp only [Option.isSome_none, Bool.false_eq_true, if_false]
          have := val16_lt d0 d1; omega
        · simp only [encodeBsend, dataSection, bsendParameters, varSpec, be16_val16, be32_val,
            uint8_ofNat_toNat_eq, List.length_append, List.length_cons, List.length_nil, be32_length,
            be16_length]
          rw [be16_eq _ (val16 p0 p1) (by omega), be16_val16, be16_eq _ (val16 d0 d1) (by omega), be16_val16,
            be16_eq _ (val16 l0 l1) (by omega), be16_val16]
          simp [lastByte_eq lastByte hlast]
    · cases h
  · cases h

theorem decodeAck_encodeAck (a : Ack) (h : a.WellFormed) : decodeAck (encodeAck a) = .ok a := by
  obtain ⟨pduRef, sequence, errorCode⟩ := a
  obtain ⟨hr, hs, he⟩ := h
  simp only at hr hs he
  simp only [encodeAck, decodeAck, be16, List.cons_append, List.nil_append, val16_be16_mod, toNat_ofNat8,
    Except.ok.injEq, Ack.mk.injEq]
  omega

/-- An acknowledgement `decodeAck` accepts is the encoding of what it returns. -/
theorem decodeAck_canonical (bytes : List UInt8) (a : Ack) (h : decodeAck bytes = .ok a) :
    a.WellFormed ∧ encodeAck a = bytes := by
  unfold decodeAck at h
  split at h
  · rename_i r0 r1 seq e0 e1
    cases h
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [val16]; have := r0.toNat_lt; have := r1.toNat_lt; omega
    · exact seq.toNat_lt
    · simp only [val16]; have := e0.toNat_lt; have := e1.toNat_lt; omega
    · simp only [encodeAck, be16_val16, uint8_ofNat_toNat_eq]; rfl
  · cases h

end LeanS7.Partner
