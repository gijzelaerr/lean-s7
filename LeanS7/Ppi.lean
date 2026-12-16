/-!
# PPI frames (S7-200 serial)

python-snap7's `snap7.ppi` talks to S7-200 controllers over the PPI serial bus, which frames
S7 PDUs with the PROFIBUS FDL telegrams SD1, SD2, SD3 and the short acknowledgement SC.

* `frameBytes` lays out a frame: SC is the single byte `E5`; SD1 is `10 DA SA FC FCS 16`;
  SD2 is `68 LE LE 68`, the body `DA SA FC` and the payload, then `FCS 16`, where LE is the
  body length; SD3 is `A2 DA SA FC`, eight payload bytes and `FCS 16`. FCS is the sum of the
  body bytes modulo 256 (`_checksum`).
* `encodeSd1`, `encodeSd2` and `encodeSd3` are python-snap7's `encode_sd1/2/3`: station
  addresses must be 0 to 126, the control byte a byte, an SD2 body at most 249 bytes (so the
  payload at most 246) and an SD3 payload exactly 8 bytes.
* `decodeFrame` is `decode_frame`, check for check: the start delimiter, the exact length of
  SC, SD1 and SD3 frames, both SD2 length bytes and the repeated delimiter, the SD2 length
  against the frame, the end delimiter and the checksum. Like python-snap7 it does not check
  station addresses, and it reads SD2 bodies of 250 to 255 bytes that `encode_sd2` refuses
  to write (FDL limits LE to 249; the decoder only needs LE to match the frame).
* `readFrame` is `PPITransport._read_frame` on a byte stream: it reads the delimiter, then
  as many bytes as that frame type needs (for SD2, three header bytes and LE + 2 more) and
  decodes them; the bytes after the frame are left for the next read. It fails with a timeout
  when the stream ends first (python-snap7's `S7ConnectionError`) and with a protocol error
  otherwise (`S7ProtocolError`), leaving the bytes it did not read.

`decodeFrame_frameBytes` reads every well-formed frame back from its bytes and
`decodeFrame_canonical` proves the converse: an accepted frame is exactly the bytes of what
`decodeFrame` returns, so no other spelling is read. `decodeFrame_encodeSd2` (and its SD1 and
SD3 counterparts) follows for every frame python-snap7's encoders write, and
`readFrame_frameBytes` proves that the stream reader takes exactly one frame and leaves the
rest; `readFrame_ok` that what it returns was on the stream in exactly those bytes. The serial port itself is a trust boundary.

Frames are byte lists here.
-/

namespace LeanS7.Ppi

/-- A decoded PPI frame (`PPIFrame`). -/
inductive Frame where
  /-- The one-byte short acknowledgement `E5`. -/
  | sc
  /-- A fixed-length frame without data. -/
  | sd1 (destination source control : UInt8)
  /-- A variable-length frame; the payload is an S7 PDU. -/
  | sd2 (destination source control : UInt8) (payload : List UInt8)
  /-- A frame with exactly eight data bytes. -/
  | sd3 (destination source control : UInt8) (payload : List UInt8)
  deriving DecidableEq, Repr

/-- `_checksum`: the sum of the body bytes modulo 256. -/
def checksum (body : List UInt8) : UInt8 := UInt8.ofNat ((body.map UInt8.toNat).sum % 256)

/-- The bytes of a frame. -/
def frameBytes : Frame → List UInt8
  | .sc => [0xE5]
  | .sd1 d s c => [0x10, d, s, c, checksum [d, s, c], 0x16]
  | .sd2 d s c p =>
    let body := d :: s :: c :: p
    let le := UInt8.ofNat body.length
    [0x68, le, le, 0x68] ++ body ++ [checksum body, 0x16]
  | .sd3 d s c p => 0xA2 :: (d :: s :: c :: p) ++ [checksum (d :: s :: c :: p), 0x16]

/-- The frames `decodeFrame` reads back: an SD2 body fits its length byte and an SD3 frame
carries eight data bytes. -/
def Frame.WellFormed : Frame → Prop
  | .sc | .sd1 .. => True
  | .sd2 _ _ _ p => p.length + 3 < 256
  | .sd3 _ _ _ p => p.length = 8

/-- Split a list into everything but its last two bytes, and those two bytes. -/
def splitTail : List UInt8 → Option (List UInt8 × UInt8 × UInt8)
  | [] | [_] => none
  | [k, e] => some ([], k, e)
  | x :: y :: z :: zs => (splitTail (y :: z :: zs)).map fun (b, k, e) => (x :: b, k, e)

/-- The checks every SD frame ends with, then its body fields. -/
def finish (body : List UInt8) (k e : UInt8)
    (mk : UInt8 → UInt8 → UInt8 → List UInt8 → Frame) : Except String Frame :=
  if e ≠ 0x16 then .error "Invalid PPI end delimiter"
  else if k ≠ checksum body then .error "Invalid PPI frame checksum"
  else match body with
    | d :: s :: c :: p => .ok (mk d s c p)
    | _ => .error "PPI frame body is too short"

/-- `decode_frame`. -/
def decodeFrame : List UInt8 → Except String Frame
  | [] => .error "Empty PPI frame"
  | t :: rest =>
    if t = 0xE5 then
      if rest = [] then .ok .sc else .error "SC acknowledgement must be exactly one byte"
    else if t = 0x10 then
      match splitTail rest with
      | some (body, k, e) =>
        if body.length = 3 then finish body k e fun d s c _ => .sd1 d s c
        else .error "SD1 frame must be 6 bytes"
      | none => .error "SD1 frame must be 6 bytes"
    else if t = 0x68 then
      match rest with
      | l1 :: l2 :: t2 :: tail =>
        if l1 ≠ l2 ∨ t2 ≠ 0x68 then .error "Invalid SD2 repeated length or delimiter"
        else match splitTail tail with
          | some (body, k, e) =>
            if body.length = l1.toNat then finish body k e .sd2 else .error "SD2 length mismatch"
          | none => .error "SD2 length mismatch"
      | _ => .error "SD2 frame is too short"
    else if t = 0xA2 then
      match splitTail rest with
      | some (body, k, e) =>
        if body.length = 11 then finish body k e .sd3 else .error "SD3 frame must be 14 bytes"
      | none => .error "SD3 frame must be 14 bytes"
    else .error "Unknown PPI start delimiter"

/-- `_validate_station`. -/
def validStation (a : Nat) : Bool := a ≤ 126

/-- `encode_sd1`. -/
def encodeSd1 (destination source control : Nat) : Except String (List UInt8) :=
  if !(validStation destination && validStation source) then .error "PPI station address must be between 0 and 126"
  else if control ≥ 256 then .error "bytes must be in range(0, 256)"
  else .ok (frameBytes (.sd1 (UInt8.ofNat destination) (UInt8.ofNat source) (UInt8.ofNat control)))

/-- `encode_sd2`. -/
def encodeSd2 (destination source control : Nat) (payload : List UInt8) : Except String (List UInt8) :=
  if !(validStation destination && validStation source) then .error "PPI station address must be between 0 and 126"
  else if control ≥ 256 then .error "bytes must be in range(0, 256)"
  else if payload.length + 3 > 249 then .error "SD2 body exceeds the 249-byte limit"
  else .ok (frameBytes (.sd2 (UInt8.ofNat destination) (UInt8.ofNat source) (UInt8.ofNat control) payload))

/-- `encode_sd3`. -/
def encodeSd3 (destination source control : Nat) (payload : List UInt8) : Except String (List UInt8) :=
  if !(validStation destination && validStation source) then .error "PPI station address must be between 0 and 126"
  else if payload.length ≠ 8 then .error "SD3 payload must contain exactly 8 bytes"
  else if control ≥ 256 then .error "bytes must be in range(0, 256)"
  else .ok (frameBytes (.sd3 (UInt8.ofNat destination) (UInt8.ofNat source) (UInt8.ofNat control) payload))

/-- Why `PPITransport._read_frame` fails: the port ran dry (`S7ConnectionError`, a timeout) or
the bytes are not a frame (`S7ProtocolError`). -/
inductive ReadError where
  | timeout
  | protocol
  deriving DecidableEq, Repr

/-- Read `n` more bytes after `head` and decode the frame they make. A port that runs dry has
given up the bytes it had. -/
def readAfter (head : List UInt8) (n : Nat) (rest : List UInt8) : Except ReadError Frame × List UInt8 :=
  if rest.length < n then (.error .timeout, [])
  else (match decodeFrame (head ++ rest.take n) with
    | .ok f => .ok f
    | .error _ => .error .protocol, rest.drop n)

/-- `PPITransport._read_frame` on a byte stream: one frame or why there is none, and the bytes
left on the port either way. -/
def readFrame : List UInt8 → Except ReadError Frame × List UInt8
  | [] => (.error .timeout, [])
  | t :: rest =>
    if t = 0xE5 then (.ok .sc, rest)
    else if t = 0x10 then readAfter [t] 5 rest
    else if t = 0x68 then
      match rest with
      | l1 :: l2 :: t2 :: more =>
        if l1 ≠ l2 ∨ t2 ≠ 0x68 then (.error .protocol, more)
        else readAfter [t, l1, l2, t2] (l1.toNat + 2) more
      | _ => (.error .timeout, [])
    else if t = 0xA2 then readAfter [t] 13 rest
    else (.error .protocol, rest)

/-! ## Proofs -/

theorem splitTail_cons (x : UInt8) : ∀ (l : List UInt8), 2 ≤ l.length →
    splitTail (x :: l) = (splitTail l).map fun (b, k, e) => (x :: b, k, e)
  | _ :: _ :: _, _ => rfl

theorem splitTail_append (body : List UInt8) (k e : UInt8) :
    splitTail (body ++ [k, e]) = some (body, k, e) := by
  induction body with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, splitTail_cons _ _ (by simp), ih]; rfl

theorem splitTail_eq : ∀ (bytes body : List UInt8) (k e : UInt8),
    splitTail bytes = some (body, k, e) → bytes = body ++ [k, e]
  | [], _, _, _, h => by simp [splitTail] at h
  | [_], _, _, _, h => by simp [splitTail] at h
  | [a, b], body, k, e, h => by
    simp only [splitTail, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  | x :: y :: z :: zs, body, k, e, h => by
    simp only [splitTail] at h
    cases hs : splitTail (y :: z :: zs) with
    | none => rw [hs] at h; simp at h
    | some r =>
      obtain ⟨b, k', e'⟩ := r
      rw [hs] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [splitTail_eq _ _ _ _ hs]; rfl

theorem finish_ok (d s c : UInt8) (p : List UInt8) (mk : UInt8 → UInt8 → UInt8 → List UInt8 → Frame) :
    finish (d :: s :: c :: p) (checksum (d :: s :: c :: p)) 0x16 mk = .ok (mk d s c p) := by
  simp [finish]

theorem finish_eq (body : List UInt8) (k e : UInt8) (mk : UInt8 → UInt8 → UInt8 → List UInt8 → Frame)
    (f : Frame) (h : finish body k e mk = .ok f) :
    ∃ d s c p, body = d :: s :: c :: p ∧ k = checksum body ∧ e = 0x16 ∧ f = mk d s c p := by
  unfold finish at h
  by_cases he : e = 0x16
  · by_cases hk : k = checksum body
    · simp only [he, hk, ne_eq, not_true_eq_false, ↓reduceIte] at h
      match body, h with
      | d :: s :: c :: p, h =>
        simp only [Except.ok.injEq] at h
        exact ⟨d, s, c, p, rfl, hk, he, h.symm⟩
    · simp [he, hk] at h
  · simp [he] at h

theorem toNat_ofNat_lt (n : Nat) (h : n < 256) : (UInt8.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

theorem decodeFrame_frameBytes (f : Frame) (h : f.WellFormed) : decodeFrame (frameBytes f) = .ok f := by
  cases f with
  | sc => rfl
  | sd1 d s c =>
    show decodeFrame (0x10 :: ([d, s, c] ++ [checksum [d, s, c], 0x16])) = _
    simp only [decodeFrame, splitTail_append]
    simp [finish]
  | sd2 d s c p =>
    simp only [Frame.WellFormed] at h
    show decodeFrame (0x68 :: UInt8.ofNat (p.length + 3) :: UInt8.ofNat (p.length + 3) :: 0x68 ::
      ((d :: s :: c :: p) ++ [checksum (d :: s :: c :: p), 0x16])) = _
    simp only [decodeFrame, splitTail_append]
    simp [finish]; omega
  | sd3 d s c p =>
    simp only [Frame.WellFormed] at h
    show decodeFrame (0xA2 :: ((d :: s :: c :: p) ++ [checksum (d :: s :: c :: p), 0x16])) = _
    simp only [decodeFrame, splitTail_append]
    simp [finish, h]

theorem decodeFrame_canonical (bytes : List UInt8) (f : Frame) (h : decodeFrame bytes = .ok f) :
    frameBytes f = bytes ∧ f.WellFormed := by
  match bytes, h with
  | [], h => simp [decodeFrame] at h
  | t :: rest, h =>
    simp only [decodeFrame] at h
    by_cases h1 : t = 0xE5
    · simp only [h1, ↓reduceIte] at h
      by_cases hr : rest = []
      · simp only [hr, ↓reduceIte, Except.ok.injEq] at h
        subst h hr h1; exact ⟨rfl, trivial⟩
      · simp [hr] at h
    simp only [h1, ↓reduceIte] at h
    by_cases h2 : t = 0x10
    · simp only [h2, ↓reduceIte] at h
      cases hs : splitTail rest with
      | none => rw [hs] at h; simp at h
      | some r =>
        obtain ⟨body, k, e⟩ := r
        rw [hs] at h
        simp only at h
        by_cases hl : body.length = 3
        · simp only [hl, ↓reduceIte] at h
          obtain ⟨d, s, c, p, rfl, rfl, rfl, rfl⟩ := finish_eq _ _ _ _ _ h
          have hp : p = [] := by simpa using hl
          subst hp h2
          rw [splitTail_eq _ _ _ _ hs]; exact ⟨rfl, trivial⟩
        · simp [hl] at h
    simp only [h2, ↓reduceIte] at h
    by_cases h3 : t = 0x68
    · simp only [h3, ↓reduceIte] at h
      match rest, h with
      | l1 :: l2 :: t2 :: tail, h =>
        simp only at h
        by_cases hc : l1 ≠ l2 ∨ t2 ≠ 0x68
        · simp [hc] at h
        simp only [hc, ↓reduceIte] at h
        have hl12 : l1 = l2 := by
          by_cases hh : l1 = l2
          · exact hh
          · exact absurd (Or.inl hh) hc
        have ht2 : t2 = 0x68 := by
          by_cases hh : t2 = 0x68
          · exact hh
          · exact absurd (Or.inr hh) hc
        cases hs : splitTail tail with
        | none => rw [hs] at h; simp at h
        | some r =>
          obtain ⟨body, k, e⟩ := r
          rw [hs] at h
          simp only at h
          by_cases hl : body.length = l1.toNat
          · simp only [hl, ↓reduceIte] at h
            obtain ⟨d, s, c, p, rfl, rfl, rfl, rfl⟩ := finish_eq _ _ _ _ _ h
            have hlt := l1.toNat_lt
            have hlen : p.length + 3 = l1.toNat := by simpa using hl
            have hle : UInt8.ofNat (p.length + 3) = l1 := by
              rw [hlen]; exact UInt8.ofNat_toNat
            subst h3 hl12 ht2
            rw [splitTail_eq _ _ _ _ hs]
            refine ⟨?_, ?_⟩
            · show [0x68, UInt8.ofNat (p.length + 3), UInt8.ofNat (p.length + 3), 0x68] ++ _ ++ _ = _
              rw [hle]; rfl
            · show p.length + 3 < 256; omega
          · simp [hl] at h
      | [], h => simp at h
      | [_], h => simp at h
      | [_, _], h => simp at h
    simp only [h3, ↓reduceIte] at h
    by_cases h4 : t = 0xA2
    · simp only [h4, ↓reduceIte] at h
      cases hs : splitTail rest with
      | none => rw [hs] at h; simp at h
      | some r =>
        obtain ⟨body, k, e⟩ := r
        rw [hs] at h
        simp only at h
        by_cases hl : body.length = 11
        · simp only [hl, ↓reduceIte] at h
          obtain ⟨d, s, c, p, rfl, rfl, rfl, rfl⟩ := finish_eq _ _ _ _ _ h
          subst h4
          rw [splitTail_eq _ _ _ _ hs]
          refine ⟨rfl, ?_⟩
          show p.length = 8; simpa using hl
        · simp [hl] at h
    simp [h4] at h

theorem decodeFrame_encodeSd1 (d s c : Nat) (bytes : List UInt8) (h : encodeSd1 d s c = .ok bytes) :
    decodeFrame bytes = .ok (.sd1 (UInt8.ofNat d) (UInt8.ofNat s) (UInt8.ofNat c)) := by
  unfold encodeSd1 at h
  split at h
  · simp at h
  split at h
  · simp at h
  simp only [Except.ok.injEq] at h
  subst h
  exact decodeFrame_frameBytes _ trivial

theorem decodeFrame_encodeSd2 (d s c : Nat) (p bytes : List UInt8) (h : encodeSd2 d s c p = .ok bytes) :
    decodeFrame bytes = .ok (.sd2 (UInt8.ofNat d) (UInt8.ofNat s) (UInt8.ofNat c) p) ∧ bytes.length = p.length + 9 := by
  unfold encodeSd2 at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i hp
  simp only [Except.ok.injEq] at h
  subst h
  refine ⟨decodeFrame_frameBytes _ (by show p.length + 3 < 256; omega), ?_⟩
  simp [frameBytes]

theorem decodeFrame_encodeSd3 (d s c : Nat) (p bytes : List UInt8) (h : encodeSd3 d s c p = .ok bytes) :
    decodeFrame bytes = .ok (.sd3 (UInt8.ofNat d) (UInt8.ofNat s) (UInt8.ofNat c) p) ∧ bytes.length = 14 := by
  unfold encodeSd3 at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i hp _
  simp only [Except.ok.injEq] at h
  subst h
  have hp' : p.length = 8 := by simpa using hp
  refine ⟨decodeFrame_frameBytes _ hp', ?_⟩
  simp [frameBytes, hp']

theorem readAfter_append (head bytes rest : List UInt8) (f : Frame) (h : decodeFrame (head ++ bytes) = .ok f) :
    readAfter head bytes.length (bytes ++ rest) = (.ok f, rest) := by
  simp [readAfter, h]

theorem readFrame_frameBytes (f : Frame) (h : f.WellFormed) (rest : List UInt8) :
    readFrame (frameBytes f ++ rest) = (.ok f, rest) := by
  have hd := decodeFrame_frameBytes f h
  cases f with
  | sc => rfl
  | sd1 d s c =>
    have := readAfter_append [0x10] [d, s, c, checksum [d, s, c], 0x16] rest _ hd
    show readFrame (0x10 :: ([d, s, c, checksum [d, s, c], 0x16] ++ rest)) = _
    simp only [readFrame]
    simp only [List.length_cons, List.length_nil] at this
    simp only [show (0x10 : UInt8) ≠ 0xE5 by decide, ↓reduceIte, this]
  | sd2 d s c p =>
    simp only [Frame.WellFormed] at h
    have hl : (UInt8.ofNat (p.length + 3)).toNat + 2 = (d :: s :: c :: p ++ [checksum (d :: s :: c :: p), 0x16]).length := by
      rw [toNat_ofNat_lt _ h]; simp
    have := readAfter_append [0x68, UInt8.ofNat (p.length + 3), UInt8.ofNat (p.length + 3), 0x68]
      (d :: s :: c :: p ++ [checksum (d :: s :: c :: p), 0x16]) rest _ hd
    rw [← hl] at this
    show readFrame (0x68 :: UInt8.ofNat (p.length + 3) :: UInt8.ofNat (p.length + 3) :: 0x68 ::
      ((d :: s :: c :: p ++ [checksum (d :: s :: c :: p), 0x16]) ++ rest)) = _
    simp only [readFrame]
    simp only [show (0x68 : UInt8) ≠ 0xE5 by decide, show (0x68 : UInt8) ≠ 0x10 by decide,
      ne_eq, not_true_eq_false, or_self, ↓reduceIte]
    exact this
  | sd3 d s c p =>
    simp only [Frame.WellFormed] at h
    have hl : (d :: s :: c :: p ++ [checksum (d :: s :: c :: p), 0x16]).length = 13 := by simp [h]
    have := readAfter_append [0xA2] (d :: s :: c :: p ++ [checksum (d :: s :: c :: p), 0x16]) rest _ hd
    rw [hl] at this
    show readFrame (0xA2 :: ((d :: s :: c :: p ++ [checksum (d :: s :: c :: p), 0x16]) ++ rest)) = _
    simp only [readFrame]
    simp only [show (0xA2 : UInt8) ≠ 0xE5 by decide, show (0xA2 : UInt8) ≠ 0x10 by decide,
      show (0xA2 : UInt8) ≠ 0x68 by decide, ↓reduceIte, this]

theorem readAfter_ok (head : List UInt8) (n : Nat) (rest rest' : List UInt8) (f : Frame)
    (h : readAfter head n rest = (.ok f, rest')) :
    ∃ bytes, rest = bytes ++ rest' ∧ decodeFrame (head ++ bytes) = .ok f := by
  unfold readAfter at h
  split at h
  · simp at h
  · refine ⟨rest.take n, ?_, ?_⟩
    · simp only [Prod.mk.injEq] at h
      rw [← h.2, List.take_append_drop]
    · simp only [Prod.mk.injEq] at h
      obtain ⟨h1, -⟩ := h
      split at h1
      · rename_i hd; simp only [Except.ok.injEq] at h1; rw [hd, h1]
      · simp at h1

/-- What the stream reader returns is a frame that was on the port, in its own bytes, and the
rest is what followed it. -/
theorem readFrame_ok (stream rest : List UInt8) (f : Frame) (h : readFrame stream = (.ok f, rest)) :
    stream = frameBytes f ++ rest ∧ f.WellFormed := by
  match stream, h with
  | [], h => simp [readFrame] at h
  | t :: more, h =>
    simp only [readFrame] at h
    by_cases h1 : t = 0xE5
    · simp only [h1, ↓reduceIte, Prod.mk.injEq, Except.ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; subst h1; exact ⟨rfl, trivial⟩
    simp only [h1, ↓reduceIte] at h
    by_cases h2 : t = 0x10
    · simp only [h2, ↓reduceIte] at h
      obtain ⟨bytes, rfl, hd⟩ := readAfter_ok _ _ _ _ _ h
      obtain ⟨hb, hw⟩ := decodeFrame_canonical _ _ hd
      subst h2; refine ⟨?_, hw⟩; rw [hb]; rfl
    simp only [h2, ↓reduceIte] at h
    by_cases h3 : t = 0x68
    · simp only [h3, ↓reduceIte] at h
      match more, h with
      | l1 :: l2 :: t2 :: more, h =>
        simp only at h
        by_cases hc : l1 ≠ l2 ∨ t2 ≠ 0x68
        · simp [hc] at h
        simp only [hc, ↓reduceIte] at h
        obtain ⟨bytes, rfl, hd⟩ := readAfter_ok _ _ _ _ _ h
        obtain ⟨hb, hw⟩ := decodeFrame_canonical _ _ hd
        subst h3; refine ⟨?_, hw⟩; rw [hb]; rfl
      | [], h => simp at h
      | [_], h => simp at h
      | [_, _], h => simp at h
    simp only [h3, ↓reduceIte] at h
    by_cases h4 : t = 0xA2
    · simp only [h4, ↓reduceIte] at h
      obtain ⟨bytes, rfl, hd⟩ := readAfter_ok _ _ _ _ _ h
      obtain ⟨hb, hw⟩ := decodeFrame_canonical _ _ hd
      subst h4; refine ⟨?_, hw⟩; rw [hb]; rfl
    simp [h4] at h

end LeanS7.Ppi
