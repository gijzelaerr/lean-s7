import LeanS7.Ppi

/-!
# The PPI exchange and S7-200 requests

How python-snap7's `PPITransport.exchange` and `PPIClient` use the frames of `LeanS7.Ppi`.

* `exchange` is `PPITransport.exchange` on a byte stream: it sends the S7 PDU in an SD2 frame
  with control byte 0x6C, reads the SC acknowledgement (sending the request again after a read
  error, up to `retries` times), then polls with SD1 frames whose control byte starts at 0x5C
  and toggles to 0x7C and back after every SC, for at most `2 * retries` reads. A frame that is
  not a frame is skipped; an SD2 frame from the station to this master ends the exchange with
  its payload; anything else is an error. It returns every frame written, the outcome and the
  bytes left on the port.
* `readRequest` and `writeRequest` are the S7 PDUs `PPIClient.read_area` and `write_area` send:
  the area mapping of `_area_spec` (V is DB 1, AI and AQ are words, C and T are the S7-200
  counter and timer word lengths 0x1E and 0x1F), the start checks of `_validate_start` and
  `check_address_range`, the PDU-size checks, and `build_read_request` / `build_write_request`.

Proved: an exchange answered at once sends the request and one poll and returns the reply's
payload (`exchange_answered`); a payload `exchange` returns came in an SD2 frame from the
station to this master, in exactly its own bytes (`exchange_ok_reply`); it writes at most
`3 * retries + 1` frames, every one the request or a poll of the station with control 0x5C or
0x7C (`exchange_writes`); every read or write request the client builds for a PDU length of at
most 246 fits an SD2 frame (`readRequest_fits`, `writeRequest_fits`), and the reply a read asks
for fits the PDU (`readRequest_reply_fits`).
-/

namespace LeanS7.Ppi

/-- The exceptions `exchange` raises: `S7ConnectionError`, `S7ProtocolError`, or the
`ValueError` of `encode_sd2` for a PDU too long for one frame. -/
inductive ExchangeError where
  | connection
  | protocol
  | value
  deriving DecidableEq, Repr

/-- The configured stations and retries of a `PPITransport`. -/
structure Link where
  station : Nat
  localStation : Nat
  retries : Nat

def pollBytes (link : Link) (control : UInt8) : List UInt8 :=
  frameBytes (.sd1 (UInt8.ofNat link.station) (UInt8.ofNat link.localStation) control)

def toggle (control : UInt8) : UInt8 := if control = 0x5C then 0x7C else 0x5C

def readErrorOf : ReadError → ExchangeError
  | .timeout => .connection
  | .protocol => .protocol

/-- The acknowledgement loop: write the request, read one frame, up to `n` times. -/
def ackPhase (request : List UInt8) : Nat → List UInt8 → List (List UInt8) × Except ExchangeError Unit × List UInt8
  | 0, s => ([], .ok (), s)
  | n + 1, s =>
    match readFrame s with
    | (.error e, s') =>
      if n = 0 then ([request], .error (readErrorOf e), s')
      else let (w, r, s'') := ackPhase request n s'; (request :: w, r, s'')
    | (.ok .sc, s') => ([request], .ok (), s')
    | (.ok _, s') => ([request], .error .protocol, s')

/-- The polling loop, at most `n` more reads with the current poll control byte `control`. -/
def pollPhase (link : Link) (control : UInt8) : Nat → List UInt8 →
    List (List UInt8) × Except ExchangeError (List UInt8) × List UInt8
  | 0, s => ([], .error .connection, s)
  | n + 1, s =>
    match readFrame s with
    | (.error .protocol, s') => pollPhase link control n s'
    | (.error .timeout, s') => ([], .error .connection, s')
    | (.ok .sc, s') =>
      let (w, r, s'') := pollPhase link (toggle control) n s'
      (pollBytes link (toggle control) :: w, r, s'')
    | (.ok (.sd2 d src _ p), s') =>
      if d.toNat = link.localStation ∧ src.toNat = link.station then ([], .ok p, s')
      else ([], .error .protocol, s')
    | (.ok _, s') => ([], .error .protocol, s')

/-- `PPITransport.exchange` of `pdu` on the byte stream `s`. -/
def exchange (link : Link) (pdu s : List UInt8) :
    List (List UInt8) × Except ExchangeError (List UInt8) × List UInt8 :=
  match encodeSd2 link.station link.localStation 0x6C pdu with
  | .error _ => ([], .error .value, s)
  | .ok request =>
    let (w1, r1, s1) := ackPhase request link.retries s
    match r1 with
    | .error e => (w1, .error e, s1)
    | .ok () =>
      let (w2, r2, s2) := pollPhase link 0x5C (2 * link.retries) s1
      (w1 ++ pollBytes link 0x5C :: w2, r2, s2)

/-! ## S7-200 areas and requests -/

/-- `PPIArea`. -/
inductive Area where
  | s | sm | ai | aq | i | q | m | v | c | t
  deriving DecidableEq, Repr

/-- `_area_spec`: the wire area, DB number and word length. -/
def areaSpec : Area → UInt8 × Nat × UInt8
  | .v => (0x84, 1, 0x02)
  | .ai => (0x06, 0, 0x04)
  | .aq => (0x07, 0, 0x04)
  | .c => (0x1E, 0, 0x1E)
  | .t => (0x1F, 0, 0x1F)
  | .s => (0x03, 0, 0x02)
  | .sm => (0x05, 0, 0x02)
  | .i => (0x81, 0, 0x02)
  | .q => (0x82, 0, 0x02)
  | .m => (0x83, 0, 0x02)

/-- Counters and timers are addressed by element, everything else by byte. -/
def elementAddressed (wordLen : UInt8) : Bool := wordLen = 0x1E || wordLen = 0x1F

def itemSize (wordLen : UInt8) : Nat := if wordLen = 0x02 then 1 else 2

/-- `_validate_start` and `check_address_range` together: the range fits the 24-bit address. -/
def startFits (start count : Nat) (wordLen : UInt8) : Bool :=
  if elementAddressed wordLen then start + count - 1 ≤ 0xFFFFFF
  else start ≤ 0x1FFFFF && start + count * itemSize wordLen - 1 ≤ 0x1FFFFF

def be16 (n : Nat) : List UInt8 := [UInt8.ofNat (n / 256), UInt8.ofNat (n % 256)]

/-- The item specification after `0x12`: `encode_address` without its first byte. -/
def addressSpec (area : Area) (start count : Nat) : List UInt8 :=
  let code := (areaSpec area).1
  let db := (areaSpec area).2.1
  let wordLen := (areaSpec area).2.2
  let address := if elementAddressed wordLen then start else start * 8
  [0x0A, 0x10, wordLen] ++ be16 count ++ be16 db ++
    [code, UInt8.ofNat (address / 65536), UInt8.ofNat (address / 256), UInt8.ofNat address]

/-- `PPIClient.read_area`'s request for `count` items, with PDU reference `ref`. -/
def readRequest (ref : Nat) (area : Area) (start count pdu : Nat) : Except String (List UInt8) :=
  let wordLen := (areaSpec area).2.2
  if count < 1 then .error "count must be at least 1"
  else if count * itemSize wordLen + 18 > pdu then .error "PPI read exceeds the negotiated PDU size"
  else if !startFits start count wordLen then .error "start out of range"
  else .ok ([0x32, 0x01, 0x00, 0x00] ++ be16 ref ++ [0x00, 0x0E, 0x00, 0x00] ++
    [0x04, 0x01, 0x12] ++ addressSpec area start count)

/-- `PPIClient.write_area`'s request writing `data`, with PDU reference `ref`. -/
def writeRequest (ref : Nat) (area : Area) (start : Nat) (data : List UInt8) (pdu : Nat) :
    Except String (List UInt8) :=
  let wordLen := (areaSpec area).2.2
  let size := itemSize wordLen
  if data.length = 0 ∨ data.length % size ≠ 0 then .error "data length must be a non-zero multiple of the item size"
  else if data.length + 35 > pdu then .error "PPI write exceeds the negotiated PDU size"
  else if !startFits start (data.length / size) wordLen then .error "start out of range"
  else .ok ([0x32, 0x01, 0x00, 0x00] ++ be16 ref ++ [0x00, 0x0E] ++ be16 (4 + data.length) ++
    [0x05, 0x01, 0x12] ++ addressSpec area start (data.length / size) ++
    [0x00, 0x04] ++ be16 (data.length * 8) ++ data)

/-! ## Proofs -/

theorem addressSpec_length (area : Area) (start count : Nat) : (addressSpec area start count).length = 11 := by
  cases area <;> rfl

theorem readRequest_length (ref : Nat) (area : Area) (start count pdu : Nat) (bytes : List UInt8)
    (h : readRequest ref area start count pdu = .ok bytes) : bytes.length = 24 := by
  unfold readRequest at h; dsimp only at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  simp only [Except.ok.injEq] at h
  subst h
  simp [addressSpec_length, be16]

/-- A read request always fits an SD2 frame. -/
theorem readRequest_fits (ref : Nat) (area : Area) (start count pdu : Nat) (bytes : List UInt8)
    (h : readRequest ref area start count pdu = .ok bytes) : bytes.length + 3 ≤ 249 := by
  rw [readRequest_length _ _ _ _ _ _ h]; omega

/-- The reply to an accepted read (12-byte header, 2 parameter bytes, 4-byte data header and the
data) fits the PDU. -/
theorem readRequest_reply_fits (ref : Nat) (area : Area) (start count pdu : Nat) (bytes : List UInt8)
    (h : readRequest ref area start count pdu = .ok bytes) :
    12 + 2 + 4 + count * itemSize (areaSpec area).2.2 ≤ pdu := by
  unfold readRequest at h; dsimp only at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i h2
  omega

theorem writeRequest_length (ref : Nat) (area : Area) (start : Nat) (data : List UInt8) (pdu : Nat)
    (bytes : List UInt8) (h : writeRequest ref area start data pdu = .ok bytes) :
    bytes.length = 28 + data.length ∧ data.length + 35 ≤ pdu := by
  unfold writeRequest at h; dsimp only at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i h2
  split at h
  · simp at h
  simp only [Except.ok.injEq] at h
  subst h
  constructor
  · simp [addressSpec_length, be16]; omega
  · omega

/-- A write request for a PDU length of at most 246 (what `PPIClient.connect` negotiates) fits
an SD2 frame. -/
theorem writeRequest_fits (ref : Nat) (area : Area) (start : Nat) (data : List UInt8) (pdu : Nat)
    (hpdu : pdu ≤ 246) (bytes : List UInt8) (h : writeRequest ref area start data pdu = .ok bytes) :
    bytes.length + 3 ≤ 249 := by
  obtain ⟨h1, h2⟩ := writeRequest_length _ _ _ _ _ _ h
  omega

theorem encodeSd2_ok (d s : Nat) (c : Nat) (p : List UInt8) (hd : d ≤ 126) (hs : s ≤ 126) (hc : c < 256)
    (hp : p.length + 3 ≤ 249) :
    encodeSd2 d s c p = .ok (frameBytes (.sd2 (UInt8.ofNat d) (UInt8.ofNat s) (UInt8.ofNat c) p)) := by
  unfold encodeSd2 validStation
  have h1 : ¬ (c ≥ 256) := by omega
  have h2 : ¬ (p.length + 3 > 249) := by omega
  simp [hd, hs, h1, h2]

theorem toNat_ofNat_small (n : Nat) (h : n ≤ 126) : (UInt8.ofNat n).toNat = n :=
  toNat_ofNat_lt n (by omega)

/-- An exchange the station answers at once: the request is acknowledged with SC and the first
poll gets the reply. -/
theorem exchange_answered (link : Link) (pdu payload rest : List UInt8) (c : UInt8)
    (hd : link.station ≤ 126) (hs : link.localStation ≤ 126) (hr : 1 ≤ link.retries)
    (hpdu : pdu.length + 3 ≤ 249) (hp : payload.length + 3 < 256) :
    exchange link pdu (0xE5 :: frameBytes (.sd2 (UInt8.ofNat link.localStation) (UInt8.ofNat link.station) c payload) ++ rest) =
      ([frameBytes (.sd2 (UInt8.ofNat link.station) (UInt8.ofNat link.localStation) 0x6C pdu), pollBytes link 0x5C],
        .ok payload, rest) := by
  unfold exchange
  rw [encodeSd2_ok _ _ _ _ hd hs (by decide) hpdu]
  obtain ⟨n, hn⟩ : ∃ n, link.retries = n + 1 := ⟨link.retries - 1, by omega⟩
  have hm : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
  simp only [hn, ackPhase, readFrame, ↓reduceIte, List.cons_append]
  rw [hm, pollPhase]
  have hw : Frame.WellFormed (.sd2 (UInt8.ofNat link.localStation) (UInt8.ofNat link.station) c payload) := hp
  rw [readFrame_frameBytes _ hw]
  simp [toNat_ofNat_small _ hd, toNat_ofNat_small _ hs]

theorem readAfter_suffix (head : List UInt8) (n : Nat) (s : List UInt8) :
    ∃ pre, s = pre ++ (readAfter head n s).2 := by
  unfold readAfter
  split
  · exact ⟨s, by simp⟩
  · exact ⟨s.take n, by simp⟩

/-- The stream reader only ever takes bytes from the front of the stream. -/
theorem readFrame_suffix (s : List UInt8) : ∃ pre, s = pre ++ (readFrame s).2 := by
  match s with
  | [] => exact ⟨[], rfl⟩
  | t :: rest =>
    simp only [readFrame]
    split
    · exact ⟨[t], rfl⟩
    split
    · obtain ⟨pre, h⟩ := readAfter_suffix [t] 5 rest
      exact ⟨t :: pre, by rw [List.cons_append, ← h]⟩
    split
    · match rest with
      | l1 :: l2 :: t2 :: more =>
        simp only
        split
        · exact ⟨[t, l1, l2, t2], rfl⟩
        · obtain ⟨pre, h⟩ := readAfter_suffix [t, l1, l2, t2] (l1.toNat + 2) more
          exact ⟨t :: l1 :: l2 :: t2 :: pre, by simp only [List.cons_append]; rw [← h]⟩
      | [] => exact ⟨[t], rfl⟩
      | [a] => exact ⟨[t, a], rfl⟩
      | [a, b] => exact ⟨[t, a, b], rfl⟩
    split
    · obtain ⟨pre, h⟩ := readAfter_suffix [t] 13 rest
      exact ⟨t :: pre, by rw [List.cons_append, ← h]⟩
    · exact ⟨[t], rfl⟩

theorem pollPhase_ok (link : Link) (control : UInt8) (n : Nat) (s s' : List UInt8) (w : List (List UInt8))
    (p : List UInt8) (h : pollPhase link control n s = (w, .ok p, s')) :
    ∃ pre c, s = pre ++ frameBytes (.sd2 (UInt8.ofNat link.localStation) (UInt8.ofNat link.station) c p) ++ s' ∧
      p.length + 3 < 256 := by
  induction n generalizing control s w with
  | zero => simp [pollPhase] at h
  | succ n ih =>
    simp only [pollPhase] at h
    cases hr : readFrame s with
    | mk r s1 =>
      rw [hr] at h
      cases r with
      | error e =>
        cases e with
        | protocol =>
          simp only at h
          obtain ⟨pre, c, hs1, hl⟩ := ih _ _ _ h
          obtain ⟨pre0, h0⟩ := readFrame_suffix s
          rw [hr] at h0
          exact ⟨pre0 ++ pre, c, by rw [h0, hs1]; simp, hl⟩
        | timeout => simp at h
      | ok f =>
        cases f with
        | sc =>
          simp only at h
          cases hp : pollPhase link (toggle control) n s1 with
          | mk w' rs =>
            obtain ⟨r', s2⟩ := rs
            rw [hp] at h
            simp only [Prod.mk.injEq] at h
            obtain ⟨-, rfl, rfl⟩ := h
            obtain ⟨pre, c, hs1, hl⟩ := ih _ _ _ hp
            obtain ⟨pre0, h0⟩ := readFrame_suffix s
            rw [hr] at h0
            exact ⟨pre0 ++ pre, c, by rw [h0, hs1]; simp, hl⟩
        | sd2 d src c q =>
          simp only at h
          split at h
          · rename_i hds
            simp only [Prod.mk.injEq, Except.ok.injEq] at h
            obtain ⟨-, rfl, rfl⟩ := h
            obtain ⟨hs, hw⟩ := readFrame_ok _ _ _ hr
            refine ⟨[], c, ?_, hw⟩
            rw [hs]
            have h1 : UInt8.ofNat link.localStation = d := by rw [← hds.1]; exact UInt8.ofNat_toNat
            have h2 : UInt8.ofNat link.station = src := by rw [← hds.2]; exact UInt8.ofNat_toNat
            rw [h1, h2]; rfl
          · simp at h
        | sd1 => simp at h
        | sd3 => simp at h

theorem ackPhase_spec (request : List UInt8) : ∀ (n : Nat) (s : List UInt8),
    (∃ pre, s = pre ++ (ackPhase request n s).2.2) ∧ (ackPhase request n s).1.length ≤ n ∧
      ∀ x ∈ (ackPhase request n s).1, x = request
  | 0, s => ⟨⟨[], rfl⟩, by simp [ackPhase], by simp [ackPhase]⟩
  | n + 1, s => by
    obtain ⟨pre0, h0⟩ := readFrame_suffix s
    cases hr : readFrame s with
    | mk r s1 =>
      rw [hr] at h0
      simp only at h0
      cases r with
      | error e =>
        by_cases hn : n = 0
        · subst hn; simp only [ackPhase, hr, ↓reduceIte]
          exact ⟨⟨pre0, h0⟩, by simp, by simp⟩
        · obtain ⟨⟨pre, hp⟩, hl, hw⟩ := ackPhase_spec request n s1
          simp only [ackPhase, hr, hn, ↓reduceIte]
          refine ⟨⟨pre0 ++ pre, by rw [h0, List.append_assoc, ← hp]⟩, by simp; omega, ?_⟩
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · rfl
          · exact hw x hx
      | ok f =>
        cases f <;> simp only [ackPhase, hr] <;> exact ⟨⟨pre0, h0⟩, by simp, by simp⟩

theorem toggle_cases (c : UInt8) : toggle c = 0x5C ∨ toggle c = 0x7C := by
  unfold toggle; split <;> simp

theorem pollPhase_spec (link : Link) : ∀ (n : Nat) (control : UInt8) (s : List UInt8),
    (∃ pre, s = pre ++ (pollPhase link control n s).2.2) ∧ (pollPhase link control n s).1.length ≤ n ∧
      ∀ x ∈ (pollPhase link control n s).1, x = pollBytes link 0x5C ∨ x = pollBytes link 0x7C
  | 0, _, s => ⟨⟨[], rfl⟩, by simp [pollPhase], by simp [pollPhase]⟩
  | n + 1, control, s => by
    obtain ⟨pre0, h0⟩ := readFrame_suffix s
    cases hr : readFrame s with
    | mk r s1 =>
      rw [hr] at h0
      simp only at h0
      cases r with
      | error e =>
        cases e with
        | protocol =>
          obtain ⟨⟨pre, hp⟩, hl, hw⟩ := pollPhase_spec link n control s1
          simp only [pollPhase, hr]
          exact ⟨⟨pre0 ++ pre, by rw [h0, List.append_assoc, ← hp]⟩, by omega, hw⟩
        | timeout =>
          simp only [pollPhase, hr]
          exact ⟨⟨pre0, h0⟩, by simp, by simp⟩
      | ok f =>
        cases f with
        | sc =>
          obtain ⟨⟨pre, hp⟩, hl, hw⟩ := pollPhase_spec link n (toggle control) s1
          simp only [pollPhase, hr]
          refine ⟨⟨pre0 ++ pre, by rw [h0, List.append_assoc, ← hp]⟩, by simp; omega, ?_⟩
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · rcases toggle_cases control with h | h <;> rw [h] <;> simp
          · exact hw x hx
        | sd2 d src c p =>
          simp only [pollPhase, hr]
          split <;> exact ⟨⟨pre0, h0⟩, by simp, by simp⟩
        | sd1 => simp only [pollPhase, hr]; exact ⟨⟨pre0, h0⟩, by simp, by simp⟩
        | sd3 => simp only [pollPhase, hr]; exact ⟨⟨pre0, h0⟩, by simp, by simp⟩

/-- A payload `exchange` returns came in an SD2 frame from the station to this master, in exactly
its own bytes, after the bytes the exchange skipped. -/
theorem exchange_ok_reply (link : Link) (pdu s s' : List UInt8) (w : List (List UInt8)) (p : List UInt8)
    (h : exchange link pdu s = (w, .ok p, s')) :
    ∃ pre c, s = pre ++ frameBytes (.sd2 (UInt8.ofNat link.localStation) (UInt8.ofNat link.station) c p) ++ s' ∧
      p.length + 3 < 256 := by
  unfold exchange at h
  split at h
  · simp at h
  rename_i request _
  cases ha : ackPhase request link.retries s with
  | mk w1 rs =>
    obtain ⟨r1, s1⟩ := rs
    rw [ha] at h
    obtain ⟨⟨pre1, h1⟩, -, -⟩ := ackPhase_spec request link.retries s
    rw [ha] at h1
    simp only at h h1
    cases r1 with
    | error e => simp at h
    | ok u =>
      simp only at h
      cases hp : pollPhase link 0x5C (2 * link.retries) s1 with
      | mk w2 rs2 =>
        obtain ⟨r2, s2⟩ := rs2
        rw [hp] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        obtain ⟨pre, c, hs, hl⟩ := pollPhase_ok _ _ _ _ _ _ _ hp
        exact ⟨pre1 ++ pre, c, by rw [h1, hs]; simp, hl⟩

/-- `exchange` writes at most `3 * retries + 1` frames: the request, sent again after each read
error while waiting for its acknowledgement, and SD1 polls of the station with control 0x5C or
0x7C. -/
theorem exchange_writes (link : Link) (pdu s : List UInt8) :
    (exchange link pdu s).1.length ≤ 3 * link.retries + 1 ∧
      ∀ x ∈ (exchange link pdu s).1,
        x = frameBytes (.sd2 (UInt8.ofNat link.station) (UInt8.ofNat link.localStation) 0x6C pdu) ∨
          x = pollBytes link 0x5C ∨ x = pollBytes link 0x7C := by
  unfold exchange
  split
  · simp
  rename_i request hreq
  have hrq : request = frameBytes (.sd2 (UInt8.ofNat link.station) (UInt8.ofNat link.localStation) 0x6C pdu) := by
    unfold encodeSd2 at hreq
    split at hreq
    · simp at hreq
    split at hreq
    · simp at hreq
    split at hreq
    · simp at hreq
    simp only [Except.ok.injEq] at hreq
    rw [← hreq]; rfl
  obtain ⟨-, ha1, ha2⟩ := ackPhase_spec request link.retries s
  cases ha : ackPhase request link.retries s with
  | mk w1 rs =>
    obtain ⟨r1, s1⟩ := rs
    rw [ha] at ha1 ha2
    simp only at ha1 ha2 ⊢
    cases r1 with
    | error e =>
      simp only
      refine ⟨by omega, fun x hx => Or.inl (hrq ▸ ha2 x hx)⟩
    | ok u =>
      simp only
      obtain ⟨-, hp1, hp2⟩ := pollPhase_spec link (2 * link.retries) 0x5C s1
      refine ⟨by simp; omega, ?_⟩
      intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact Or.inl (hrq ▸ ha2 x hx)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (hp2 x hx)

end LeanS7.Ppi
