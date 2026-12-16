import LeanS7.Server

/-!
# The server's ISO connection

python-snap7's server runs each client in `Server._handle_client` over a `ServerISOConnection`:
`accept_connection` reads one TPKT frame holding a COTP connection request and answers with a
connection confirmation; then, until the client goes away, `receive_data` reassembles one S7 PDU
from COTP data frames, `_process_request` answers it, and `send_data` sends each answer in one
data frame. This module models that on the bytes the client sends (`session`), so a whole TCP
conversation can be compared with python-snap7's.

* `parseCr` is `_parse_cotp_cr`: only the TPDU type (0xE0) is checked; the client's source
  reference is kept, a TPDU size parameter is taken when it is one byte from 7 to 13, the calling
  and called TSAPs are kept (the last of each wins), and a parameter that runs past the end stops
  the walk without an error.
* `ccBytes` is `_build_cotp_cc`: TPDU size, then the TSAPs as received; a confirmation whose
  length indicator would not fit one byte makes `struct.pack` raise and the connection close.
* `receive` is `receive_data`: TPKT version 3, at least three COTP bytes, data frames only (a
  disconnect request is answered with a disconnect confirmation, anything else closes), fragments
  joined until the EOT bit, at most 1 MiB in all. The COTP length indicator is not checked.
* `send` is `send_data`: every answer goes in one data frame, whatever TPDU size was negotiated.

The end of the stream is the client closing the connection; the receive deadline is not modelled.

Proved: a PDU sent in data frames is received whole, however it is split
(`receive_fragments`); a connection request with a reference and both TSAPs is read as exactly
those (`parseCr_tsaps`); and every confirmation is well formed and carries the client's
reference and TSAPs (`accept_cc`).
-/

namespace LeanS7.Server

open LeanS7.Partner (be16 val16)

/-- What `_parse_cotp_cr` keeps of a connection request. -/
structure Iso where
  dstRef : Nat
  tpduSize : UInt8 := 0x0A
  calling : Option (List UInt8) := none
  called : Option (List UInt8) := none
  deriving DecidableEq, Repr

/-- The parameter walk of `_parse_cotp_cr`. -/
def crParams : Nat → List UInt8 → Iso → Iso
  | 0, _, iso => iso
  | fuel + 1, code :: len :: rest, iso =>
    if rest.length < len.toNat then iso else
    let value := rest.take len.toNat
    let iso :=
      if code = 0xC0 then
        (match value with | [e] => if 7 ≤ e ∧ e ≤ 13 then { iso with tpduSize := e } else iso | _ => iso)
      else if code = 0xC1 then { iso with calling := some value }
      else if code = 0xC2 then { iso with called := some value }
      else iso
    crParams fuel (rest.drop len.toNat) iso
  | _ + 1, _, iso => iso

/-- `_parse_cotp_cr`. -/
def parseCr (payload : List UInt8) : Option Iso :=
  match payload with
  | _ :: t :: _ :: _ :: s1 :: s2 :: _ :: params =>
    if t ≠ 0xE0 then none else some (crParams params.length params ⟨val16 s1 s2, 0x0A, none, none⟩)
  | _ => none

def tpkt (payload : List UInt8) : List UInt8 := [3, 0] ++ be16 (payload.length + 4) ++ payload

def tsapParam (code : UInt8) : Option (List UInt8) → List UInt8
  | none => []
  | some v => [code, UInt8.ofNat v.length] ++ v

/-- The variable part of the confirmation: TPDU size, then the TSAPs as received. -/
def ccParams (iso : Iso) : List UInt8 :=
  [0xC0, 1, iso.tpduSize] ++ tsapParam 0xC1 iso.calling ++ tsapParam 0xC2 iso.called

/-- `_build_cotp_cc` in a TPKT frame; `none` where `struct.pack` raises. -/
def ccBytes (iso : Iso) : Option (List UInt8) :=
  if 6 + (ccParams iso).length > 255 then none
  else some (tpkt ([UInt8.ofNat (6 + (ccParams iso).length), 0xD0] ++ be16 iso.dstRef ++ be16 1 ++ [0] ++ ccParams iso))

/-- `_build_cotp_dc` in a TPKT frame. -/
def dcBytes (iso : Iso) : List UInt8 := tpkt ([5, 0xC0] ++ be16 iso.dstRef ++ be16 1)

/-- One TPKT frame from the stream: `none` at the end of the stream; `.error ()` for a frame the
server refuses. -/
def readFrame (stream : List UInt8) : Option (Except Unit (List UInt8 × List UInt8)) :=
  match stream with
  | v :: _ :: l1 :: l2 :: rest =>
    if v ≠ 3 then some (.error ())
    else if val16 l1 l2 < 4 then some (.error ())
    else if rest.length < val16 l1 l2 - 4 then none
    else some (.ok (rest.take (val16 l1 l2 - 4), rest.drop (val16 l1 l2 - 4)))
  | _ => none

/-- `accept_connection`: the confirmation to send and the connection, or nothing (the server
closes the connection). -/
def accept (stream : List UInt8) : Option (List UInt8 × Iso × List UInt8) :=
  match readFrame stream with
  | some (.ok (payload, rest)) =>
    match parseCr payload with
    | none => none
    | some iso => (ccBytes iso).map fun cc => (cc, iso, rest)
  | _ => none

def maxReassembled : Nat := 1024 * 1024

/-- One frame as `receive_data` reads it: the COTP type, the EOT byte, the fragment and the rest
of the stream; `.error ()` where the server stops reading (a broken frame or the end of the stream). -/
def dtStep (stream : List UInt8) : Except Unit (UInt8 × UInt8 × List UInt8 × List UInt8) :=
  match stream with
  | v :: _ :: l1 :: l2 :: rest =>
    if v ≠ 3 ∨ val16 l1 l2 ≤ 4 ∨ rest.length < val16 l1 l2 - 4 then .error () else
    match rest.take (val16 l1 l2 - 4) with
    | _ :: t :: eot :: fragment => .ok (t, eot, fragment, rest.drop (val16 l1 l2 - 4))
    | _ => .error ()
  | _ => .error ()

/-- `receive_data`: the reassembled PDU and the rest of the stream, or the bytes sent before
the connection closes (a disconnect confirmation, or nothing). -/
def receive (iso : Iso) : Nat → List UInt8 → List UInt8 → Except (List UInt8) (List UInt8 × List UInt8)
  | 0, _, _ => .error []
  | fuel + 1, acc, stream =>
    match dtStep stream with
    | .error () => .error []
    | .ok (t, eot, fragment, rest) =>
      if t = 0x80 then .error (dcBytes iso)
      else if t ≠ 0xF0 then .error []
      else if acc.length + fragment.length > maxReassembled then .error []
      else if eot &&& 0x80 ≠ 0 then .ok (acc ++ fragment, rest)
      else receive iso fuel (acc ++ fragment) rest

/-- `send_data`: one data frame; `none` where the TPKT length does not fit 16 bits. -/
def send (data : List UInt8) : Option (List UInt8) :=
  if data.length + 7 > 65535 then none else some (tpkt ([2, 0xF0, 0x80] ++ data))

/-- Send frames in turn, stopping at the first that cannot be sent. -/
def sendAll : List (List UInt8) → List UInt8 × Bool
  | [] => ([], true)
  | f :: fs =>
    match send f with
    | none => ([], false)
    | some b => let (rest, ok) := sendAll fs; (b ++ rest, ok)

/-- The loop of `_handle_client` after the connection is set up. -/
def loop (now : Clock) (iso : Iso) : Nat → State → List UInt8 → List UInt8 × State
  | 0, s, _ => ([], s)
  | fuel + 1, s, stream =>
    match receive iso (stream.length + 1) [] stream with
    | .error out => (out, s)
    | .ok (pdu, rest) =>
      let (frames, s') := serve now s pdu
      let (out, ok) := sendAll frames
      if ok then let (more, s'') := loop now iso fuel s' rest; (out ++ more, s'') else (out, s')

/-- `_handle_client` on the bytes one client sends: what the server sends back and the state
after; the client's upload and download end with the connection. -/
def session (now : Clock) (s : State) (stream : List UInt8) : List UInt8 × State :=
  let (out, s') := match accept stream with
    | none => ([], s)
    | some (cc, iso, rest) => let (more, s') := loop now iso (rest.length + 1) s rest; (cc ++ more, s')
  (out, { s' with upload := none, download := none })

/-! ## Proofs -/

/-- One data frame carrying `fragment`, with the EOT bit set when `last`. -/
def dtFrame (fragment : List UInt8) (last : Bool) : List UInt8 :=
  tpkt ([2, 0xF0, if last then 0x80 else 0x00] ++ fragment)

theorem dtStep_tpkt (t eot : UInt8) (fragment rest : List UInt8) (h : fragment.length + 7 < 65536) :
    dtStep (tpkt ([2, t, eot] ++ fragment) ++ rest) = .ok (t, eot, fragment, rest) := by
  have hn : (fragment.length + 7) / 256 < 256 := by omega
  have hv : val16 (UInt8.ofNat ((fragment.length + 7) / 256)) (UInt8.ofNat ((fragment.length + 7) % 256)) =
      fragment.length + 7 := by
    simp only [val16, Logo.toNat_ofNat_lt _ hn, Logo.toNat_ofNat_lt _ (Nat.mod_lt _ (by omega))]
    omega
  simp only [tpkt, be16, List.length_append, List.length_cons, List.cons_append, List.nil_append]
  unfold dtStep
  have e : 0 + 1 + 1 + 1 + fragment.length + 4 = fragment.length + 7 := by omega
  simp only [List.length_nil, e, hv]
  have h1 : ¬ ((3 : UInt8) ≠ 3 ∨ fragment.length + 7 ≤ 4 ∨ (2 :: t :: eot :: (fragment ++ rest)).length < fragment.length + 7 - 4) := by
    simp; try omega
  split
  · rename_i hc; exact absurd hc h1
  have h2 : fragment.length + 7 - 4 = (2 :: t :: eot :: fragment).length := by simp
  rw [h2, show 2 :: t :: eot :: (fragment ++ rest) = (2 :: t :: eot :: fragment) ++ rest by simp,
    List.take_left, List.drop_left]

/-- A PDU split over data frames is received whole: the fragments before the last one have the
EOT bit clear, the last has it set. -/
theorem receive_fragments (iso : Iso) (fuel : Nat) (acc : List UInt8) (fragments : List (List UInt8))
    (last rest : List UInt8) (hfuel : fragments.length < fuel)
    (hsize : ∀ f ∈ last :: fragments, f.length + 7 < 65536)
    (htotal : acc.length + (fragments.map List.length).sum + last.length ≤ maxReassembled) :
    receive iso fuel acc ((fragments.map fun f => dtFrame f false).flatten ++ dtFrame last true ++ rest) =
      .ok (acc ++ fragments.flatten ++ last, rest) := by
  induction fragments generalizing fuel acc with
  | nil =>
    cases fuel with
    | zero => simp at hfuel
    | succ fuel =>
      simp only [List.map_nil, List.flatten_nil, List.nil_append, List.append_nil, dtFrame, ↓reduceIte]
      unfold receive
      rw [dtStep_tpkt _ _ _ _ (hsize last (by simp))]
      simp only [List.map_nil, List.sum_nil, Nat.add_zero] at htotal
      simp (config := { decide := true }) [Nat.not_lt.mpr htotal]
  | cons f fs ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ fuel =>
      have hrest := ih fuel (acc ++ f) (by simp only [List.length_cons] at hfuel; omega)
        (fun g hg => hsize g (by
          rcases List.mem_cons.mp hg with rfl | hm
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
        (by simp only [List.map_cons, List.sum_cons, List.length_append] at htotal ⊢; omega)
      simp only [List.map_cons, List.flatten_cons, List.append_assoc] at hrest ⊢
      unfold receive
      simp only [dtFrame, Bool.false_eq_true, ↓reduceIte]
      rw [dtStep_tpkt _ _ _ _ (hsize f (by simp))]
      have hf : ¬ acc.length + f.length > maxReassembled := by simp at htotal; omega
      simp (config := { decide := true }) only [hf, ↓reduceIte]
      simpa [dtFrame, List.append_assoc] using hrest

/-- A connection request is confirmed with a well-formed confirmation: its length indicator
counts the bytes after it, and it carries the client's reference, the server's reference 1 and
the TSAPs the client sent. -/
theorem accept_cc (stream cc rest : List UInt8) (iso : Iso) (h : accept stream = some (cc, iso, rest)) :
    ∃ payload, cc = tpkt payload ∧ payload.length ≤ 256 ∧
      payload = [UInt8.ofNat (payload.length - 1), 0xD0] ++ be16 iso.dstRef ++ be16 1 ++ [0] ++ ccParams iso := by
  unfold accept at h
  split at h
  · split at h
    · cases h
    · rename_i iso' _
      cases hc : ccBytes iso' with
      | none => simp [hc] at h
      | some b =>
        simp only [hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        unfold ccBytes at hc
        split at hc
        · cases hc
        · rename_i hlen
          simp only [Option.some.injEq] at hc
          subst hc
          have hl : ([UInt8.ofNat (6 + (ccParams iso').length), 0xD0] ++ be16 iso'.dstRef ++ be16 1 ++ [0] ++
              ccParams iso').length = 7 + (ccParams iso').length := by simp [be16]; omega
          refine ⟨_, rfl, by rw [hl]; omega, ?_⟩
          rw [hl, show 7 + (ccParams iso').length - 1 = 6 + (ccParams iso').length by omega]
  · cases h

/-- A connection request with a reference and both TSAPs is read as exactly those. -/
theorem parseCr_tsaps (len d1 d2 c : UInt8) (r : Nat) (calling called : List UInt8) (hr : r < 65536)
    (ha : calling.length < 256) (hb : called.length < 256) :
    parseCr ([len, 0xE0, d1, d2] ++ be16 r ++ [c] ++ [0xC1, UInt8.ofNat calling.length] ++ calling ++
      [0xC2, UInt8.ofNat called.length] ++ called) = some ⟨r, 0x0A, some calling, some called⟩ := by
  have hv : val16 (UInt8.ofNat (r / 256)) (UInt8.ofNat (r % 256)) = r := by
    simp only [val16, Logo.toNat_ofNat_lt _ (show r / 256 < 256 by omega),
      Logo.toNat_ofNat_lt _ (Nat.mod_lt _ (show 256 > 0 by omega))]
    omega
  simp only [parseCr, be16, List.cons_append, List.nil_append, List.append_assoc]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, hv]
  generalize hn : (0xC1 :: UInt8.ofNat calling.length :: (calling ++ 0xC2 :: UInt8.ofNat called.length :: called)).length = n
  have hn2 : n = calling.length + called.length + 4 := by rw [← hn]; simp; omega
  subst hn2
  rw [show calling.length + called.length + 4 = (calling.length + called.length + 2) + 1 + 1 by omega]
  simp only [crParams, Logo.toNat_ofNat_lt _ ha, List.length_append, List.length_cons]
  have e1 : ¬ calling.length + (called.length + 1 + 1) < calling.length := by omega
  simp only [e1, ↓reduceIte, List.take_append_of_le_length (Nat.le_refl _),
    List.take_length, List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append]
  simp (config := { decide := true }) [crParams]
  rw [Nat.mod_eq_of_lt hb]
  simp only [Nat.lt_irrefl, ↓reduceIte, List.take_length, List.drop_length]
  cases calling.length + called.length + 2 <;> rfl

end LeanS7.Server
