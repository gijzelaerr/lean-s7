import LeanS7.Partner

/-!
# PROFINET DCP Identify (discovery)

python-snap7's `snap7.discovery` finds PLCs with the PROFINET Discovery and basic Configuration
Protocol (DCP): `discover` sends an Identify-All request and `identify` one addressed to a MAC
address, both through the `pnio-dcp` package, and turns each answer into a `Device` (name of
station, IP address, netmask, gateway, device family and the sender's MAC address).

* `encodeFrame` lays out a DCP frame on Ethernet: destination and source MAC address, EtherType
  0x8892, the frame ID, service ID, service type, transaction ID (xid), response delay (reserved
  in responses), the length of the data and the data blocks, then any Ethernet padding. Each
  block (`Tlv`) is option, suboption, a 16-bit length and its value, padded with one zero byte to
  an even length. `decodeFrame` is the strict reading: every length must match and pad bytes
  must be zero; the bytes after the data are kept as the padding, so nothing is dropped.
* `identifyRequest` is the request pnio-dcp sends (`DCP.identify_all` to the multicast address
  01:0e:cf:00:00:00, `DCP.identify` to one device): frame ID 0xFEFE, service Identify (5),
  type request (0), response delay 0x80 and the one block All (0xFF, 0xFF) with no value.
* `decodeIdentifyResponse` reads an Identify response strictly: frame ID 0xFEFF, service 5,
  type response (1), reserved 0, and every block starts with its two-byte BlockInfo (status).
  `responseFor` keeps only answers to this master's request (its MAC address and xid), as
  pnio-dcp does.
* `deviceOf` is the `Device` python-snap7 builds: the name of station (2, 2) and device family
  (2, 1) without trailing zero bytes and only when they are UTF-8, and the IP address, netmask
  and gateway of block (1, 2), whose value after BlockInfo must be exactly 12 bytes; a later
  block replaces an earlier one, as in pnio-dcp.

`decodeFrame_encodeFrame` reads every well-formed frame back from its bytes and
`decodeFrame_canonical` proves the converse; `decodeIdentifyResponse_responseOf` and
`deviceOf_responseOf` show that the response a device sends about itself reads back as that
device. The raw Ethernet socket is a trust boundary.
-/

namespace LeanS7.Discovery

open LeanS7.Partner (be16 be32 val16)

/-- One DCP block: option, suboption and value. -/
structure Tlv where
  opt : UInt8
  subopt : UInt8
  value : List UInt8
  deriving DecidableEq, Repr

def Tlv.WellFormed (t : Tlv) : Prop := t.value.length < 65536

def pad (n : Nat) : List UInt8 := if n % 2 = 1 then [0] else []

def tlvBytes (t : Tlv) : List UInt8 := [t.opt, t.subopt] ++ be16 t.value.length ++ t.value ++ pad t.value.length

def tlvsBytes (ts : List Tlv) : List UInt8 := ts.flatMap tlvBytes

/-- The first `n` bytes and the rest, when there are `n`. -/
def takeExact (n : Nat) (l : List UInt8) : Option (List UInt8 × List UInt8) :=
  if l.length < n then none else some (l.take n, l.drop n)

/-- One block and the bytes after it. -/
def decodeTlv : List UInt8 → Except String (Tlv × List UInt8)
  | o :: s :: l1 :: l2 :: rest =>
    let n := val16 l1 l2
    match takeExact n rest with
    | none => .error "DCP block longer than the data"
    | some (value, after) =>
      if n % 2 = 1 then
        match after with
        | p :: after' => if p = 0 then .ok (⟨o, s, value⟩, after') else .error "DCP block padding is not zero"
        | [] => .error "DCP block padding missing"
      else .ok (⟨o, s, value⟩, after)
  | _ => .error "truncated DCP block header"

def decodeTlvsF : Nat → List UInt8 → Except String (List Tlv)
  | _, [] => .ok []
  | 0, _ :: _ => .error "too many DCP blocks"
  | n + 1, bytes@(_ :: _) =>
    match decodeTlv bytes with
    | .error e => .error e
    | .ok (t, rest) =>
      match decodeTlvsF n rest with
      | .error e => .error e
      | .ok ts => .ok (t :: ts)

/-- The blocks of a DCP data section, which they must fill exactly. -/
def decodeTlvs (bytes : List UInt8) : Except String (List Tlv) := decodeTlvsF bytes.length bytes

/-- A DCP frame on Ethernet. -/
structure Frame where
  dst : List UInt8
  src : List UInt8
  frameId : Nat
  serviceId : UInt8
  serviceType : UInt8
  xid : Nat
  delay : Nat
  blocks : List Tlv
  /-- Ethernet padding after the DCP data. -/
  padding : List UInt8
  deriving DecidableEq, Repr

structure Frame.WellFormed (f : Frame) : Prop where
  dst : f.dst.length = 6
  src : f.src.length = 6
  frameId : f.frameId < 65536
  xid : f.xid < 2 ^ 32
  delay : f.delay < 65536
  blocks : ∀ t ∈ f.blocks, t.WellFormed
  length : (tlvsBytes f.blocks).length < 65536

def encodeFrame (f : Frame) : List UInt8 :=
  f.dst ++ f.src ++ [0x88, 0x92] ++ be16 f.frameId ++ [f.serviceId, f.serviceType] ++ be32 f.xid ++
    be16 f.delay ++ be16 (tlvsBytes f.blocks).length ++ tlvsBytes f.blocks ++ f.padding

def decodeFrame (bytes : List UInt8) : Except String Frame :=
  match takeExact 6 bytes with
  | none => .error "truncated Ethernet header"
  | some (dst, r1) =>
    match takeExact 6 r1 with
    | none => .error "truncated Ethernet header"
    | some (src, r2) =>
      match r2 with
      | e1 :: e2 :: f1 :: f2 :: si :: st :: x0 :: x1 :: x2 :: x3 :: d1 :: d2 :: l1 :: l2 :: rest =>
        if e1 ≠ 0x88 ∨ e2 ≠ 0x92 then .error "not a PROFINET frame"
        else
          match takeExact (val16 l1 l2) rest with
          | none => .error "DCP data longer than the frame"
          | some (data, padding) =>
            match decodeTlvs data with
            | .error e => .error e
            | .ok blocks => .ok ⟨dst, src, val16 f1 f2, si, st, val16 x0 x1 * 65536 + val16 x2 x3, val16 d1 d2,
                blocks, padding⟩
      | _ => .error "truncated DCP header"

/-! ## Identify -/

/-- The multicast address of Identify-All requests. -/
def identifyMulticast : List UInt8 := [0x01, 0x0E, 0xCF, 0x00, 0x00, 0x00]

/-- The Identify request pnio-dcp sends to `dst` (the multicast address for `identify_all`). -/
def identifyRequest (dst src : List UInt8) (xid : Nat) : Frame :=
  ⟨dst, src, 0xFEFE, 0x05, 0x00, xid, 0x80, [⟨0xFF, 0xFF, []⟩], []⟩

def encodeIdentifyRequest (dst src : List UInt8) (xid : Nat) : List UInt8 := encodeFrame (identifyRequest dst src xid)

/-- The frames that are Identify responses: frame ID, service, type and reserved field, and
every block starting with its BlockInfo. -/
def IsIdentifyResponse (f : Frame) : Prop :=
  f.frameId = 0xFEFF ∧ f.serviceId = 0x05 ∧ f.serviceType = 0x01 ∧ f.delay = 0 ∧ ∀ t ∈ f.blocks, 2 ≤ t.value.length

instance (f : Frame) : Decidable (IsIdentifyResponse f) := by unfold IsIdentifyResponse; exact inferInstance

def decodeIdentifyResponse (bytes : List UInt8) : Except String Frame :=
  match decodeFrame bytes with
  | .error e => .error e
  | .ok f => if IsIdentifyResponse f then .ok f else .error "not a DCP Identify response"

/-- An Identify response to this master's request, or `none` for a frame meant for someone else. -/
def responseFor (mac : List UInt8) (xid : Nat) (bytes : List UInt8) : Except String (Option Frame) :=
  match decodeIdentifyResponse bytes with
  | .error e => .error e
  | .ok f => .ok (if f.dst = mac ∧ f.xid = xid then some f else none)

/-! ## Devices -/

/-- python-snap7's `Device`, with the texts as their UTF-8 bytes. -/
structure Device where
  name : List UInt8
  ip : List UInt8
  mac : List UInt8
  netmask : List UInt8
  gateway : List UInt8
  family : List UInt8
  deriving DecidableEq, Repr

def stripZeros (l : List UInt8) : List UInt8 := (l.reverse.dropWhile (· = 0)).reverse

def isUtf8 (l : List UInt8) : Bool := (String.fromUTF8? (ByteArray.mk l.toArray)).isSome

def applyBlock (d : Device) (t : Tlv) : Except String Device :=
  let v := t.value.drop 2
  if t.opt = 2 ∧ t.subopt = 2 then
    if isUtf8 (stripZeros v) then .ok { d with name := stripZeros v } else .error "name of station is not UTF-8"
  else if t.opt = 1 ∧ t.subopt = 2 then
    if v.length = 12 then .ok { d with ip := v.take 4, netmask := (v.drop 4).take 4, gateway := v.drop 8 }
    else .error "IP block is not 12 bytes"
  else if t.opt = 2 ∧ t.subopt = 1 then
    if isUtf8 (stripZeros v) then .ok { d with family := stripZeros v } else .error "device family is not UTF-8"
  else .ok d

def applyBlocks (d : Device) : List Tlv → Except String Device
  | [] => .ok d
  | t :: ts => match applyBlock d t with
    | .error e => .error e
    | .ok d' => applyBlocks d' ts

/-- The `Device` python-snap7 makes of an Identify response. -/
def deviceOf (f : Frame) : Except String Device := applyBlocks ⟨[], [], f.src, [], [], []⟩ f.blocks

/-- The Identify response a device sends about itself to `dst`. -/
def responseOf (dst : List UInt8) (xid : Nat) (d : Device) : Frame :=
  ⟨dst, d.mac, 0xFEFF, 0x05, 0x01, xid, 0,
    [⟨2, 1, [0, 0] ++ d.family⟩, ⟨2, 2, [0, 0] ++ d.name⟩, ⟨1, 2, [0, 0] ++ d.ip ++ d.netmask ++ d.gateway⟩], []⟩

/-! ## Proofs -/

theorem takeExact_append (a b : List UInt8) : takeExact a.length (a ++ b) = some (a, b) := by
  simp [takeExact]

theorem takeExact_eq (n : Nat) (l a b : List UInt8) (h : takeExact n l = some (a, b)) : l = a ++ b ∧ a.length = n := by
  unfold takeExact at h
  split at h
  · simp at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by simp, ?_⟩
    simp; omega

theorem pad_cases (n : Nat) : (n % 2 = 1 ∧ pad n = [0]) ∨ (n % 2 = 0 ∧ pad n = []) := by
  unfold pad; by_cases h : n % 2 = 1
  · exact Or.inl ⟨h, by simp [h]⟩
  · exact Or.inr ⟨by omega, by simp [h]⟩

theorem decodeTlv_tlvBytes (t : Tlv) (h : t.WellFormed) (rest : List UInt8) :
    decodeTlv (tlvBytes t ++ rest) = .ok (t, rest) := by
  obtain ⟨o, s, v⟩ := t
  unfold Tlv.WellFormed at h
  simp only at h
  have hv : val16 (UInt8.ofNat (v.length / 256)) (UInt8.ofNat (v.length % 256)) = v.length := by
    rw [Partner.val16_be16_mod]; omega
  simp only [tlvBytes, be16, List.cons_append, List.nil_append, List.append_assoc, decodeTlv, hv, takeExact_append]
  rcases pad_cases v.length with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h1, h2]
  · simp [h1, h2]

theorem decodeTlv_ok (bytes rest : List UInt8) (t : Tlv) (h : decodeTlv bytes = .ok (t, rest)) :
    bytes = tlvBytes t ++ rest ∧ t.WellFormed := by
  match bytes, h with
  | o :: s :: l1 :: l2 :: more, h =>
    simp only [decodeTlv] at h
    cases ht : takeExact (val16 l1 l2) more with
    | none => rw [ht] at h; simp at h
    | some r =>
      obtain ⟨value, after⟩ := r
      rw [ht] at h
      obtain ⟨hm, hl⟩ := takeExact_eq _ _ _ _ ht
      have hlt := Partner.val16_lt l1 l2
      have hbe : be16 value.length = [l1, l2] := Partner.be16_of_val16 _ _ _ hl.symm
      simp only at h
      split at h
      · rename_i hodd
        match after, h with
        | p :: after', h =>
          simp only at h
          split at h
          · rename_i hp
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨?_, by show value.length < 65536; omega⟩
            have hpad : pad value.length = [0] := by unfold pad; rw [if_pos (by omega)]
            subst hp
            simp only [tlvBytes, hbe, hpad, hm, List.cons_append, List.nil_append, List.append_assoc]
          · simp at h
        | [], h => simp at h
      · rename_i heven
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨?_, by show value.length < 65536; omega⟩
        have hpad : pad value.length = [] := by unfold pad; rw [if_neg (by omega)]
        simp only [tlvBytes, hbe, hpad, hm, List.cons_append, List.nil_append, List.append_assoc, List.append_nil]
  | [], h => simp [decodeTlv] at h
  | [_], h => simp [decodeTlv] at h
  | [_, _], h => simp [decodeTlv] at h
  | [_, _, _], h => simp [decodeTlv] at h

theorem tlvBytes_length (t : Tlv) : 4 ≤ (tlvBytes t).length := by
  simp [tlvBytes, be16]

theorem tlvsBytes_length (ts : List Tlv) : ts.length ≤ (tlvsBytes ts).length := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have h4 := tlvBytes_length t
    simp only [tlvsBytes, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega

theorem decodeTlvsF_tlvsBytes : ∀ (ts : List Tlv) (n : Nat), (∀ t ∈ ts, t.WellFormed) → ts.length ≤ n →
    decodeTlvsF n (tlvsBytes ts) = .ok ts
  | [], n, _, _ => by cases n <;> rfl
  | t :: ts, n, hw, hl => by
    rw [List.length_cons] at hl
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h4 := tlvBytes_length t
    obtain ⟨b0, bs, hb⟩ : ∃ b0 bs, tlvBytes t ++ tlvsBytes ts = b0 :: bs := by
      cases hc : tlvBytes t ++ tlvsBytes ts with
      | nil => have := congrArg List.length hc; rw [List.length_append, List.length_nil] at this; omega
      | cons b0 bs => exact ⟨b0, bs, rfl⟩
    show decodeTlvsF (m + 1) (tlvBytes t ++ tlvsBytes ts) = _
    rw [hb]
    simp only [decodeTlvsF]
    rw [← hb, decodeTlv_tlvBytes t (hw t (by simp))]
    simp only
    rw [decodeTlvsF_tlvsBytes ts m (fun x hx => hw x (by simp [hx])) (by omega)]

theorem decodeTlvs_tlvsBytes (ts : List Tlv) (hw : ∀ t ∈ ts, t.WellFormed) : decodeTlvs (tlvsBytes ts) = .ok ts := by
  exact decodeTlvsF_tlvsBytes ts _ hw (tlvsBytes_length ts)

theorem decodeTlvsF_ok : ∀ (n : Nat) (bytes : List UInt8) (ts : List Tlv), decodeTlvsF n bytes = .ok ts →
    bytes = tlvsBytes ts ∧ ∀ t ∈ ts, t.WellFormed
  | _, [], ts, h => by
    cases ‹Nat› <;> (simp only [decodeTlvsF, Except.ok.injEq] at h; subst h; exact ⟨rfl, by simp⟩)
  | 0, _ :: _, _, h => by simp [decodeTlvsF] at h
  | n + 1, b :: bs, ts, h => by
    simp only [decodeTlvsF] at h
    cases hd : decodeTlv (b :: bs) with
    | error e => rw [hd] at h; simp at h
    | ok r =>
      obtain ⟨t, rest⟩ := r
      rw [hd] at h
      simp only at h
      cases hr : decodeTlvsF n rest with
      | error e => rw [hr] at h; simp at h
      | ok ts' =>
        rw [hr] at h
        simp only [Except.ok.injEq] at h
        subst h
        obtain ⟨h1, hw1⟩ := decodeTlv_ok _ _ _ hd
        obtain ⟨h2, hw2⟩ := decodeTlvsF_ok n rest ts' hr
        refine ⟨by rw [h1, h2]; rfl, ?_⟩
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hw1
        · exact hw2 x hx

theorem decodeTlvs_ok (bytes : List UInt8) (ts : List Tlv) (h : decodeTlvs bytes = .ok ts) :
    bytes = tlvsBytes ts ∧ ∀ t ∈ ts, t.WellFormed := decodeTlvsF_ok _ _ _ h

/-- Every well-formed DCP frame reads back from its bytes. -/
theorem decodeFrame_encodeFrame (f : Frame) (h : f.WellFormed) : decodeFrame (encodeFrame f) = .ok f := by
  obtain ⟨dst, src, frameId, si, st, xid, delay, blocks, padding⟩ := f
  obtain ⟨hd, hs, hf, hx, hdl, hb, hl⟩ := h
  simp only at hd hs hf hx hdl hb hl
  unfold encodeFrame decodeFrame
  simp only [List.append_assoc]
  have h1 := takeExact_append dst (src ++ ([0x88, 0x92] ++ (be16 frameId ++ ([si, st] ++ (be32 xid ++
    (be16 delay ++ (be16 (tlvsBytes blocks).length ++ (tlvsBytes blocks ++ padding))))))))
  have h2 := takeExact_append src ([0x88, 0x92] ++ (be16 frameId ++ ([si, st] ++ (be32 xid ++
    (be16 delay ++ (be16 (tlvsBytes blocks).length ++ (tlvsBytes blocks ++ padding)))))))
  rw [hd] at h1; rw [hs] at h2
  rw [h1]; dsimp only; rw [h2]; dsimp only
  simp only [be16, be32, List.cons_append, List.nil_append]
  have hv : ∀ n, n < 65536 → val16 (UInt8.ofNat (n / 256)) (UInt8.ofNat (n % 256)) = n := by
    intro n hn; rw [Partner.val16_be16_mod]; omega
  rw [hv _ hl, takeExact_append]
  simp only [ne_eq, not_true_eq_false, or_self, ↓reduceIte]
  rw [decodeTlvs_tlvsBytes _ hb]
  simp only [Except.ok.injEq, Frame.mk.injEq]
  refine ⟨trivial, trivial, hv _ hf, trivial, trivial, ?_, hv _ hdl, trivial, trivial⟩
  rw [hv _ (by omega), hv _ (by omega)]
  omega

/-- A frame `decodeFrame` accepts is exactly the bytes of what it returns, which is well formed. -/
theorem decodeFrame_canonical (bytes : List UInt8) (f : Frame) (h : decodeFrame bytes = .ok f) :
    encodeFrame f = bytes ∧ f.WellFormed := by
  unfold decodeFrame at h
  cases h1 : takeExact 6 bytes with
  | none => rw [h1] at h; simp at h
  | some r1 =>
    obtain ⟨dst, r1⟩ := r1
    rw [h1] at h
    obtain ⟨hb1, hl1⟩ := takeExact_eq _ _ _ _ h1
    simp only at h
    cases h2 : takeExact 6 r1 with
    | none => rw [h2] at h; simp at h
    | some r2 =>
      obtain ⟨src, r2⟩ := r2
      rw [h2] at h
      obtain ⟨hb2, hl2⟩ := takeExact_eq _ _ _ _ h2
      simp only at h
      split at h
      · rename_i e1 e2 f1 f2 si st x0 x1 x2 x3 d1 d2 l1 l2 rest
        split at h
        · simp at h
        rename_i he
        have he1 : e1 = 0x88 := by by_cases hh : e1 = 0x88; exact hh; exact absurd (Or.inl hh) he
        have he2 : e2 = 0x92 := by by_cases hh : e2 = 0x92; exact hh; exact absurd (Or.inr hh) he
        cases h3 : takeExact (val16 l1 l2) rest with
        | none => rw [h3] at h; simp at h
        | some r3 =>
          obtain ⟨data, padding⟩ := r3
          rw [h3] at h
          obtain ⟨hb3, hl3⟩ := takeExact_eq _ _ _ _ h3
          simp only at h
          cases h4 : decodeTlvs data with
          | error e => rw [h4] at h; simp at h
          | ok blocks =>
            rw [h4] at h
            simp only [Except.ok.injEq] at h
            subst h
            obtain ⟨hd, hw⟩ := decodeTlvs_ok _ _ h4
            have hlt := Partner.val16_lt l1 l2
            have hf := Partner.val16_lt f1 f2
            have hdl := Partner.val16_lt d1 d2
            have hx1 := Partner.val16_lt x0 x1
            have hx2 := Partner.val16_lt x2 x3
            refine ⟨?_, ⟨hl1, hl2, hf, by show val16 x0 x1 * 65536 + val16 x2 x3 < 2 ^ 32; omega, hdl, hw,
              by rw [← hd]; omega⟩⟩
            unfold encodeFrame
            simp only
            rw [← hd, hl3, Partner.be16_val16, Partner.be16_val16, Partner.be16_val16, Partner.be32_val, hb1, hb2, hb3,
              he1, he2]
            simp
      · simp at h

/-- The Identify request reads back as itself. -/
theorem decodeFrame_identifyRequest (dst src : List UInt8) (xid : Nat) (hd : dst.length = 6) (hs : src.length = 6)
    (hx : xid < 2 ^ 32) : decodeFrame (encodeIdentifyRequest dst src xid) = .ok (identifyRequest dst src xid) :=
  decodeFrame_encodeFrame _ ⟨hd, hs, by simp [identifyRequest], hx, by simp [identifyRequest],
    by simp [identifyRequest, Tlv.WellFormed], by simp [identifyRequest, tlvsBytes, tlvBytes, be16, pad]⟩

/-- An Identify response a device sends about itself reads back, with its fields. -/
theorem decodeIdentifyResponse_responseOf (dst : List UInt8) (xid : Nat) (d : Device) (hd : dst.length = 6)
    (hm : d.mac.length = 6) (hx : xid < 2 ^ 32) (hn : d.name.length < 1000) (hf : d.family.length < 1000)
    (hi : d.ip.length = 4) (hk : d.netmask.length = 4) (hg : d.gateway.length = 4) :
    decodeIdentifyResponse (encodeFrame (responseOf dst xid d)) = .ok (responseOf dst xid d) := by
  unfold decodeIdentifyResponse
  rw [decodeFrame_encodeFrame]
  · simp only
    rw [if_pos]
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    intro t ht
    simp only [responseOf, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> simp
  · refine ⟨hd, hm, by simp [responseOf], hx, by simp [responseOf], ?_, ?_⟩
    · intro t ht
      simp only [responseOf, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> simp [Tlv.WellFormed] <;> omega
    · simp only [responseOf, tlvsBytes, tlvBytes, be16, pad, List.flatMap_cons, List.flatMap_nil, List.length_append,
        List.length_cons, List.length_nil]
      split <;> split <;> split <;> simp <;> omega

/-- `responseFor` keeps a response only when it answers this master's request. -/
theorem responseFor_some (mac : List UInt8) (xid : Nat) (bytes : List UInt8) (f : Frame)
    (h : responseFor mac xid bytes = .ok (some f)) :
    f.dst = mac ∧ f.xid = xid ∧ IsIdentifyResponse f ∧ encodeFrame f = bytes := by
  unfold responseFor at h
  cases hd : decodeIdentifyResponse bytes with
  | error e => rw [hd] at h; simp at h
  | ok g =>
    rw [hd] at h
    simp only [Except.ok.injEq] at h
    split at h
    · rename_i hm
      simp only [Option.some.injEq] at h
      subst h
      unfold decodeIdentifyResponse at hd
      cases hf : decodeFrame bytes with
      | error e => rw [hf] at hd; simp at hd
      | ok g' =>
        rw [hf] at hd
        simp only at hd
        split at hd
        · rename_i hi
          simp only [Except.ok.injEq] at hd
          subst hd
          exact ⟨hm.1, hm.2, hi, (decodeFrame_canonical _ _ hf).1⟩
        · simp at hd
    · simp at h

theorem stripZeros_of_last (l : List UInt8) (h : ∀ x, l.getLast? = some x → x ≠ 0) : stripZeros l = l := by
  unfold stripZeros
  cases hl : l.reverse with
  | nil => simp at hl; subst hl; rfl
  | cons x xs =>
    have : l.getLast? = some x := by rw [← List.head?_reverse, hl]; rfl
    have hx := h x this
    rw [List.dropWhile_cons_of_neg (by simpa using hx), ← hl, List.reverse_reverse]

/-- The device python-snap7 reads from the response a device sends about itself is that device,
when its name and family are UTF-8 without trailing zero bytes. -/
theorem deviceOf_responseOf (dst : List UInt8) (xid : Nat) (d : Device)
    (hn : stripZeros d.name = d.name) (hf : stripZeros d.family = d.family)
    (hnu : isUtf8 d.name = true) (hfu : isUtf8 d.family = true)
    (hi : d.ip.length = 4) (hk : d.netmask.length = 4) (hg : d.gateway.length = 4) :
    deviceOf (responseOf dst xid d) = .ok d := by
  obtain ⟨name, ip, mac, netmask, gateway, family⟩ := d
  simp only at hn hf hnu hfu hi hk hg
  simp only [deviceOf, responseOf, applyBlocks, applyBlock]
  simp [hn, hf, hnu, hfu, hi, hk, hg, List.drop_append_of_le_length]
  rw [show 8 = ip.length + netmask.length by omega, ← List.drop_drop, List.drop_left, List.drop_left]

end LeanS7.Discovery
