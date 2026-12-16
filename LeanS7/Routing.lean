import LeanS7.DateTime

/-!
# S7 routing in the COTP connection request

A routed connection names its target, a PLC on another S7 subnet behind the gateway the TCP
connection goes to, inside 28-byte calling and called TSAPs of the COTP connection request.
The layout is libnodave's (`_daveConnectPLCTCP`, its `b4R2` request), which python-snap7
sends since gijzelaerr/python-snap7's routing fix:

* calling TSAP: `01 00 00 02`, 22 zero bytes, then the local TSAP (connection type, rack/slot);
* called TSAP: `01 06`, the address length, `02`, the S7 subnet ID (first part, `0000`,
  second part), the address padded with zeros to 16 bytes, then the target TSAP.

No routing CPU has been tried with it yet. Not used by the client.
-/

namespace LeanS7.Routing

open LeanS7.DateTime (beN beVal beN_length beVal_beN beN_beVal beVal_lt)

/-- A routing target: the two parts of its S7 subnet ID, its address on that subnet
    (one byte for MPI/PROFIBUS, four for IPv4) and its TSAP (connection type, rack/slot). -/
structure Target where
  subnetFirst : Nat
  subnetSecond : Nat
  address : List UInt8
  tsap : Nat
  deriving DecidableEq, Repr

def Target.valid (t : Target) : Bool :=
  t.subnetFirst < 65536 && t.subnetSecond < 65536 && 1 ≤ t.address.length && t.address.length ≤ 16 &&
    t.tsap < 65536

def tsapLength : Nat := 28

def encodeCallingTsap (localTsap : Nat) : List UInt8 :=
  [1, 0, 0, 2] ++ List.replicate 22 0 ++ beN 2 localTsap

def encodeCalledTsap (t : Target) : List UInt8 :=
  [1, 6, UInt8.ofNat t.address.length, 2] ++ beN 2 t.subnetFirst ++ [0, 0] ++ beN 2 t.subnetSecond ++
    t.address ++ List.replicate (16 - t.address.length) 0 ++ beN 2 t.tsap

/-- Read a called TSAP back; the padding after the address must be zeros. -/
def decodeCalledTsap (bytes : List UInt8) : Option Target :=
  match bytes with
  | 1 :: 6 :: n :: 2 :: s1 :: s2 :: 0 :: 0 :: s3 :: s4 :: rest =>
    if rest.length = 18 ∧ 1 ≤ n.toNat ∧ n.toNat ≤ 16 ∧
        rest.take 16 = rest.take n.toNat ++ List.replicate (16 - n.toNat) 0 then
      some ⟨beVal [s1, s2], beVal [s3, s4], rest.take n.toNat, beVal (rest.drop 16)⟩
    else none
  | _ => none

/-- The whole routed connection request: COTP header, both TSAPs, the TPDU size. -/
def encodeRoutedConnectionRequest (sourceReference localTsap : Nat) (t : Target) (tpduSizeExponent : UInt8) :
    List UInt8 :=
  [69, 0xE0, 0, 0] ++ beN 2 sourceReference ++ [0] ++
    [0xC1, 28] ++ encodeCallingTsap localTsap ++ [0xC2, 28] ++ encodeCalledTsap t ++ [0xC0, 1, tpduSizeExponent]

theorem encodeCallingTsap_length (localTsap : Nat) : (encodeCallingTsap localTsap).length = tsapLength := by
  simp [encodeCallingTsap, beN_length, tsapLength]

theorem encodeCalledTsap_length (t : Target) (h : t.valid) : (encodeCalledTsap t).length = tsapLength := by
  simp only [Target.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  simp [encodeCalledTsap, beN_length, tsapLength]
  omega

theorem encodeRoutedConnectionRequest_length (r l : Nat) (t : Target) (e : UInt8) (h : t.valid) :
    (encodeRoutedConnectionRequest r l t e).length = 70 := by
  have := encodeCalledTsap_length t h
  simp [encodeRoutedConnectionRequest, encodeCallingTsap, beN_length, tsapLength] at this ⊢
  omega

theorem decodeCalledTsap_encodeCalledTsap (t : Target) (h : t.valid) :
    decodeCalledTsap (encodeCalledTsap t) = some t := by
  obtain ⟨s1, s2, addr, tsap⟩ := t
  simp only [Target.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have e1 : ∃ a b, beN 2 s1 = [a, b] := ⟨_, _, rfl⟩
  have e2 : ∃ a b, beN 2 s2 = [a, b] := ⟨_, _, rfl⟩
  obtain ⟨a1, b1, he1⟩ := e1
  obtain ⟨a2, b2, he2⟩ := e2
  have v1 : beVal [a1, b1] = s1 := by rw [← he1, beVal_beN, Nat.mod_eq_of_lt (by omega)]
  have v2 : beVal [a2, b2] = s2 := by rw [← he2, beVal_beN, Nat.mod_eq_of_lt (by omega)]
  have hn : (UInt8.ofNat addr.length).toNat = addr.length := by rw [UInt8.toNat_ofNat']; omega
  have vt : beVal (beN 2 tsap) = tsap := by rw [beVal_beN, Nat.mod_eq_of_lt (by omega)]
  have hpad : (addr ++ List.replicate (16 - addr.length) 0).length = 16 := by simp; omega
  simp only [encodeCalledTsap, he1, he2, List.cons_append, List.nil_append, List.append_assoc, decodeCalledTsap, hn]
  have hrest : addr ++ (List.replicate (16 - addr.length) 0 ++ beN 2 tsap) =
      (addr ++ List.replicate (16 - addr.length) 0) ++ beN 2 tsap := by simp
  rw [hrest]
  have ht16 : ((addr ++ List.replicate (16 - addr.length) 0) ++ beN 2 tsap).take 16 =
      addr ++ List.replicate (16 - addr.length) 0 := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have htn : ((addr ++ List.replicate (16 - addr.length) 0) ++ beN 2 tsap).take addr.length = addr := by
    rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hd16 : ((addr ++ List.replicate (16 - addr.length) 0) ++ beN 2 tsap).drop 16 = beN 2 tsap := by
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega)]; simp
  rw [ht16, htn, hd16, vt, v1, v2]
  split
  · rfl
  · rename_i hneg
    exact absurd ⟨by simp [beN_length]; omega, by omega, by omega, rfl⟩ hneg

theorem decodeCalledTsap_canonical (bytes : List UInt8) (t : Target) (h : decodeCalledTsap bytes = some t) :
    encodeCalledTsap t = bytes ∧ t.valid := by
  unfold decodeCalledTsap at h
  split at h
  · rename_i n s1 s2 s3 s4 rest
    split at h
    · rename_i hc
      obtain ⟨hl, hn1, hn2, hpad⟩ := hc
      cases h
      have hb1 := beN_beVal [s1, s2]
      have hb2 := beN_beVal [s3, s4]
      have hb3 := beN_beVal (rest.drop 16)
      have hlt1 := beVal_lt [s1, s2]
      have hlt2 := beVal_lt [s3, s4]
      have hlt3 := beVal_lt (rest.drop 16)
      simp only [List.length_cons, List.length_nil, List.length_drop, hl] at hb1 hb2 hb3 hlt1 hlt2 hlt3
      have htl : (rest.take n.toNat).length = n.toNat := by simp; omega
      refine ⟨?_, ?_⟩
      · simp only [encodeCalledTsap, htl, UInt8.ofNat_toNat, hb1, hb2, List.cons_append, List.nil_append,
          List.append_assoc]
        have hsplit : rest = rest.take 16 ++ rest.drop 16 := (List.take_append_drop 16 rest).symm
        have : (18 - 16 : Nat) = 2 := rfl
        rw [show beN 2 (beVal (rest.drop 16)) = rest.drop 16 by simpa using hb3]
        conv => rhs; rw [hsplit, hpad]
        simp
      · simp only [Target.valid, Bool.and_eq_true, decide_eq_true_eq, htl]
        omega
    · cases h
  · cases h

end LeanS7.Routing
