/-!
# Standard-access (non-optimized) data block layout

A pure model of where STEP 7 places the members of a data block with standard
(non-optimized) access, the layout that classic S7 absolute addressing
(`DBx.DBByyy`, `DBx.DBXyyy.b`) reads. It follows the rules of the public
`s7-ground-truth` model (`groundtruth/model.py`):

* BOOLs are packed into bits, eight to a byte; any other type closes the byte;
* BYTE, CHAR, SINT, USINT (and the one-byte OPC UA mask) start on any byte;
* everything else starts on an even byte;
* a STRUCT, UDT or ARRAY starts on an even byte and takes an even number of
  bytes, so the next member starts on an even byte too;
* the elements of an ARRAY OF BOOL are packed bits, each row of the last
  dimension starting on a new byte; the elements of any other array follow each
  other with a stride of the element size (rounded to even for structs).

The layout cursor of the reference model (a byte and an optional open bit) is
represented here by one bit position. Leaves are reported as byte offset plus
optional bit, as the ground truth lists them. Optimized DBs have no fixed layout
and are not modelled.
-/

namespace LeanS7.DbLayout

/-- Elementary types that may appear in a standard-access DB. -/
inductive Elem where
  | bool
  | byte | char | sint | usint | uaMask
  | word | int | uint | wchar | s5time | date | hwIo | dbAny | obAny
  | dword | dint | udint | real | time | tod | connRId | eventAny | uaLen
  | lword | lint | ulint | lreal | ltime | ltod | ldt | dateAndTime
  | dtl
  | string (n : Nat)
  | wstring (n : Nat)
  deriving Repr, DecidableEq, Inhabited

namespace Elem

/-- Bytes a value of this type takes (a BOOL read on its own: one byte). -/
def size : Elem → Nat
  | bool | byte | char | sint | usint | uaMask => 1
  | word | int | uint | wchar | s5time | date | hwIo | dbAny | obAny => 2
  | dword | dint | udint | real | time | tod | connRId | eventAny | uaLen => 4
  | lword | lint | ulint | lreal | ltime | ltod | ldt | dateAndTime => 8
  | dtl => 12
  | string n => n + 2
  | wstring n => 2 * n + 4

def isBool : Elem → Bool
  | bool => true
  | _ => false

/-- Types that start on any byte; every other non-BOOL type starts on an even byte. -/
def oneByte : Elem → Bool
  | byte | char | sint | usint | uaMask => true
  | _ => false

theorem size_pos (e : Elem) : 0 < e.size := by
  cases e <;> simp [size] <;> omega

@[simp] theorem isBool_bool : Elem.bool.isBool = true := rfl

theorem isBool_eq_true {e : Elem} : e.isBool = true ↔ e = .bool := by
  cases e <;> simp [isBool]

theorem oneByte_not_bool {e : Elem} (h : e.oneByte = true) : e.isBool = false := by
  cases e <;> simp_all [oneByte, isBool]

/-- The datatype names of `expected_values.json`. -/
def ofName? (name : String) : Option Elem :=
  match name with
  | "BOOL" => some bool | "BYTE" => some byte | "CHAR" => some char
  | "SINT" => some sint | "USINT" => some usint
  | "OPC_UA_LOCALIZEDTEXTENCODINGMASK" => some uaMask
  | "WORD" => some word | "INT" => some int | "UINT" => some uint | "WCHAR" => some wchar
  | "S5TIME" => some s5time | "DATE" => some date | "HW_IO" => some hwIo
  | "DB_ANY" => some dbAny | "OB_ANY" => some obAny
  | "DWORD" => some dword | "DINT" => some dint | "UDINT" => some udint | "REAL" => some real
  | "TIME" => some time | "TIME_OF_DAY" => some tod | "CONN_R_ID" => some connRId
  | "EVENT_ANY" => some eventAny | "OPC_UA_BYTESTRINGACTUALLENGTH" => some uaLen
  | "LWORD" => some lword | "LINT" => some lint | "ULINT" => some ulint | "LREAL" => some lreal
  | "LTIME" => some ltime | "LTOD" => some ltod | "LDT" => some ldt
  | "DATE_AND_TIME" => some dateAndTime | "DTL" => some dtl
  | _ =>
    let sized (pre : String) : Option Nat :=
      if pre.isPrefixOf name && name.endsWith "]" then
        ((name.drop pre.length).dropEnd 1).toNat?
      else none
    match sized "STRING[" with
    | some n => some (string n)
    | none => (sized "WSTRING[").map wstring

end Elem

/-- Array bounds `[lo..hi, ...]`, as declared (lower bounds may be negative). -/
abbrev Dims := List (Int × Int)

mutual
/-- The type of a declared member. Multi-dimensional arrays use several `Dims`
    entries; an array of arrays is not a STEP 7 declaration. A UDT is the struct
    of its members. -/
inductive Ty where
  | elem (e : Elem)
  | array (dims : Dims) (e : Elem)
  | structArray (dims : Dims) (fs : Fields)
  | struct (fs : Fields)
/-- The members of a struct, UDT or DB, in declaration order. -/
inductive Fields where
  | nil
  | cons (name : String) (t : Ty) (rest : Fields)
end

/-! ## Cursor arithmetic (the cursor is a bit position) -/

/-- Bytes used up to bit position `p` (the reference model's `Cursor.end`). -/
def bytesUsed (p : Nat) : Nat := (p + 7) / 8

/-- Round a bit position up to a byte boundary (`Cursor.close_bits`). -/
def closeBits (p : Nat) : Nat := 8 * bytesUsed p

def evenUp (n : Nat) : Nat := n + n % 2

/-- First even byte at or after bit position `p` (`Cursor.align(2)`). -/
def wordStart (p : Nat) : Nat := evenUp (bytesUsed p)

/-- Byte where a non-BOOL elementary member starts. -/
def elemStart (e : Elem) (p : Nat) : Nat := if e.oneByte then bytesUsed p else wordStart p

/-! ## Array indices -/

def dimLen (d : Int × Int) : Nat := (d.2 - d.1 + 1).toNat

/-- Number of elements. -/
def count (dims : Dims) : Nat := dims.foldr (fun d n => dimLen d * n) 1

def rangeInt (lo : Int) : Nat → List Int
  | 0 => []
  | n + 1 => lo :: rangeInt (lo + 1) n

/-- All index tuples in row-major order (the last index varies fastest). -/
def indices : Dims → List (List Int)
  | [] => [[]]
  | d :: ds => (rangeInt d.1 (dimLen d)).flatMap fun i => (indices ds).map (i :: ·)

/-- Length of the last dimension: a row of an ARRAY OF BOOL. -/
def lastLen (dims : Dims) : Nat :=
  match dims.getLast? with
  | some d => dimLen d
  | none => 1

def elemPath (path : String) (index : List Int) : String :=
  path ++ "[" ++ ",".intercalate (index.map toString) ++ "]"

def elemNames (path : String) (dims : Dims) : List String := (indices dims).map (elemPath path)

def memberPath (pre name : String) : String := if pre.isEmpty then name else pre ++ "." ++ name

theorem rangeInt_length (lo : Int) (n : Nat) : (rangeInt lo n).length = n := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih => simp [rangeInt, ih]

theorem indices_length (dims : Dims) : (indices dims).length = count dims := by
  induction dims with
  | nil => rfl
  | cons d ds ih =>
    simp only [indices, count, List.foldr_cons, List.length_flatMap, List.length_map, ih]
    rw [List.map_const', List.sum_replicate_nat, rangeInt_length]

theorem elemNames_length (path : String) (dims : Dims) :
    (elemNames path dims).length = count dims := by
  simp [elemNames, indices_length]

/-! ## Layout -/

/-- One elementary value: its symbolic path, type, byte offset and, for a BOOL, bit. -/
structure Leaf where
  path : String
  elem : Elem
  byte : Nat
  bit : Option Nat
  deriving Repr, DecidableEq, Inhabited

namespace Leaf

/-- First bit address the leaf occupies. -/
def lo (l : Leaf) : Nat := 8 * l.byte + l.bit.getD 0

/-- One past the last bit address the leaf occupies. -/
def hi (l : Leaf) : Nat :=
  match l.bit with
  | some b => 8 * l.byte + b + 1
  | none => 8 * (l.byte + l.elem.size)

def shift (d : Nat) (l : Leaf) : Leaf := { l with byte := l.byte + d }

/-- Location without the path: type, byte and bit. -/
def pos (l : Leaf) : Elem × Nat × Option Nat := (l.elem, l.byte, l.bit)

/-- A leaf has a bit exactly when it is a BOOL, and the bit is 0..7. -/
def Valid (l : Leaf) : Prop :=
  match l.bit with
  | some b => l.elem = .bool ∧ b < 8
  | none => l.elem.isBool = false

end Leaf

/-- An elementary member at bit cursor `p` of a body starting at byte `base`. -/
def layoutElem (path : String) (e : Elem) (base p : Nat) : List Leaf × Nat :=
  if e.isBool then
    ([{ path, elem := e, byte := base + p / 8, bit := some (p % 8) }], p + 1)
  else
    let s := elemStart e p
    ([{ path, elem := e, byte := base + s, bit := none }], 8 * (s + e.size))

/-- ARRAY OF BOOL: packed bits from bit cursor `q`; element `k` that starts a row
    (`k % cols = 0`) closes the open byte first. -/
def boolArray (cols base : Nat) : List String → Nat → Nat → List Leaf × Nat
  | [], _, q => ([], q)
  | n :: ns, k, q =>
    let q1 := if k % cols = 0 then closeBits q else q
    let r := boolArray cols base ns (k + 1) (q1 + 1)
    ({ path := n, elem := .bool, byte := base + q1 / 8, bit := some (q1 % 8) } :: r.1, r.2)

/-- Array of another elementary type: one element every `e.size` bytes from byte `pos`. -/
def elemArray (e : Elem) (base : Nat) : List String → Nat → List Leaf × Nat
  | [], pos => ([], pos)
  | n :: ns, pos =>
    let r := elemArray e base ns (pos + e.size)
    ({ path := n, elem := e, byte := base + pos, bit := none } :: r.1, r.2)

/-- Array of structs: `inner name start` lays out one element; each element
    takes an even number of bytes. Positions are bytes relative to `base`. -/
def structArray (inner : String → Nat → List Leaf × Nat) (base : Nat) :
    List String → Nat → List Leaf × Nat
  | [], pos => ([], pos)
  | n :: ns, pos =>
    let a := inner n (base + pos)
    let r := structArray inner base ns (pos + evenUp (bytesUsed a.2))
    (a.1 ++ r.1, r.2)

mutual
/-- Lay out a member of type `t` named `path` at bit cursor `p` of a body that
    starts at byte `base`; returns its leaves and the cursor after it. -/
def layoutTy (path : String) : Ty → Nat → Nat → List Leaf × Nat
  | .elem e, base, p => layoutElem path e base p
  | .struct fs, base, p =>
    let s := wordStart p
    let r := layoutFields path fs (base + s) 0
    (r.1, 8 * (s + evenUp (bytesUsed r.2)))
  | .array dims e, base, p =>
    let s := wordStart p
    if e.isBool then
      let r := boolArray (lastLen dims) (base + s) (elemNames path dims) 0 0
      (r.1, 8 * (s + evenUp (bytesUsed r.2)))
    else
      let r := elemArray e (base + s) (elemNames path dims) 0
      (r.1, 8 * (s + evenUp r.2))
  | .structArray dims fs, base, p =>
    let s := wordStart p
    let r := structArray (fun n b => layoutFields n fs b 0) (base + s) (elemNames path dims) 0
    (r.1, 8 * (s + evenUp r.2))

/-- Lay out the members `fs` (paths prefixed with `pre`) from bit cursor `p`. -/
def layoutFields (pre : String) : Fields → Nat → Nat → List Leaf × Nat
  | .nil, _, p => ([], p)
  | .cons name t rest, base, p =>
    let a := layoutTy (memberPath pre name) t base p
    let r := layoutFields pre rest base a.2
    (a.1 ++ r.1, r.2)
end

/-- A DB (global or of a UDT type) named `name` with members `fs`: its leaves
    and its size in bytes. The DB's own size is not rounded to even. -/
def layoutDb (name : String) (fs : Fields) : List Leaf × Nat :=
  let r := layoutFields name fs 0 0
  (r.1, bytesUsed r.2)

/-! ## Well-formedness

Declarations the reference model accepts: arrays have at least one dimension
with `lo ≤ hi`, and an array of a word-aligned elementary type has even-sized
elements (the reference model refuses odd ones such as `Array of String[5]`,
whose layout is unknown). -/

def dimsOk (dims : Dims) : Bool := !dims.isEmpty && dims.all fun d => decide (d.1 ≤ d.2)

mutual
def Ty.wf : Ty → Bool
  | .elem _ => true
  | .array dims e => dimsOk dims && (e.isBool || e.oneByte || e.size % 2 == 0)
  | .structArray dims fs => dimsOk dims && fs.wf
  | .struct fs => fs.wf

def Fields.wf : Fields → Bool
  | .nil => true
  | .cons _ t rest => t.wf && rest.wf
end

/-! ## Ordered leaves

`Chain a ls b`: the leaves `ls` are valid, occupy non-empty bit ranges, follow
each other without overlap in list order, and all lie in the bit range `[a, b)`. -/

def Chain : Nat → List Leaf → Nat → Prop
  | a, [], b => a ≤ b
  | a, l :: ls, b => a ≤ l.lo ∧ l.lo < l.hi ∧ l.Valid ∧ Chain l.hi ls b

theorem Chain.le : ∀ {a b : Nat} {ls : List Leaf}, Chain a ls b → a ≤ b
  | _, _, [], h => h
  | _, _, _ :: _, ⟨h1, h2, _, h4⟩ => by have := Chain.le h4; omega

theorem Chain.weaken : ∀ {a a' b b' : Nat} {ls : List Leaf},
    a' ≤ a → b ≤ b' → Chain a ls b → Chain a' ls b'
  | _, _, _, _, [], ha, hb, h => by simp only [Chain] at *; omega
  | _, _, _, _, _ :: _, ha, hb, ⟨h1, h2, h3, h4⟩ =>
    ⟨by omega, h2, h3, Chain.weaken (Nat.le_refl _) hb h4⟩

theorem Chain.append : ∀ {a b c : Nat} {l1 l2 : List Leaf},
    Chain a l1 b → Chain b l2 c → Chain a (l1 ++ l2) c
  | _, _, _, [], _, h1, h2 => Chain.weaken h1 (Nat.le_refl _) h2
  | _, _, _, _ :: _, _, ⟨h1, h2, h3, h4⟩, h => ⟨h1, h2, h3, Chain.append h4 h⟩

theorem Chain.mem : ∀ {a b : Nat} {ls : List Leaf} {l : Leaf}, Chain a ls b → l ∈ ls →
    a ≤ l.lo ∧ l.lo < l.hi ∧ l.hi ≤ b ∧ l.Valid
  | _, _, [], _, _, h => by cases h
  | _, _, x :: xs, l, ⟨h1, h2, h3, h4⟩, hm => by
    cases hm with
    | head => exact ⟨h1, h2, Chain.le h4, h3⟩
    | tail _ hm =>
      have := Chain.mem h4 hm
      exact ⟨by omega, this.2.1, this.2.2.1, this.2.2.2⟩

theorem Chain.pairwise : ∀ {a b : Nat} {ls : List Leaf}, Chain a ls b →
    ls.Pairwise fun x y => x.hi ≤ y.lo
  | _, _, [], _ => List.Pairwise.nil
  | _, _, _ :: _, ⟨_, _, _, h4⟩ =>
    List.Pairwise.cons (fun _ hm => (Chain.mem h4 hm).1) (Chain.pairwise h4)

/-! ## Every layout is a chain -/

theorem layoutElem_chain (path : String) (e : Elem) (base p : Nat) :
    Chain (8 * base + p) (layoutElem path e base p).1 (8 * base + (layoutElem path e base p).2) := by
  unfold layoutElem
  by_cases hb : e.isBool = true
  · have he := Elem.isBool_eq_true.mp hb
    subst he
    simp only [Elem.isBool, ite_true, Chain, Leaf.lo, Leaf.hi, Leaf.Valid, Option.getD_some]
    refine ⟨?_, ?_, ⟨trivial, Nat.mod_lt _ (by omega)⟩, ?_⟩ <;> omega
  · have hb' : e.isBool = false := by simpa using hb
    have hs := e.size_pos
    simp only [hb', Bool.false_eq_true, ite_false, Chain, Leaf.lo, Leaf.hi, Leaf.Valid,
      Option.getD_none]
    refine ⟨?_, ?_, trivial, ?_⟩
    · unfold elemStart wordStart evenUp bytesUsed
      split <;> omega
    · omega
    · omega

theorem boolArray_chain (cols base : Nat) : ∀ (names : List String) (k q : Nat),
    Chain (8 * base + q) (boolArray cols base names k q).1
      (8 * base + (boolArray cols base names k q).2)
  | [], _, q => by simp [boolArray, Chain]
  | n :: ns, k, q => by
    have ih := boolArray_chain cols base ns (k + 1)
      ((if k % cols = 0 then closeBits q else q) + 1)
    simp only [boolArray, Chain, Leaf.lo, Leaf.hi, Leaf.Valid, Option.getD_some]
    refine ⟨?_, ?_, ⟨trivial, Nat.mod_lt _ (by omega)⟩, ?_⟩
    · split <;> (unfold closeBits bytesUsed at *; omega)
    · omega
    · exact Chain.weaken (by omega) (Nat.le_refl _) ih

theorem elemArray_chain (e : Elem) (he : e.isBool = false) (base : Nat) :
    ∀ (names : List String) (pos : Nat),
    Chain (8 * (base + pos)) (elemArray e base names pos).1 (8 * (base + (elemArray e base names pos).2))
  | [], pos => by simp [elemArray, Chain]
  | n :: ns, pos => by
    have ih := elemArray_chain e he base ns (pos + e.size)
    have hs := e.size_pos
    simp only [elemArray, Chain, Leaf.lo, Leaf.hi, Leaf.Valid, Option.getD_none]
    exact ⟨by omega, by omega, by simpa using he, Chain.weaken (by omega) (Nat.le_refl _) ih⟩

theorem structArray_chain (inner : String → Nat → List Leaf × Nat)
    (h : ∀ n b, Chain (8 * b) (inner n b).1 (8 * b + (inner n b).2)) (base : Nat) :
    ∀ (names : List String) (pos : Nat),
    Chain (8 * (base + pos)) (structArray inner base names pos).1
      (8 * (base + (structArray inner base names pos).2))
  | [], pos => by simp [structArray, Chain]
  | n :: ns, pos => by
    simp only [structArray]
    have ih := structArray_chain inner h base ns (pos + evenUp (bytesUsed (inner n (base + pos)).2))
    refine Chain.append (h n (base + pos)) (Chain.weaken ?_ (Nat.le_refl _) ih)
    unfold evenUp bytesUsed
    omega

mutual
/-- The leaves of any member are ordered, non-overlapping, valid and lie between
    the cursor before and after the member. -/
theorem layoutTy_chain : ∀ (path : String) (t : Ty) (base p : Nat),
    Chain (8 * base + p) (layoutTy path t base p).1 (8 * base + (layoutTy path t base p).2)
  | path, .elem e, base, p => by
    simp only [layoutTy]
    exact layoutElem_chain path e base p
  | path, .struct fs, base, p => by
    simp only [layoutTy]
    have h := layoutFields_chain path fs (base + wordStart p) 0
    refine Chain.weaken ?_ ?_ h <;> (unfold wordStart evenUp bytesUsed; omega)
  | path, .array dims e, base, p => by
    simp only [layoutTy]
    split
    · have h := boolArray_chain (lastLen dims) (base + wordStart p) (elemNames path dims) 0 0
      refine Chain.weaken ?_ ?_ h <;> (unfold wordStart evenUp bytesUsed; omega)
    · rename_i hb
      have h := elemArray_chain e (by simpa using hb) (base + wordStart p) (elemNames path dims) 0
      refine Chain.weaken ?_ ?_ h <;> (unfold wordStart evenUp bytesUsed; omega)
  | path, .structArray dims fs, base, p => by
    simp only [layoutTy]
    have h := structArray_chain (fun n b => layoutFields n fs b 0)
      (fun n b => by simpa using layoutFields_chain n fs b 0) (base + wordStart p)
      (elemNames path dims) 0
    refine Chain.weaken ?_ ?_ h <;> (unfold wordStart evenUp bytesUsed; omega)

/-- The leaves of a member list are ordered, non-overlapping, valid and lie
    between the cursor before and after the list. -/
theorem layoutFields_chain : ∀ (pre : String) (fs : Fields) (base p : Nat),
    Chain (8 * base + p) (layoutFields pre fs base p).1 (8 * base + (layoutFields pre fs base p).2)
  | _, .nil, _, _ => by simp [layoutFields, Chain]
  | pre, .cons name t rest, base, p => by
    simp only [layoutFields]
    exact Chain.append (layoutTy_chain _ t base p) (layoutFields_chain pre rest base _)
end

/-! ## Whole-DB properties (hold for every declaration) -/

/-- No two leaves of a DB share a bit: in bit addresses, every leaf ends before
    the next one starts (BOOLs sharing a byte included). -/
theorem layoutDb_disjoint (name : String) (fs : Fields) :
    (layoutDb name fs).1.Pairwise fun x y => x.hi ≤ y.lo := by
  have := layoutFields_chain name fs 0 0
  exact Chain.pairwise this

/-- Every leaf lies inside the DB: its last byte is below the DB size. -/
theorem layoutDb_inside (name : String) (fs : Fields) :
    ∀ l ∈ (layoutDb name fs).1, l.byte + l.elem.size ≤ (layoutDb name fs).2 := by
  intro l hl
  obtain ⟨_, hlh, hhi, hv⟩ := Chain.mem (layoutFields_chain name fs 0 0) hl
  simp only [layoutDb, bytesUsed] at *
  cases hb : l.bit with
  | some b =>
    simp only [Leaf.lo, Leaf.hi, Leaf.Valid, hb, Option.getD_some] at hlh hhi hv
    rw [hv.1]
    simp only [Elem.size]
    omega
  | none =>
    simp only [Leaf.hi, hb] at hhi
    omega

/-- Exactly the BOOL leaves carry a bit, and it is in 0..7. -/
theorem layoutDb_bits (name : String) (fs : Fields) :
    ∀ l ∈ (layoutDb name fs).1,
      (l.elem = .bool ↔ l.bit.isSome) ∧ ∀ b, l.bit = some b → b < 8 := by
  intro l hl
  have hv := (Chain.mem (layoutFields_chain name fs 0 0) hl).2.2.2
  cases hb : l.bit with
  | some b =>
    simp only [Leaf.Valid, hb] at hv
    refine ⟨by simp [hv.1], ?_⟩
    intro b' hb'
    cases hb'
    exact hv.2
  | none =>
    simp only [Leaf.Valid, hb] at hv
    refine ⟨?_, by simp⟩
    simp only [Option.isSome_none, Bool.false_eq_true, iff_false]
    intro he
    rw [he] at hv
    simp [Elem.isBool] at hv

/-! ## Alignment (well-formed declarations) -/

/-- Every word-aligned leaf (not BOOL, not a one-byte type) starts on an even byte. -/
def WordAligned (ls : List Leaf) : Prop :=
  ∀ l ∈ ls, l.elem.isBool = false → l.elem.oneByte = false → l.byte % 2 = 0

theorem WordAligned.append {l1 l2 : List Leaf} (h1 : WordAligned l1) (h2 : WordAligned l2) :
    WordAligned (l1 ++ l2) := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact h1 l h
  · exact h2 l h

theorem boolArray_bools (cols base : Nat) : ∀ (names : List String) (k q : Nat),
    ∀ l ∈ (boolArray cols base names k q).1, l.elem = .bool
  | [], _, _ => by simp [boolArray]
  | n :: ns, k, q => by
    intro l hl
    simp only [boolArray, List.mem_cons] at hl
    rcases hl with h | h
    · rw [h]
    · exact boolArray_bools cols base ns _ _ l h

theorem elemArray_elems (e : Elem) (base : Nat) : ∀ (names : List String) (pos : Nat),
    ∀ l ∈ (elemArray e base names pos).1, l.elem = e
  | [], _ => by simp [elemArray]
  | n :: ns, pos => by
    intro l hl
    simp only [elemArray, List.mem_cons] at hl
    rcases hl with h | h
    · rw [h]
    · exact elemArray_elems e base ns _ l h

theorem elemArray_even (e : Elem) (hs : e.size % 2 = 0) (base : Nat) (hb : base % 2 = 0) :
    ∀ (names : List String) (pos : Nat), pos % 2 = 0 →
    ∀ l ∈ (elemArray e base names pos).1, l.byte % 2 = 0
  | [], _, _ => by simp [elemArray]
  | n :: ns, pos, hp => by
    intro l hl
    simp only [elemArray, List.mem_cons] at hl
    rcases hl with h | h
    · rw [h]; simp only; omega
    · exact elemArray_even e hs base hb ns _ (by omega) l h

theorem structArray_aligned (inner : String → Nat → List Leaf × Nat)
    (h : ∀ n b, b % 2 = 0 → WordAligned (inner n b).1) (base : Nat) (hb : base % 2 = 0) :
    ∀ (names : List String) (pos : Nat), pos % 2 = 0 →
    WordAligned (structArray inner base names pos).1
  | [], _, _ => by simp [structArray, WordAligned]
  | n :: ns, pos, hp => by
    simp only [structArray]
    refine WordAligned.append (h n _ (by omega)) (structArray_aligned inner h base hb ns _ ?_)
    unfold evenUp; omega

mutual
theorem layoutTy_aligned : ∀ (path : String) (t : Ty) (base p : Nat),
    t.wf = true → base % 2 = 0 → WordAligned (layoutTy path t base p).1
  | path, .elem e, base, p, _, hb => by
    simp only [layoutTy, layoutElem]
    split
    · intro l hl h1; simp only [List.mem_singleton] at hl; subst hl; simp_all
    · intro l hl _ h2
      simp only [List.mem_singleton] at hl; subst hl
      simp only at h2 ⊢
      simp only [elemStart, h2, Bool.false_eq_true, ite_false, wordStart, evenUp]
      omega
  | path, .struct fs, base, p, hw, hb => by
    simp only [layoutTy]
    simp only [Ty.wf] at hw
    exact layoutFields_aligned path fs _ 0 hw (by unfold wordStart evenUp; omega)
  | path, .array dims e, base, p, hw, hb => by
    simp only [layoutTy]
    split
    · intro l hl h1
      rw [boolArray_bools _ _ _ _ _ l hl] at h1; simp [Elem.isBool] at h1
    · rename_i hbool
      intro l hl _ h2
      have he := elemArray_elems _ _ _ _ l hl
      rw [he] at h2
      simp only [Ty.wf, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hw
      have hs : e.size % 2 = 0 := by
        rcases hw.2 with (h | h) | h
        · exact absurd h hbool
        · rw [h] at h2; cases h2
        · exact h
      exact elemArray_even e hs _ (by unfold wordStart evenUp; omega) _ 0 rfl l hl
  | path, .structArray dims fs, base, p, hw, hb => by
    simp only [layoutTy]
    simp only [Ty.wf, Bool.and_eq_true] at hw
    exact structArray_aligned _ (fun n b hb' => layoutFields_aligned n fs b 0 hw.2 hb') _
      (by unfold wordStart evenUp; omega) _ 0 rfl

theorem layoutFields_aligned : ∀ (pre : String) (fs : Fields) (base p : Nat),
    fs.wf = true → base % 2 = 0 → WordAligned (layoutFields pre fs base p).1
  | _, .nil, _, _, _, _ => by simp [layoutFields, WordAligned]
  | pre, .cons name t rest, base, p, hw, hb => by
    simp only [layoutFields]
    simp only [Fields.wf, Bool.and_eq_true] at hw
    exact WordAligned.append (layoutTy_aligned _ t base p hw.1 hb)
      (layoutFields_aligned pre rest base _ hw.2 hb)
end

/-- In a well-formed DB, every leaf that is neither a BOOL nor a one-byte type
    (BYTE, CHAR, SINT, USINT, OPC UA mask) starts on an even byte. -/
theorem layoutDb_aligned (name : String) (fs : Fields) (hw : fs.wf = true) :
    WordAligned (layoutDb name fs).1 :=
  layoutFields_aligned name fs 0 0 hw rfl

/-! ## Composition: offset shifts, struct and array layout -/

/-- Two layout results with the same locations (type, byte, bit) up to a byte
    shift `d` of the second, and the same end cursor. Paths are ignored. -/
def Shifted (d : Nat) (r r' : List Leaf × Nat) : Prop :=
  r.1.map Leaf.pos = r'.1.map (Leaf.pos ∘ Leaf.shift d) ∧ r.2 = r'.2

theorem layoutElem_shifted (path path' : String) (e : Elem) (base d p : Nat) :
    Shifted d (layoutElem path e (base + d) p) (layoutElem path' e base p) := by
  unfold layoutElem Shifted
  split <;> simp [Leaf.pos, Leaf.shift] <;> omega

theorem boolArray_shifted (cols base d : Nat) : ∀ (names names' : List String) (k q : Nat),
    names.length = names'.length →
    Shifted d (boolArray cols (base + d) names k q) (boolArray cols base names' k q)
  | [], [], _, _, _ => by simp [boolArray, Shifted]
  | n :: ns, n' :: ns', k, q, hl => by
    have ih := boolArray_shifted cols base d ns ns' (k + 1)
      ((if k % cols = 0 then closeBits q else q) + 1) (by simpa using hl)
    unfold Shifted at ih ⊢
    simp only [boolArray, List.map_cons, Function.comp, Leaf.pos, Leaf.shift] at ih ⊢
    refine ⟨?_, ih.2⟩
    rw [ih.1]
    simp only [List.cons.injEq, Prod.mk.injEq, and_true, true_and]
    omega
  | [], _ :: _, _, _, hl | _ :: _, [], _, _, hl => by simp at hl

theorem elemArray_shifted (e : Elem) (base d : Nat) : ∀ (names names' : List String) (pos : Nat),
    names.length = names'.length →
    Shifted d (elemArray e (base + d) names pos) (elemArray e base names' pos)
  | [], [], _, _ => by simp [elemArray, Shifted]
  | n :: ns, n' :: ns', pos, hl => by
    have ih := elemArray_shifted e base d ns ns' (pos + e.size) (by simpa using hl)
    unfold Shifted at ih ⊢
    simp only [elemArray, List.map_cons, Function.comp, Leaf.pos, Leaf.shift] at ih ⊢
    refine ⟨?_, ih.2⟩
    rw [ih.1]
    simp only [List.cons.injEq, Prod.mk.injEq, and_true, true_and]
    omega
  | [], _ :: _, _, hl | _ :: _, [], _, hl => by simp at hl

theorem structArray_shifted (inner inner' : String → Nat → List Leaf × Nat) (d : Nat)
    (h : ∀ n n' b, Shifted d (inner n (b + d)) (inner' n' b)) (base : Nat) :
    ∀ (names names' : List String) (pos : Nat), names.length = names'.length →
    Shifted d (structArray inner (base + d) names pos) (structArray inner' base names' pos)
  | [], [], _, _ => by simp [structArray, Shifted]
  | n :: ns, n' :: ns', pos, hl => by
    have ha := h n n' (base + pos)
    rw [show base + pos + d = base + d + pos by omega] at ha
    simp only [structArray]
    rw [ha.2]
    have ih := structArray_shifted inner inner' d h base ns ns'
      (pos + evenUp (bytesUsed (inner' n' (base + pos)).2)) (by simpa using hl)
    exact ⟨by simp only [List.map_append, ha.1, ih.1], ih.2⟩
  | [], _ :: _, _, hl | _ :: _, [], _, hl => by simp at hl

mutual
/-- Moving a member's body by `d` bytes moves every leaf by `d` bytes and nothing
    else; the leaf locations do not depend on the path. -/
theorem layoutTy_shifted : ∀ (path path' : String) (t : Ty) (base d p : Nat),
    Shifted d (layoutTy path t (base + d) p) (layoutTy path' t base p)
  | path, path', .elem e, base, d, p => by
    simp only [layoutTy]
    exact layoutElem_shifted path path' e base d p
  | path, path', .struct fs, base, d, p => by
    simp only [layoutTy]
    have h := layoutFields_shifted path path' fs (base + wordStart p) d 0
    rw [show base + wordStart p + d = base + d + wordStart p by omega] at h
    exact ⟨h.1, by rw [h.2]⟩
  | path, path', .array dims e, base, d, p => by
    simp only [layoutTy]
    have hl : (elemNames path dims).length = (elemNames path' dims).length := by
      simp [elemNames_length]
    split
    · have h := boolArray_shifted (lastLen dims) (base + wordStart p) d _ _ 0 0 hl
      rw [show base + wordStart p + d = base + d + wordStart p by omega] at h
      exact ⟨h.1, by rw [h.2]⟩
    · have h := elemArray_shifted e (base + wordStart p) d _ _ 0 hl
      rw [show base + wordStart p + d = base + d + wordStart p by omega] at h
      exact ⟨h.1, by rw [h.2]⟩
  | path, path', .structArray dims fs, base, d, p => by
    simp only [layoutTy]
    have hl : (elemNames path dims).length = (elemNames path' dims).length := by
      simp [elemNames_length]
    have h := structArray_shifted (fun n b => layoutFields n fs b 0)
      (fun n b => layoutFields n fs b 0) d
      (fun n n' b => layoutFields_shifted n n' fs b d 0) (base + wordStart p) _ _ 0 hl
    rw [show base + wordStart p + d = base + d + wordStart p by omega] at h
    exact ⟨h.1, by rw [h.2]⟩

theorem layoutFields_shifted : ∀ (pre pre' : String) (fs : Fields) (base d p : Nat),
    Shifted d (layoutFields pre fs (base + d) p) (layoutFields pre' fs base p)
  | _, _, .nil, _, _, _ => by simp [layoutFields, Shifted]
  | pre, pre', .cons name t rest, base, d, p => by
    simp only [layoutFields]
    have ha := layoutTy_shifted (memberPath pre name) (memberPath pre' name) t base d p
    rw [ha.2]
    have hr := layoutFields_shifted pre pre' rest base d (layoutTy (memberPath pre' name) t base p).2
    exact ⟨by simp only [List.map_append, ha.1, hr.1], hr.2⟩
end

theorem wordStart_even (p : Nat) : wordStart p % 2 = 0 := by
  unfold wordStart evenUp; omega

/-- The first even byte at or after the cursor: not before it, at most one byte past
    the byte boundary. -/
theorem wordStart_bounds (p : Nat) : p ≤ 8 * wordStart p ∧ wordStart p ≤ bytesUsed p + 1 := by
  unfold wordStart evenUp bytesUsed; omega

/-- A struct (or UDT) member: its leaves are the leaves of its members laid out on
    their own from byte 0, shifted to the struct's start `wordStart p` (an even
    byte, see `wordStart_even`); the struct then takes an even number of bytes. -/
theorem layoutTy_struct (path : String) (fs : Fields) (base p : Nat) :
    Shifted (base + wordStart p) (layoutTy path (.struct fs) base p)
      ((layoutFields "" fs 0 0).1,
       8 * (wordStart p + evenUp (bytesUsed (layoutFields "" fs 0 0).2))) := by
  have h := layoutFields_shifted path "" fs 0 (base + wordStart p) 0
  rw [Nat.zero_add] at h
  simp only [layoutTy]
  exact ⟨h.1, by rw [h.2]⟩

theorem elemArray_stride (e : Elem) (base : Nat) : ∀ (names : List String) (pos : Nat),
    (elemArray e base names pos).1.map Leaf.byte = List.range' (base + pos) names.length e.size ∧
    (elemArray e base names pos).2 = pos + names.length * e.size ∧
    ∀ l ∈ (elemArray e base names pos).1, l.elem = e ∧ l.bit = none
  | [], pos => by simp [elemArray]
  | n :: ns, pos => by
    have ih := elemArray_stride e base ns (pos + e.size)
    simp only [elemArray, List.map_cons, List.length_cons, List.range'_succ, List.mem_cons]
    refine ⟨?_, ?_, ?_⟩
    · rw [ih.1, Nat.add_assoc]
    · rw [ih.2.1, Nat.succ_mul]; omega
    · intro l hl
      rcases hl with h | h
      · rw [h]; exact ⟨rfl, rfl⟩
      · exact ih.2.2 l h

/-- An array of a non-BOOL elementary type: element `k` (row-major) starts at byte
    `start + k * e.size`, where `start = base + wordStart p` is even; the array takes
    `count dims * e.size` bytes rounded up to even. -/
theorem layoutTy_elemArray (path : String) (dims : Dims) (e : Elem) (base p : Nat)
    (he : e.isBool = false) :
    (layoutTy path (.array dims e) base p).1.map Leaf.byte =
      List.range' (base + wordStart p) (count dims) e.size ∧
    (layoutTy path (.array dims e) base p).2 = 8 * (wordStart p + evenUp (count dims * e.size)) ∧
    ∀ l ∈ (layoutTy path (.array dims e) base p).1, l.elem = e ∧ l.bit = none := by
  have h := elemArray_stride e (base + wordStart p) (elemNames path dims) 0
  simp only [elemNames_length, Nat.add_zero, Nat.zero_add] at h
  simp only [layoutTy, he, Bool.false_eq_true, ite_false]
  exact ⟨h.1, by rw [h.2.1], h.2.2⟩

theorem structArray_stride (inner : String → Nat → List Leaf × Nat) (I : List Leaf) (U : Nat)
    (h : ∀ n b, Shifted b (inner n b) (I, U)) (base : Nat) :
    ∀ (names : List String) (pos : Nat),
    (structArray inner base names pos).1.map Leaf.pos =
      (List.range' pos names.length (evenUp (bytesUsed U))).flatMap
        (fun q => I.map (Leaf.pos ∘ Leaf.shift (base + q))) ∧
    (structArray inner base names pos).2 = pos + names.length * evenUp (bytesUsed U)
  | [], pos => by simp [structArray]
  | n :: ns, pos => by
    have ha := h n (base + pos)
    have ih := structArray_stride inner I U h base ns (pos + evenUp (bytesUsed U))
    simp only [structArray, List.length_cons, List.range'_succ, List.flatMap_cons,
      List.map_append]
    rw [ha.2]
    refine ⟨?_, ?_⟩
    · rw [ha.1, ih.1]
    · rw [ih.2, Nat.succ_mul]; omega

/-- An array of structs (or UDTs): element `k` (row-major) holds the struct's own
    layout from byte 0, shifted to `start + k * stride`, where `start = base +
    wordStart p` is even and `stride` is the struct's size rounded up to even. -/
theorem layoutTy_structArray (path : String) (dims : Dims) (fs : Fields) (base p : Nat) :
    (layoutTy path (.structArray dims fs) base p).1.map Leaf.pos =
      (List.range' 0 (count dims) (evenUp (bytesUsed (layoutFields "" fs 0 0).2))).flatMap
        (fun q => (layoutFields "" fs 0 0).1.map (Leaf.pos ∘ Leaf.shift (base + wordStart p + q))) ∧
    (layoutTy path (.structArray dims fs) base p).2 =
      8 * (wordStart p + evenUp (count dims * evenUp (bytesUsed (layoutFields "" fs 0 0).2))) := by
  have hs : ∀ n b, Shifted b (layoutFields n fs b 0) (layoutFields "" fs 0 0) := by
    intro n b
    have := layoutFields_shifted n "" fs 0 b 0
    rwa [Nat.zero_add] at this
  have h := structArray_stride (fun n b => layoutFields n fs b 0) _ _ hs (base + wordStart p)
    (elemNames path dims) 0
  simp only [elemNames_length, Nat.zero_add] at h
  simp only [layoutTy]
  exact ⟨h.1, by rw [h.2]⟩

/-! ## BOOL packing -/

/-- BOOL packing of an array of BOOL with rows of `cols` elements, from element
    index `k`: an element that starts a row is at bit 0 of a byte, and an element
    that continues a row is at the next bit address after its predecessor. -/
def BoolRows (cols : Nat) : Nat → List Leaf → Prop
  | _, [] => True
  | k, l :: ls =>
    (k % cols = 0 → l.bit = some 0) ∧
    (∀ l' ∈ ls.head?, (k + 1) % cols ≠ 0 → l'.lo = l.lo + 1) ∧
    BoolRows cols (k + 1) ls

theorem boolArray_head (cols base : Nat) (names : List String) (k q : Nat) :
    ∀ l ∈ (boolArray cols base names k q).1.head?, k % cols ≠ 0 → l.lo = 8 * base + q := by
  intro l hl hk
  cases names with
  | nil => simp [boolArray] at hl
  | cons n ns =>
    simp only [boolArray, hk, ite_false, List.head?_cons, Option.mem_def,
      Option.some.injEq] at hl
    subst hl
    simp only [Leaf.lo, Option.getD_some]
    omega

theorem boolArray_rows (cols base : Nat) : ∀ (names : List String) (k q : Nat),
    BoolRows cols k (boolArray cols base names k q).1
  | [], _, _ => by simp [boolArray, BoolRows]
  | n :: ns, k, q => by
    simp only [boolArray, BoolRows]
    refine ⟨?_, ?_, boolArray_rows cols base ns _ _⟩
    · intro hk
      simp only [hk, ite_true, closeBits, Option.some.injEq]
      omega
    · intro l' hl' hk
      rw [boolArray_head cols base ns (k + 1) _ l' hl' hk]
      simp only [Leaf.lo, Option.getD_some]
      omega

/-- An ARRAY OF BOOL is packed: the first element of every row of the last
    dimension is at bit 0 of a byte, and each further element of a row is at the
    next bit address. -/
theorem layoutTy_boolArray (path : String) (dims : Dims) (base p : Nat) :
    BoolRows (lastLen dims) 0 (layoutTy path (.array dims .bool) base p).1 ∧
    ∀ l ∈ (layoutTy path (.array dims .bool) base p).1, l.elem = .bool := by
  simp only [layoutTy, Elem.isBool, ite_true]
  exact ⟨boolArray_rows _ _ _ 0 0, boolArray_bools _ _ _ 0 0⟩

/-- Two BOOL members in a row take consecutive bit addresses; the first is at the cursor. -/
theorem layoutFields_bool_bool (pre a b : String) (rest : Fields) (base p : Nat) :
    ∃ l1 l2 ls,
      (layoutFields pre (.cons a (.elem .bool) (.cons b (.elem .bool) rest)) base p).1 =
        l1 :: l2 :: ls ∧
      l1.lo = 8 * base + p ∧ l2.lo = l1.lo + 1 := by
  simp only [layoutFields, layoutTy, layoutElem, Elem.isBool, ite_true, List.singleton_append]
  refine ⟨_, _, _, rfl, ?_, ?_⟩ <;> simp only [Leaf.lo, Option.getD_some] <;> omega

/-- A non-BOOL elementary member after a BOOL closes the BOOL's byte: it starts on
    a later byte and has no bit. -/
theorem layoutFields_bool_then_elem (pre a b : String) (e : Elem) (he : e.isBool = false)
    (rest : Fields) (base p : Nat) :
    ∃ l1 l2 ls,
      (layoutFields pre (.cons a (.elem .bool) (.cons b (.elem e) rest)) base p).1 =
        l1 :: l2 :: ls ∧
      l1.byte < l2.byte ∧ l2.bit = none := by
  simp only [layoutFields, layoutTy, layoutElem, Elem.isBool_bool, ite_true, he, Bool.false_eq_true,
    ite_false, List.singleton_append]
  refine ⟨_, _, _, rfl, ?_, rfl⟩
  simp only [elemStart, wordStart, evenUp, bytesUsed]
  split <;> omega

/-- A BOOL member after a non-BOOL elementary member starts at bit 0 of the byte
    right after it. -/
theorem layoutFields_elem_then_bool (pre a b : String) (e : Elem) (he : e.isBool = false)
    (rest : Fields) (base p : Nat) :
    ∃ l1 l2 ls,
      (layoutFields pre (.cons a (.elem e) (.cons b (.elem .bool) rest)) base p).1 =
        l1 :: l2 :: ls ∧
      l2.byte = l1.byte + e.size ∧ l2.bit = some 0 := by
  simp only [layoutFields, layoutTy, layoutElem, Elem.isBool_bool, ite_true, he, Bool.false_eq_true,
    ite_false, List.singleton_append]
  refine ⟨_, _, _, rfl, ?_, ?_⟩ <;> simp only [Option.some.injEq] <;> omega

end LeanS7.DbLayout
