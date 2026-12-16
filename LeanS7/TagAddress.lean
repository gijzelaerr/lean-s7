/-!
# Tag addresses

The two address dialects python-snap7's `snap7.tags` parses into a `Tag`:

* PLC4X / STEP 7: `DB1.DBX0.0:BOOL`, `DB1:10:REAL[5]`, `M10.5:BOOL`, `MW20:WORD`;
* nodeS7 / pyS7: `DB1,X0.0`, `DB1,R4`, `DB1,S10.20`, `M10.5`, `IW22`.

`parsePlc4x`, `parseNodeS7` and `parseTag` follow `PLC4XTag.parse`, `NodeS7Tag.parse` and
`parse_tag` (python-snap7 after gijzelaerr/python-snap7#1036) on ASCII input: the same
splits, the same checks and the same datatype text. Input with any other character is
refused here; python-snap7's `str.upper()` and `str.strip()` know more of Unicode.

`renderPlc4x` is `str()` of a PLC4X tag. `parsePlc4x_renderPlc4x`: every well-formed tag
is read back from its PLC4X text. `renderPlc4x_injective` follows: two well-formed tags
never share a text.
-/

namespace LeanS7.TagAddress

/-- The memory areas a tag address names. -/
inductive Area where
  | db
  | marker
  | input
  | output
  deriving DecidableEq, Repr

/-- A parsed tag: the fields of python-snap7's `Tag` that an address sets. The datatype is
    the upper-cased text of the address, as python-snap7 keeps it (`STRING[020]` stays so). -/
structure Tag where
  area : Area
  db : Nat
  offset : Nat
  bit : Nat
  datatype : List Char
  count : Nat
  deriving DecidableEq, Repr

/-! ## Characters -/

/-- The characters `str.strip()` removes that are ASCII. -/
def isSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c' ||
    c == '\x1c' || c == '\x1d' || c == '\x1e' || c == '\x1f'

def isAsciiDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def isAsciiUpper (c : Char) : Bool := 'A' ≤ c && c ≤ 'Z'

/-- ASCII `str.upper()`. -/
def upper (c : Char) : Char := if 'a' ≤ c && c ≤ 'z' then Char.ofNat (c.toNat - 32) else c

def strip (s : List Char) : List Char :=
  ((s.dropWhile isSpace).reverse.dropWhile isSpace).reverse

/-- Python's `s.split(c)`. -/
def splitOn (c : Char) : List Char → List (List Char)
  | [] => [[]]
  | x :: xs =>
    if x = c then [] :: splitOn c xs
    else match splitOn c xs with
      | [] => [[x]]
      | p :: ps => (x :: p) :: ps

/-- Python's `s.split(c, 1)` when `c in s`. -/
def splitFirst (c : Char) : List Char → Option (List Char × List Char)
  | [] => none
  | x :: xs =>
    if x = c then some ([], xs)
    else (splitFirst c xs).map fun (a, b) => (x :: a, b)

/-! ## Numbers -/

def digitValue (c : Char) : Nat := c.toNat - '0'.toNat

/-- The value of a run of digits, most significant first. -/
def digitsValue (s : List Char) : Nat := s.foldl (fun n c => 10 * n + digitValue c) 0

/-- A DB number, offset, bit, length or count: one or more ASCII digits. Leading zeros are
    accepted, as `int()` does. -/
def parseNumber (s : List Char) : Except String Nat :=
  if s ≠ [] ∧ s.all isAsciiDigit then .ok (digitsValue s) else .error "invalid number"

def digitChar (d : Nat) : Char := Char.ofNat ('0'.toNat + d)

/-- The decimal digits of a number, as `str()` writes them. -/
def digits (n : Nat) : List Char :=
  if n < 10 then [digitChar n] else digits (n / 10) ++ [digitChar (n % 10)]
termination_by n
decreasing_by omega

/-! ## Datatypes -/

def stringType : List Char := ['S', 'T', 'R', 'I', 'N', 'G']
def wstringType : List Char := ['W', 'S', 'T', 'R', 'I', 'N', 'G']
def fstringType : List Char := ['F', 'S', 'T', 'R', 'I', 'N', 'G']
def boolType : List Char := ['B', 'O', 'O', 'L']

def textKinds : List (List Char) := [stringType, wstringType, fstringType]

/-- `_TYPE_SIZE`: the types with a fixed size. -/
def fixedSizes : List (List Char × Nat) :=
  [("BOOL", 1), ("BYTE", 1), ("SINT", 1), ("USINT", 1), ("CHAR", 1), ("INT", 2), ("UINT", 2),
   ("WORD", 2), ("WCHAR", 2), ("DATE", 2), ("S5TIME", 2), ("DINT", 4), ("UDINT", 4),
   ("DWORD", 4), ("REAL", 4), ("TIME", 4), ("TOD", 4), ("LINT", 8), ("ULINT", 8), ("LWORD", 8),
   ("LREAL", 8), ("LTIME", 8), ("LTOD", 8), ("LDT", 8), ("DT", 8), ("DTL", 12)].map
    fun (name, size) => (name.toList, size)

/-- `_STRING_RE`: `STRING[n]`, `WSTRING[n]` or `FSTRING[n]`, as kind and length. -/
def textType (datatype : List Char) : Option (List Char × Nat) :=
  match splitFirst '[' datatype with
  | some (kind, rest) =>
    if kind ∈ textKinds ∧ rest.getLast? = some ']' then
      match parseNumber rest.dropLast with
      | .ok length => some (kind, length)
      | .error _ => none
    else none
  | none => none

/-- `Tag.size`: the bytes a tag covers, if its type has a known size. A BOOL array is packed
    bit by bit from the tag's bit on, as in a data block (python-snap7 since
    gijzelaerr/python-snap7#1043). -/
def Tag.size (t : Tag) : Option Nat :=
  match textType t.datatype with
  | some (kind, length) =>
    if kind = fstringType then some (length * t.count)
    else if kind = stringType then some ((2 + length) * t.count)
    else some ((4 + 2 * length) * t.count)
  | none =>
    if t.datatype = boolType then some ((t.bit + t.count + 7) / 8)
    else (fixedSizes.lookup t.datatype).map (· * t.count)

/-- `_parse_type`: `INT` or `INT[5]` as datatype and count. -/
def parseType (typePart : List Char) : Except String (List Char × Nat) := do
  let t := strip typePart
  if '[' ∈ t ∧ t.getLast? = some ']' then
    match splitFirst '[' t with
    | some (base, rest) =>
      let n ← parseNumber rest.dropLast
      if base ∈ textKinds then return (t, 1)
      if n < 1 then throw "array count must be at least 1"
      return (base, n)
    | none => return (t, 1)
  else return (t, 1)

/-! ## PLC4X -/

/-- `_parse_offset`: `10` or `10.5`. -/
def parseOffset (s : List Char) : Except String (Nat × Nat) :=
  if '.' ∈ s then
    match splitOn '.' s with
    | [b, bit] => do return (← parseNumber b, ← parseNumber bit)
    | _ => throw "invalid offset"
  else do return (← parseNumber s, 0)

/-- `_parse_db_address`: `DBX10.5`, `DBB10`, `DBW10` or `DBD10`. -/
def parseDbAddress : List Char → Except String (Nat × Nat)
  | 'D' :: 'B' :: 'X' :: rest => parseOffset rest
  | 'D' :: 'B' :: 'B' :: rest | 'D' :: 'B' :: 'W' :: rest | 'D' :: 'B' :: 'D' :: rest => do
    return (← parseNumber rest, 0)
  | _ => throw "invalid DB address"

/-- `_parse_simple_address`: `10.5`, `10`, `B10`, `W10` or `D10`. -/
def parseSimpleAddress : List Char → Except String (Nat × Nat)
  | 'B' :: rest | 'W' :: rest | 'D' :: rest => do return (← parseNumber rest, 0)
  | s => parseOffset s

/-- `_check_bit`: a bit index only on a BOOL. -/
def checkBit (datatype part : List Char) : Except String Unit :=
  if '.' ∈ part ∧ datatype ≠ boolType then throw "only a BOOL tag takes a bit index" else pure ()

/-- `Tag.__post_init__`: a BOOL's bit is 0 to 7. -/
def checked (t : Tag) : Except String Tag :=
  if t.datatype = boolType ∧ t.bit > 7 then throw "bit index must be 0-7" else pure t

def simpleArea : Char → Option Area
  | 'M' => some .marker
  | 'I' => some .input
  | 'Q' => some .output
  | _ => none

/-- `PLC4XTag.parse`, on stripped and upper-cased input. -/
def parsePlc4xUpper (s : List Char) : Except String Tag := do
  if ':' ∉ s then throw "a PLC4X address needs a type"
  match splitOn ':' s with
  | ['D' :: 'B' :: db, offsetPart, typePart] =>
    let db ← parseNumber db
    let (offset, bit) ← parseOffset offsetPart
    let (datatype, count) ← parseType typePart
    checkBit datatype offsetPart
    checked { area := .db, db, offset, bit, datatype, count }
  | [addr, typePart] =>
    let (datatype, count) ← parseType typePart
    let addr := match addr with
      | '%' :: rest => rest
      | a => a
    match addr with
    | 'D' :: 'B' :: dbAddr =>
      if '.' ∈ dbAddr then
        match splitFirst '.' addr with
        | some (dbPart, addrPart) =>
          let db ← parseNumber (dbPart.drop 2)
          let (offset, bit) ← parseDbAddress addrPart
          checkBit datatype addrPart
          checked { area := .db, db, offset, bit, datatype, count }
        | none => throw "unreachable"
      else throw "unsupported PLC4X address"
    | c :: rest =>
      match simpleArea c with
      | some area =>
        let (offset, bit) ← parseSimpleAddress rest
        checkBit datatype addr
        checked { area, db := 0, offset, bit, datatype, count }
      | none => throw "unsupported PLC4X address"
    | [] => throw "unsupported PLC4X address"
  | _ => throw "invalid PLC4X address"

/-- Only ASCII input is modelled. -/
def ascii (s : List Char) : Except String Unit :=
  if s.all (·.toNat < 128) then pure () else throw "not ASCII"

def parsePlc4x (s : List Char) : Except String Tag := do
  ascii s
  parsePlc4xUpper ((strip s).map upper)

/-! ## nodeS7 -/

/-- `_NODES7_TYPECODES`. -/
def nodeS7Types : List (List Char × List Char) :=
  [("USINT", "USINT"), ("SINT", "SINT"), ("ULI", "ULINT"), ("LI", "LINT"), ("LW", "LWORD"),
   ("LR", "LREAL"), ("WS", "WSTRING"), ("DI", "DINT"), ("DW", "DWORD"), ("X", "BOOL"),
   ("B", "BYTE"), ("C", "CHAR"), ("I", "INT"), ("W", "WORD"), ("D", "DWORD"), ("R", "REAL"),
   ("S", "STRING")].map fun (code, name) => (code.toList, name.toList)

/-- `_nodes7_typecode_to_type`: datatype, bit and count. -/
def nodeS7Type (code : List Char) (trailing : Option (List Char)) : Except String (List Char × Nat × Nat) :=
  match nodeS7Types.lookup code with
  | none => throw "unknown nodeS7 typecode"
  | some datatype =>
    if datatype = boolType then
      match trailing with
      | some bit => do return (boolType, ← parseNumber bit, 1)
      | none => throw "a nodeS7 BOOL needs a bit"
    else if datatype = stringType ∨ datatype = wstringType then
      match trailing with
      | some length => do return (datatype ++ '[' :: digits (← parseNumber length) ++ [']'], 0, 1)
      | none => throw "a nodeS7 string needs a length"
    else match trailing with
      | some _ => throw "this nodeS7 type takes no suffix"
      | none => return (datatype, 0, 1)

/-- The regex tail `([0-9]+)(?:\.([0-9]+))?\Z`: offset and optional suffix. -/
def offsetAndSuffix (s : List Char) : Option (List Char × Option (List Char)) :=
  match splitOn '.' s with
  | [offset] => if offset ≠ [] ∧ offset.all isAsciiDigit then some (offset, none) else none
  | [offset, suffix] =>
    if offset ≠ [] ∧ offset.all isAsciiDigit ∧ suffix ≠ [] ∧ suffix.all isAsciiDigit
    then some (offset, some suffix) else none
  | _ => none

def nodeS7Area : Char → Option Area
  | 'M' => some .marker
  | 'I' | 'E' => some .input
  | 'Q' | 'A' => some .output
  | _ => none

/-- `NodeS7Tag.parse`, on stripped and upper-cased input. -/
def parseNodeS7Upper (s : List Char) : Except String Tag := do
  let s := match s with
    | '%' :: rest => rest
    | a => a
  match s with
  | 'D' :: 'B' :: rest =>
    if ',' ∈ rest then
      -- ^DB([0-9]+),([A-Z]+)([0-9]+)(?:\.([0-9]+))?\Z
      match splitFirst ',' rest with
      | some (db, tail) =>
        let code := tail.takeWhile isAsciiUpper
        if db = [] ∨ ¬ db.all isAsciiDigit ∨ code = [] then throw "invalid nodeS7 DB address"
        match offsetAndSuffix (tail.dropWhile isAsciiUpper) with
        | some (offset, trailing) =>
          let (datatype, bit, count) ← nodeS7Type code trailing
          checked { area := .db, db := digitsValue db, offset := digitsValue offset, bit, datatype, count }
        | none => throw "invalid nodeS7 DB address"
      | none => throw "unreachable"
    else areaForm s
  | _ => areaForm s
where
  /-- ^([MIQEA])([A-Z]*)([0-9]+)(?:\.([0-9]+))?\Z -/
  areaForm (s : List Char) : Except String Tag :=
    match s with
    | c :: tail =>
      match nodeS7Area c, offsetAndSuffix (tail.dropWhile isAsciiUpper) with
      | some area, some (offset, trailing) =>
        let code := tail.takeWhile isAsciiUpper
        if code = [] then
          match trailing with
          | some bit => checked { area, db := 0, offset := digitsValue offset, bit := digitsValue bit,
                                  datatype := boolType, count := 1 }
          | none => throw "a bare nodeS7 address needs a bit"
        else do
          let (datatype, bit, count) ← nodeS7Type code trailing
          checked { area, db := 0, offset := digitsValue offset, bit, datatype, count }
      | _, _ => throw "invalid nodeS7 address"
    | [] => throw "invalid nodeS7 address"

def parseNodeS7 (s : List Char) : Except String Tag := do
  ascii s
  parseNodeS7Upper ((strip s).map upper)

/-! ## Dialect dispatch -/

/-- The dialect `parse_tag` picked. -/
inductive Dialect where
  | plc4x
  | nodeS7
  deriving DecidableEq, Repr

/-- The dialect `parse_tag` picks: a comma selects nodeS7, a colon PLC4X, and anything else
    nodeS7 outside strict mode. -/
def parseDialect (s : List Char) (strict : Bool) : Except String (Dialect × Tag) :=
  let t := strip s
  if ',' ∈ t then (Dialect.nodeS7, ·) <$> parseNodeS7 t
  else if ':' ∈ t then (Dialect.plc4x, ·) <$> parsePlc4x t
  else if strict then throw "ambiguous tag syntax"
  else (Dialect.nodeS7, ·) <$> parseNodeS7 t

/-- `parse_tag`: strict mode also refuses a type without a known size. -/
def parseTag (s : List Char) (strict : Bool) : Except String (Dialect × Tag) := do
  let r ← parseDialect s strict
  if strict && r.2.size.isNone then throw "type with no known size"
  return r

/-! ## Rendering -/

def areaPrefix : Area → List Char
  | .db => ['D', 'B']
  | .marker => ['M']
  | .input => ['I']
  | .output => ['Q']

/-- The type after the address: the datatype, with `[count]` for an array. -/
def typePartOf (datatype : List Char) (count : Nat) : List Char :=
  if (textType datatype).isSome then datatype
  else if count > 1 then datatype ++ '[' :: (digits count ++ [']'])
  else datatype

def typePart (t : Tag) : List Char := typePartOf t.datatype t.count

/-- `_render_plc4x`. -/
def renderPlc4x (t : Tag) : List Char :=
  let typePart := typePart t
  match t.area with
  | .db =>
    if t.datatype = boolType then
      ['D', 'B'] ++ digits t.db ++ ['.', 'D', 'B', 'X'] ++ digits t.offset ++ '.' :: digits t.bit ++ ':' :: boolType
    else ['D', 'B'] ++ digits t.db ++ ':' :: digits t.offset ++ ':' :: typePart
  | area =>
    if t.datatype = boolType then
      areaPrefix area ++ digits t.offset ++ '.' :: digits t.bit ++ ':' :: boolType
    else areaPrefix area ++ digits t.offset ++ ':' :: typePart

/-! ## Round trip -/

theorem digitChar_lt (d : Nat) (h : d < 10) :
    isAsciiDigit (digitChar d) = true ∧ digitValue (digitChar d) = d ∧ (digitChar d).toNat < 128 := by
  match d, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => decide

theorem digits_char : ∀ (n : Nat), ∀ c ∈ digits n, ∃ d, d < 10 ∧ c = digitChar d := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro c hc
    rw [digits] at hc
    split at hc
    · simp at hc; exact ⟨n, by omega, hc⟩
    · simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | hc
      · exact ih (n / 10) (by omega) c hc
      · exact ⟨n % 10, Nat.mod_lt _ (by omega), hc⟩

theorem digits_digit (n : Nat) : ∀ c ∈ digits n, isAsciiDigit c = true := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := digits_char n c hc
  exact (digitChar_lt d hd).1

theorem digits_ne_nil (n : Nat) : digits n ≠ [] := by
  rw [digits]; split <;> simp

theorem digitsValue_digits : ∀ (n : Nat), digitsValue (digits n) = n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [digits]
    split
    · simp [digitsValue, (digitChar_lt n (by omega)).2.1]
    · have h := ih (n / 10) (by omega)
      simp only [digitsValue, List.foldl_append, List.foldl_cons, List.foldl_nil] at h ⊢
      rw [h, (digitChar_lt (n % 10) (Nat.mod_lt _ (by omega))).2.1]
      omega

theorem parseNumber_digits (n : Nat) : parseNumber (digits n) = .ok n := by
  have hall : (digits n).all isAsciiDigit = true := List.all_eq_true.mpr (digits_digit n)
  simp [parseNumber, digits_ne_nil, hall, digitsValue_digits]

/-- A digit is none of the separators. -/
theorem not_mem_digits (n : Nat) (c : Char) (hc : isAsciiDigit c = false) : c ∉ digits n := by
  intro h
  rw [digits_digit n c h] at hc
  contradiction

theorem splitOn_of_not_mem (c : Char) : ∀ (a : List Char), c ∉ a → splitOn c a = [a]
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.mem_cons, not_or] at h
    simp [splitOn, Ne.symm h.1, splitOn_of_not_mem c xs h.2]

theorem splitOn_append (c : Char) (b : List Char) : ∀ (a : List Char), c ∉ a →
    splitOn c (a ++ c :: b) = a :: splitOn c b
  | [], _ => by simp [splitOn]
  | x :: xs, h => by
    simp only [List.mem_cons, not_or] at h
    simp [splitOn, Ne.symm h.1, splitOn_append c b xs h.2]

theorem splitFirst_append (c : Char) (b : List Char) : ∀ (a : List Char), c ∉ a →
    splitFirst c (a ++ c :: b) = some (a, b)
  | [], _ => by simp [splitFirst]
  | x :: xs, h => by
    simp only [List.mem_cons, not_or] at h
    simp [splitFirst, Ne.symm h.1, splitFirst_append c b xs h.2]

theorem dropWhile_of_head (p : Char → Bool) (s : List Char) (h : ∀ c, s.head? = some c → p c = false) :
    s.dropWhile p = s := by
  cases s with
  | nil => rfl
  | cons x xs => simp [List.dropWhile, h x rfl]

theorem strip_of_ends (s : List Char) (hhead : ∀ c, s.head? = some c → isSpace c = false)
    (hlast : ∀ c, s.reverse.head? = some c → isSpace c = false) : strip s = s := by
  rw [strip, dropWhile_of_head _ s hhead, dropWhile_of_head _ s.reverse hlast, List.reverse_reverse]

theorem map_upper_of (s : List Char) (h : ∀ c ∈ s, ¬ ('a' ≤ c ∧ c ≤ 'z')) : s.map upper = s := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih (fun c hc => h c (by simp [hc]))
    simp only [List.map_cons, hxs, upper]
    have : ('a' ≤ x && x ≤ 'z') = false := by simpa [Bool.and_eq_true] using hx
    simp [this]

/-- The characters of a type name. -/
def nameChar (c : Char) : Bool := isAsciiUpper c || isAsciiDigit c || c == '_'

/-- The datatype of a well-formed tag: a type name, or a string type and its length. -/
inductive DatatypeForm : List Char → Prop
  | name (n : List Char) : n ≠ [] → (∀ c ∈ n, nameChar c = true) → DatatypeForm n
  | text (kind : List Char) (length : Nat) : kind ∈ textKinds → DatatypeForm (kind ++ '[' :: (digits length ++ [']']))

/-- What a tag needs for its PLC4X text to read back as itself: a BOOL has one bit 0 to 7,
    other types none; an array has at least one element and is not of a string type; only
    a data block has a DB number. -/
structure WellFormed (t : Tag) : Prop where
  datatype : DatatypeForm t.datatype
  count : 1 ≤ t.count
  array : 1 < t.count → t.datatype ∉ textKinds ∧ (textType t.datatype).isNone
  bool : t.datatype = boolType → t.bit ≤ 7 ∧ t.count = 1
  notBool : t.datatype ≠ boolType → t.bit = 0
  db : t.area ≠ .db → t.db = 0

/-- The characters a rendered address is made of. -/
def renderChar (c : Char) : Bool :=
  isAsciiUpper c || isAsciiDigit c || c == '_' || c == '.' || c == ':' || c == '[' || c == ']'

theorem char_toNat_eq (c d : Char) (h : c = d) : c.toNat = d.toNat := by rw [h]

theorem renderChar_spec (c : Char) (h : renderChar c = true) :
    isSpace c = false ∧ c.toNat < 128 ∧ ¬ ('a' ≤ c ∧ c ≤ 'z') := by
  have hrange : (65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨ (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨ c.toNat = 95 ∨
      c.toNat = 46 ∨ c.toNat = 58 ∨ c.toNat = 91 ∨ c.toNat = 93 := by
    simp only [renderChar, isAsciiUpper, isAsciiDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq, Char.le_def] at h
    rcases h with ((((((⟨h1, h2⟩ | ⟨h1, h2⟩) | h) | h) | h) | h) | h)
    · left; exact ⟨h1, h2⟩
    · right; left; exact ⟨h1, h2⟩
    all_goals (have := char_toNat_eq _ _ h; simp at this; omega)
  refine ⟨?_, by omega, ?_⟩
  · cases hs : isSpace c
    · rfl
    · simp only [isSpace, Bool.or_eq_true, beq_iff_eq] at hs
      exfalso
      rcases hs with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
        (have := char_toNat_eq _ _ h; simp at this; omega)
  · intro ⟨h1, h2⟩
    simp only [Char.le_def, UInt32.le_iff_toNat_le] at h1 h2
    have : c.toNat = c.val.toNat := rfl
    have ha : ('a' : Char).val.toNat = 97 := rfl
    have hz : ('z' : Char).val.toNat = 122 := rfl
    omega

theorem splitFirst_of_not_mem (c : Char) : ∀ (a : List Char), c ∉ a → splitFirst c a = none
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.mem_cons, not_or] at h
    simp [splitFirst, Ne.symm h.1, splitFirst_of_not_mem c xs h.2]

theorem nameChar_renderChar (c : Char) (h : nameChar c = true) : renderChar c = true := by
  simp only [nameChar, Bool.or_eq_true] at h
  simp only [renderChar, Bool.or_eq_true]
  rcases h with (h | h) | h <;> simp [h]

theorem digit_renderChar (c : Char) (h : isAsciiDigit c = true) : renderChar c = true := by
  simp [renderChar, h]

theorem nameChar_not (n : List Char) (hn : ∀ c ∈ n, nameChar c = true) (c : Char) (hc : nameChar c = false) :
    c ∉ n := fun h => by rw [hn c h] at hc; contradiction

theorem textKinds_chars : ∀ k ∈ textKinds, (∀ c ∈ k, renderChar c = true) ∧ '[' ∉ k ∧ k ≠ [] := by
  decide

theorem textType_name (n : List Char) (hn : ∀ c ∈ n, nameChar c = true) : textType n = none := by
  simp [textType, splitFirst_of_not_mem '[' n (nameChar_not n hn '[' (by decide))]

theorem dropLast_close (l : List Char) : (l ++ [']']).dropLast = l := by simp

theorem textType_text (kind : List Char) (length : Nat) (hk : kind ∈ textKinds) :
    textType (kind ++ '[' :: (digits length ++ [']'])) = some (kind, length) := by
  have ⟨_, hb, _⟩ := textKinds_chars kind hk
  simp [textType, splitFirst_append '[' _ kind hb, hk, parseNumber_digits]

theorem datatype_chars (d : List Char) (h : DatatypeForm d) : ∀ c ∈ d, renderChar c = true := by
  cases h with
  | name n _ hn => exact fun c hc => nameChar_renderChar c (hn c hc)
  | text kind length hk =>
    intro c hc
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with hc | hc | hc | hc
    · exact (textKinds_chars kind hk).1 c hc
    · subst hc; decide
    · exact digit_renderChar c (digits_digit length c hc)
    · subst hc; decide

theorem typePartOf_chars (d : List Char) (n : Nat) (hd : DatatypeForm d) :
    ∀ c ∈ typePartOf d n, renderChar c = true := by
  have hd := datatype_chars d hd
  intro c hc
  unfold typePartOf at hc
  split at hc
  · exact hd c hc
  · split at hc
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with hc | hc | hc | hc
      · exact hd c hc
      · subst hc; decide
      · exact digit_renderChar c (digits_digit _ c hc)
      · subst hc; decide
    · exact hd c hc

theorem strip_render (s : List Char) (hs : ∀ c ∈ s, renderChar c = true) : strip s = s := by
  apply strip_of_ends
  · intro c hc; exact (renderChar_spec c (hs c (List.mem_of_head? hc))).1
  · intro c hc; exact (renderChar_spec c (hs c (List.mem_reverse.mp (List.mem_of_head? hc)))).1

theorem getLast?_close (a : Char) (l : List Char) : (a :: (l ++ [']'])).getLast? = some ']' := by
  rw [← List.cons_append, List.getLast?_append]; simp

theorem parseType_typePartOf (d : List Char) (n : Nat) (hd : DatatypeForm d) (hn : 1 ≤ n)
    (harr : 1 < n → d ∉ textKinds ∧ (textType d).isNone) :
    parseType (typePartOf d n) = .ok (d, n) := by
  have hs := strip_render _ (typePartOf_chars d n hd)
  match d, hd with
  | _, .name m hm hchars =>
    have htt := textType_name m hchars
    have hnb : '[' ∉ m := nameChar_not m hchars '[' (by decide)
    by_cases h1 : 1 < n
    · have htp : typePartOf m n = m ++ '[' :: (digits n ++ [']']) := by simp [typePartOf, htt, h1]
      rw [htp] at hs ⊢
      simp only [parseType, hs]
      rw [splitFirst_append '[' _ m hnb]
      have hn0 : n ≠ 0 := by omega
      simp [parseNumber_digits, (harr h1).1, getLast?_close]
      simp [bind, Except.bind, hn0]; rfl
    · have htp : typePartOf m n = m := by simp [typePartOf, htt, h1]
      have hn1 : n = 1 := by omega
      rw [htp] at hs ⊢
      simp [parseType, hs, hnb, hn1]; rfl
  | _, .text kind length hk =>
    have htt := textType_text kind length hk
    have ⟨_, hb, _⟩ := textKinds_chars kind hk
    have hn1 : n = 1 := by
      by_cases h1 : 1 < n
      · have := (harr h1).2; simp [htt] at this
      · omega
    have htp : typePartOf (kind ++ '[' :: (digits length ++ [']'])) n = kind ++ '[' :: (digits length ++ [']']) := by
      simp [typePartOf, htt]
    rw [htp] at hs ⊢
    simp only [parseType, hs]
    rw [splitFirst_append '[' _ kind hb]
    simp [parseNumber_digits, hk, hn1, getLast?_close]; rfl

theorem splitOn_ne_nil (c : Char) : ∀ (s : List Char), splitOn c s ≠ []
  | [] => by simp [splitOn]
  | x :: xs => by
    unfold splitOn
    split
    · simp
    · have := splitOn_ne_nil c xs
      split <;> simp_all

theorem splitOn_append_of_not_mem (c : Char) (b : List Char) : ∀ (a : List Char), c ∉ a →
    splitOn c (a ++ b) = (a ++ (splitOn c b).headD []) :: (splitOn c b).tail
  | [], _ => by
    have := splitOn_ne_nil c b
    cases h : splitOn c b with
    | nil => exact absurd h this
    | cons p ps => simp [h]
  | x :: xs, h => by
    simp only [List.mem_cons, not_or] at h
    have ih := splitOn_append_of_not_mem c b xs h.2
    simp only [List.cons_append, splitOn, Ne.symm h.1, ite_false, ih]

theorem splitFirst_append_of_not_mem (c : Char) (b : List Char) : ∀ (a : List Char), c ∉ a →
    splitFirst c (a ++ b) = (splitFirst c b).map fun (x, y) => (a ++ x, y)
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [List.cons_append, splitFirst, Ne.symm h.1, ite_false, splitFirst_append_of_not_mem c b xs h.2,
      Option.map_map]
    rfl

theorem sep_not_mem_digits (n : Nat) : ':' ∉ digits n ∧ '.' ∉ digits n ∧ '[' ∉ digits n ∧ ',' ∉ digits n :=
  ⟨not_mem_digits n _ (by decide), not_mem_digits n _ (by decide), not_mem_digits n _ (by decide),
    not_mem_digits n _ (by decide)⟩

theorem parseType_bool : parseType boolType = .ok (boolType, 1) := rfl
theorem splitOn_bool : splitOn ':' boolType = [boolType] := rfl

theorem parsePlc4xUpper_db_bool (db offset bit : Nat) (hbit : bit ≤ 7) :
    parsePlc4xUpper (['D', 'B'] ++ digits db ++ ['.', 'D', 'B', 'X'] ++ digits offset ++ '.' :: digits bit ++ ':' :: boolType)
      = .ok { area := .db, db, offset, bit, datatype := boolType, count := 1 } := by
  have hdb := sep_not_mem_digits db
  have hoff := sep_not_mem_digits offset
  have hb := sep_not_mem_digits bit
  simp [parsePlc4xUpper, splitOn_append_of_not_mem, splitFirst_append_of_not_mem, hdb, hoff, hb, splitOn,
    splitFirst, parseType_bool, splitOn_bool]
  simp [bind, Except.bind, parseNumber_digits, parseDbAddress, parseOffset, splitOn_append_of_not_mem, hoff, hb,
    splitOn_of_not_mem, checkBit, checked, hbit, pure, Except.pure, splitOn, parseNumber_digits]

theorem typePartOf_no_sep (d : List Char) (n : Nat) (hd : DatatypeForm d) :
    ':' ∉ typePartOf d n ∧ '.' ∉ typePartOf d n := by
  have key : ∀ c ∈ typePartOf d n, nameChar c = true ∨ c = '[' ∨ c = ']' := by
    have hname : ∀ c ∈ d, nameChar c = true ∨ c = '[' ∨ c = ']' := by
      cases hd with
      | name m _ hm => exact fun c hc => Or.inl (hm c hc)
      | text kind length hk =>
        intro c hc
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with hc | hc | hc | hc
        · left
          have : ∀ k ∈ textKinds, ∀ c ∈ k, nameChar c = true := by decide
          exact this kind hk c hc
        · right; left; exact hc
        · left; simp [nameChar, digits_digit length c hc]
        · right; right; exact hc
    intro c hc
    unfold typePartOf at hc
    split at hc
    · exact hname c hc
    · split at hc
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with hc | hc | hc | hc
        · exact hname c hc
        · right; left; exact hc
        · left; simp [nameChar, digits_digit _ c hc]
        · right; right; exact hc
      · exact hname c hc
  constructor
  · intro h; rcases key ':' h with h | h | h <;> revert h <;> decide
  · intro h; rcases key '.' h with h | h | h <;> revert h <;> decide

theorem parseSimpleAddress_of_digits (n : Nat) (rest : List Char) :
    parseSimpleAddress (digits n ++ rest) = parseOffset (digits n ++ rest) := by
  have hne := digits_ne_nil n
  have hd := digits_digit n
  cases h : digits n with
  | nil => exact absurd h hne
  | cons x xs =>
    have hx : isAsciiDigit x = true := hd x (by simp [h])
    unfold parseSimpleAddress
    split
    · rename_i r heq; simp at heq; rw [heq.1] at hx; contradiction
    · rename_i r heq; simp at heq; rw [heq.1] at hx; contradiction
    · rename_i r heq; simp at heq; rw [heq.1] at hx; contradiction
    · rfl

theorem parseOffset_digits (n : Nat) : parseOffset (digits n) = .ok (n, 0) := by
  simp [parseOffset, (sep_not_mem_digits n).2.1, parseNumber_digits]; rfl

theorem parseOffset_digits_bit (n b : Nat) : parseOffset (digits n ++ '.' :: digits b) = .ok (n, b) := by
  have h1 := sep_not_mem_digits n
  have h2 := sep_not_mem_digits b
  simp [parseOffset, splitOn_append_of_not_mem, splitOn_of_not_mem, splitOn, h1, h2, parseNumber_digits,
    bind, Except.bind]; rfl

theorem parsePlc4xUpper_db (db offset : Nat) (d : List Char) (n : Nat) (hd : DatatypeForm d) (hn : 1 ≤ n)
    (harr : 1 < n → d ∉ textKinds ∧ (textType d).isNone) (hnb : d ≠ boolType) :
    parsePlc4xUpper (['D', 'B'] ++ digits db ++ ':' :: digits offset ++ ':' :: typePartOf d n)
      = .ok { area := .db, db, offset, bit := 0, datatype := d, count := n } := by
  have hdb := sep_not_mem_digits db
  have hoff := sep_not_mem_digits offset
  have ht := typePartOf_no_sep d n hd
  have hpt := parseType_typePartOf d n hd hn harr
  simp [parsePlc4xUpper, splitOn_append_of_not_mem, splitOn_of_not_mem, hdb, hoff, ht, splitOn,
    parseNumber_digits, parseOffset_digits, hpt, bind, Except.bind, checkBit, checked, hnb, pure, Except.pure]

theorem parsePlc4xUpper_area_bool (area : Area) (harea : area ≠ .db) (offset bit : Nat) (hbit : bit ≤ 7) :
    parsePlc4xUpper (areaPrefix area ++ digits offset ++ '.' :: digits bit ++ ':' :: boolType)
      = .ok { area, db := 0, offset, bit, datatype := boolType, count := 1 } := by
  have hoff := sep_not_mem_digits offset
  have hb := sep_not_mem_digits bit
  have hso := parseSimpleAddress_of_digits offset ('.' :: digits bit)
  have hpo := parseOffset_digits_bit offset bit
  cases area with
  | db => exact absurd rfl harea
  | marker | input | output =>
    simp [parsePlc4xUpper, areaPrefix, splitOn_append_of_not_mem, splitOn_of_not_mem, hoff, hb, splitOn,
      splitOn_bool, parseType_bool, simpleArea, hso, hpo, bind, Except.bind, checkBit, checked, hbit, pure,
      Except.pure]

theorem parsePlc4xUpper_area (area : Area) (harea : area ≠ .db) (offset : Nat) (d : List Char) (n : Nat)
    (hd : DatatypeForm d) (hn : 1 ≤ n) (harr : 1 < n → d ∉ textKinds ∧ (textType d).isNone) (hnb : d ≠ boolType) :
    parsePlc4xUpper (areaPrefix area ++ digits offset ++ ':' :: typePartOf d n)
      = .ok { area, db := 0, offset, bit := 0, datatype := d, count := n } := by
  have hoff := sep_not_mem_digits offset
  have ht := typePartOf_no_sep d n hd
  have hpt := parseType_typePartOf d n hd hn harr
  have hso := parseSimpleAddress_of_digits offset []
  simp only [List.append_nil] at hso
  have hpo := parseOffset_digits offset
  cases area with
  | db => exact absurd rfl harea
  | marker | input | output =>
    simp [parsePlc4xUpper, areaPrefix, splitOn_append_of_not_mem, splitOn_of_not_mem, hoff, ht, splitOn,
      hpt, simpleArea, hso, hpo, bind, Except.bind, checkBit, checked, hnb, pure, Except.pure]

theorem parsePlc4x_of_chars (s : List Char) (hs : ∀ c ∈ s, renderChar c = true) :
    parsePlc4x s = parsePlc4xUpper s := by
  have hascii : s.all (·.toNat < 128) = true :=
    List.all_eq_true.mpr fun c hc => by simpa using (renderChar_spec c (hs c hc)).2.1
  have hupper : s.map upper = s := map_upper_of s fun c hc => (renderChar_spec c (hs c hc)).2.2
  simp [parsePlc4x, ascii, hascii, strip_render s hs, hupper, bind, Except.bind, pure, Except.pure]

theorem renderPlc4x_chars (t : Tag) (hw : WellFormed t) : ∀ c ∈ renderPlc4x t, renderChar c = true := by
  have hdig : ∀ n, ∀ x ∈ digits n, renderChar x = true := fun n c hc => digit_renderChar c (digits_digit n c hc)
  have htp : ∀ x ∈ typePart t, renderChar x = true := typePartOf_chars t.datatype t.count hw.datatype
  have hl : renderChar 'D' = true ∧ renderChar 'B' = true ∧ renderChar 'X' = true ∧ renderChar '.' = true ∧
      renderChar ':' = true ∧ renderChar 'O' = true ∧ renderChar 'L' = true ∧ renderChar 'M' = true ∧
      renderChar 'I' = true ∧ renderChar 'Q' = true := by decide
  obtain ⟨area, db, offset, bit, datatype, count⟩ := t
  cases area <;> by_cases hb : datatype = boolType <;>
    simp_all [renderPlc4x, areaPrefix, boolType, List.mem_append, List.mem_cons, or_imp, forall_and] <;>
    (repeat' constructor) <;> first | exact hdig _ | exact htp

theorem renderPlc4x_area (t : Tag) (h : t.area ≠ .db) : renderPlc4x t =
    if t.datatype = boolType then areaPrefix t.area ++ digits t.offset ++ '.' :: digits t.bit ++ ':' :: boolType
    else areaPrefix t.area ++ digits t.offset ++ ':' :: typePart t := by
  obtain ⟨area, _, _, _, _, _⟩ := t
  cases area <;> simp_all [renderPlc4x]

/-- Every well-formed tag reads back from its PLC4X text. -/
theorem parsePlc4x_renderPlc4x (t : Tag) (hw : WellFormed t) : parsePlc4x (renderPlc4x t) = .ok t := by
  rw [parsePlc4x_of_chars _ (renderPlc4x_chars t hw)]
  obtain ⟨hd, hn, harr, hbool, hnot, hdb⟩ := hw
  by_cases harea : t.area = .db
  · obtain ⟨area, db, offset, bit, datatype, count⟩ := t
    simp only at harea hd hn harr hbool hnot hdb
    subst harea
    by_cases hb : datatype = boolType
    · obtain ⟨hbit, hc⟩ := hbool hb
      subst hb hc
      simpa [renderPlc4x] using parsePlc4xUpper_db_bool db offset bit hbit
    · have hbit := hnot hb
      subst hbit
      simpa [renderPlc4x, typePart, hb] using parsePlc4xUpper_db db offset datatype count hd hn harr hb
  · rw [renderPlc4x_area t harea]
    obtain ⟨area, db, offset, bit, datatype, count⟩ := t
    simp only at harea hd hn harr hbool hnot hdb ⊢
    have h0 := hdb harea
    subst h0
    by_cases hb : datatype = boolType
    · obtain ⟨hbit, hc⟩ := hbool hb
      subst hb hc
      simpa using parsePlc4xUpper_area_bool area harea offset bit hbit
    · have hbit := hnot hb
      subst hbit
      simpa [typePart, hb] using parsePlc4xUpper_area area harea offset datatype count hd hn harr hb

/-- Two well-formed tags never share a PLC4X text. -/
theorem renderPlc4x_injective (t u : Tag) (ht : WellFormed t) (hu : WellFormed u)
    (h : renderPlc4x t = renderPlc4x u) : t = u := by
  have h1 := parsePlc4x_renderPlc4x t ht
  rw [h, parsePlc4x_renderPlc4x u hu] at h1
  cases h1; rfl

/-- A number in an address is exactly a non-empty run of ASCII digits: no sign, separator,
    space or other digit (gijzelaerr/python-snap7#1036). -/
theorem parseNumber_ok_iff (s : List Char) (n : Nat) :
    parseNumber s = .ok n ↔ s ≠ [] ∧ (∀ c ∈ s, isAsciiDigit c = true) ∧ digitsValue s = n := by
  unfold parseNumber
  by_cases h : s ≠ [] ∧ s.all isAsciiDigit = true
  · rw [if_pos h]
    simp only [Except.ok.injEq]
    exact ⟨fun e => ⟨h.1, List.all_eq_true.mp h.2, e⟩, fun e => e.2.2⟩
  · rw [if_neg h]
    simp only [reduceCtorEq, false_iff]
    exact fun ⟨h1, h2, _⟩ => h ⟨h1, List.all_eq_true.mpr h2⟩

/-- In strict mode an accepted tag has a known size. -/
theorem parseTag_strict_size (s : List Char) (d : Dialect) (t : Tag) (h : parseTag s true = .ok (d, t)) :
    t.size.isSome := by
  unfold parseTag at h
  cases hm : parseDialect s true with
  | error e => simp [hm, bind, Except.bind] at h
  | ok r =>
    simp only [hm, bind, Except.bind, Bool.true_and] at h
    by_cases hs : r.2.size.isNone
    · simp [hs, throw, throwThe, MonadExceptOf.throw] at h
    · have hf : r.2.size.isNone = false := by cases hsz : r.2.size <;> simp_all
      simp only [hf, pure, Except.pure] at h
      simp at h
      subst h
      cases hsz : t.size <;> simp_all

end LeanS7.TagAddress
