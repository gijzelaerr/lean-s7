import LeanS7.TagAddress

/-!
# nodeS7 rendering

`renderNodeS7` is `str()` of a nodeS7 tag in python-snap7 (`_render_nodes7`): `DB1,X0.3`,
`DB1,I4`, `DB1,S10.20`, `M7.1`, `MW20`, `IB3`.

nodeS7 names fewer types than PLC4X: only those with a typecode (`_TYPE_TO_NODES7_CODE`),
BOOL, STRING and WSTRING, and no arrays. On those `parseNodeS7_renderNodeS7` proves that the
text reads back as the same tag. Since gijzelaerr/python-snap7#1054, `_render_nodes7` refuses
the rest (it wrote the datatype's own name as the typecode, `WS` for an FSTRING and dropped an
array's count, text that did not read back). `renderNodeS7?` is that renderer: it refuses
exactly the tags `nodeS7Nameable` (python-snap7's `_nodes7_name_error`) refuses, and whatever
it writes reads back as the same tag (`parseNodeS7_renderNodeS7?`).
-/

namespace LeanS7.TagAddress

/-- `_TYPE_TO_NODES7_CODE` without BOOL. -/
def nodeS7Codes : List (List Char × List Char) :=
  [("BYTE", "B"), ("CHAR", "C"), ("SINT", "SINT"), ("USINT", "USINT"), ("INT", "I"), ("WORD", "W"),
   ("DINT", "DI"), ("DWORD", "DW"), ("REAL", "R"), ("LREAL", "LR"), ("LINT", "LI"), ("ULINT", "ULI"),
   ("LWORD", "LW")].map fun (name, code) => (name.toList, code.toList)

/-- The length of a string type as written (`_STRING_RE`'s second group): `020` stays `020`. -/
def lengthText (datatype : List Char) : List Char :=
  match splitFirst '[' datatype with
  | some (_, rest) => rest.dropLast
  | none => []

/-- What follows the area or the DB's comma. -/
def nodeS7Body (t : Tag) : List Char :=
  if t.datatype = boolType then
    (if t.area = .db then ['X'] else []) ++ digits t.offset ++ '.' :: digits t.bit
  else match textType t.datatype with
    | some (kind, _) =>
      (if kind = stringType then ['S'] else ['W', 'S']) ++ digits t.offset ++ '.' :: lengthText t.datatype
    | none => (nodeS7Codes.lookup t.datatype).getD t.datatype ++ digits t.offset

/-- `_render_nodes7`. -/
def renderNodeS7 (t : Tag) : List Char :=
  match t.area with
  | .db => ['D', 'B'] ++ digits t.db ++ ',' :: nodeS7Body t
  | area => areaPrefix area ++ nodeS7Body t

/-- The tags nodeS7 can name: a BOOL bit 0 to 7, a type with a typecode, or a STRING or
    WSTRING; one element; a DB number only in a data block. -/
inductive NodeS7Type : List Char → Nat → Prop
  | bool (bit : Nat) : bit ≤ 7 → NodeS7Type boolType bit
  | code (d c : List Char) : (d, c) ∈ nodeS7Codes → NodeS7Type d 0
  | string (length : Nat) : NodeS7Type (stringType ++ '[' :: (digits length ++ [']'])) 0
  | wstring (length : Nat) : NodeS7Type (wstringType ++ '[' :: (digits length ++ [']'])) 0

structure NodeS7Form (t : Tag) : Prop where
  type : NodeS7Type t.datatype t.bit
  count : t.count = 1
  db : t.area ≠ .db → t.db = 0

/-! ## Characters -/

theorem digit_not_upper (c : Char) (h : isAsciiDigit c = true) : isAsciiUpper c = false := by
  simp only [isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq, Char.le_def, UInt32.le_iff_toNat_le] at h
  have h0 : ('0' : Char).val.toNat = 48 := rfl
  have h9 : ('9' : Char).val.toNat = 57 := rfl
  have hA : ('A' : Char).val.toNat = 65 := rfl
  rw [h0, h9] at h
  cases hu : isAsciiUpper c
  · rfl
  · simp only [isAsciiUpper, Bool.and_eq_true, decide_eq_true_eq, Char.le_def, UInt32.le_iff_toNat_le] at hu
    rw [hA] at hu
    omega

theorem takeDrop_upper (code rest : List Char) (hc : ∀ c ∈ code, isAsciiUpper c = true)
    (hr : ∀ c, rest.head? = some c → isAsciiUpper c = false) :
    (code ++ rest).takeWhile isAsciiUpper = code ∧ (code ++ rest).dropWhile isAsciiUpper = rest := by
  induction code with
  | nil =>
    cases rest with
    | nil => simp
    | cons x xs => simp [hr x rfl]
  | cons x xs ih =>
    have hx := hc x (by simp)
    obtain ⟨h1, h2⟩ := ih (fun c h => hc c (by simp [h]))
    simp [hx, h1, h2]

theorem digits_head_not_upper (n : Nat) (tail : List Char) :
    ∀ c, (digits n ++ tail).head? = some c → isAsciiUpper c = false := by
  intro c hc
  have hne := digits_ne_nil n
  have hd := digits_digit n
  cases h : digits n with
  | nil => exact absurd h hne
  | cons x xs =>
    rw [h] at hc
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hc
    subst hc
    exact digit_not_upper _ (hd _ (by rw [h]; simp))

theorem offsetAndSuffix_none (offset : Nat) :
    offsetAndSuffix (digits offset ++ []) = some (digits offset, none) := by
  have h := sep_not_mem_digits offset
  simp [offsetAndSuffix, splitOn_of_not_mem _ _ h.2.1, digits_ne_nil, List.all_eq_true.mpr (digits_digit offset)]

theorem offsetAndSuffix_some (offset k : Nat) :
    offsetAndSuffix (digits offset ++ '.' :: digits k) = some (digits offset, some (digits k)) := by
  have h := sep_not_mem_digits offset
  have hk := sep_not_mem_digits k
  simp [offsetAndSuffix, splitOn_append _ _ _ h.2.1, splitOn_of_not_mem _ _ hk.2.1, digits_ne_nil,
    List.all_eq_true.mpr (digits_digit offset), List.all_eq_true.mpr (digits_digit k)]

/-- The characters of a rendered nodeS7 address. -/
def nodeChar (c : Char) : Bool := renderChar c || c == ','

theorem nodeChar_spec (c : Char) (h : nodeChar c = true) :
    isSpace c = false ∧ c.toNat < 128 ∧ ¬ ('a' ≤ c ∧ c ≤ 'z') := by
  simp only [nodeChar, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact renderChar_spec c h
  · subst h; decide

theorem parseNodeS7_of_chars (s : List Char) (hs : ∀ c ∈ s, nodeChar c = true) :
    parseNodeS7 s = parseNodeS7Upper s := by
  have hascii : s.all (·.toNat < 128) = true :=
    List.all_eq_true.mpr fun c hc => by simpa using (nodeChar_spec c (hs c hc)).2.1
  have hupper : s.map upper = s := map_upper_of s fun c hc => (nodeChar_spec c (hs c hc)).2.2
  have hstrip : strip s = s := by
    apply strip_of_ends
    · intro c hc; exact (nodeChar_spec c (hs c (List.mem_of_head? hc))).1
    · intro c hc; exact (nodeChar_spec c (hs c (List.mem_reverse.mp (List.mem_of_head? hc)))).1
  simp [parseNodeS7, ascii, hascii, hstrip, hupper, bind, Except.bind, pure, Except.pure]

/-! ## Typecodes -/

theorem nodeS7Codes_spec : ∀ p ∈ nodeS7Codes, p.2 ≠ [] ∧ (∀ c ∈ p.2, isAsciiUpper c = true) ∧
    nodeS7Types.lookup p.2 = some p.1 ∧ p.1 ≠ boolType ∧ p.1 ≠ stringType ∧ p.1 ≠ wstringType ∧
    (∀ c ∈ p.1, nameChar c = true) ∧ nodeS7Codes.lookup p.1 = some p.2 := by
  decide

theorem nodeS7Type_code (d c : List Char) (h : (d, c) ∈ nodeS7Codes) : nodeS7Type c none = .ok (d, 0, 1) := by
  obtain ⟨_, _, hl, hb, hs, hw, _⟩ := nodeS7Codes_spec _ h
  simp [nodeS7Type, hl, hb, hs, hw]; rfl

theorem nodeS7Type_bool (bit : Nat) : nodeS7Type ['X'] (some (digits bit)) = .ok (boolType, bit, 1) := by
  simp [nodeS7Type, nodeS7Types, boolType, bind, Except.bind, parseNumber_digits]; rfl

theorem nodeS7Type_string (n : Nat) :
    nodeS7Type ['S'] (some (digits n)) = .ok (stringType ++ '[' :: (digits n ++ [']']), 0, 1) := by
  simp [nodeS7Type, nodeS7Types, boolType, stringType, bind, Except.bind, parseNumber_digits]; rfl

theorem nodeS7Type_wstring (n : Nat) :
    nodeS7Type ['W', 'S'] (some (digits n)) = .ok (wstringType ++ '[' :: (digits n ++ [']']), 0, 1) := by
  simp [nodeS7Type, nodeS7Types, boolType, stringType, wstringType, bind, Except.bind, parseNumber_digits]; rfl

/-! ## The two address forms -/

theorem parseNodeS7Upper_db (db off : Nat) (code tail : List Char) (trailing : Option (List Char))
    (hc : code ≠ []) (hu : ∀ c ∈ code, isAsciiUpper c = true)
    (hos : offsetAndSuffix (digits off ++ tail) = some (digits off, trailing)) :
    parseNodeS7Upper (['D', 'B'] ++ digits db ++ ',' :: (code ++ (digits off ++ tail))) =
      (do let (datatype, bit, count) ← nodeS7Type code trailing
          checked { area := .db, db, offset := off, bit, datatype, count }) := by
  obtain ⟨h1, h2⟩ := takeDrop_upper code (digits off ++ tail) hu (digits_head_not_upper off tail)
  have hdb := sep_not_mem_digits db
  simp [parseNodeS7Upper, splitFirst_append ',' _ _ hdb.2.2.2, h1, h2, hos, hc, digitsValue_digits,
    List.all_eq_true.mpr (digits_digit db), digits_ne_nil]

theorem parseNodeS7Upper_area (area : Area) (harea : area ≠ .db) (off : Nat) (code tail : List Char) :
    parseNodeS7Upper (areaPrefix area ++ (code ++ (digits off ++ tail))) =
      parseNodeS7Upper.areaForm (areaPrefix area ++ (code ++ (digits off ++ tail))) := by
  cases area with
  | db => exact absurd rfl harea
  | marker | input | output => simp [parseNodeS7Upper, areaPrefix]

theorem areaForm_bool (area : Area) (harea : area ≠ .db) (off bit : Nat) (hbit : bit ≤ 7) :
    parseNodeS7Upper.areaForm (areaPrefix area ++ ([] ++ (digits off ++ '.' :: digits bit))) =
      .ok { area, db := 0, offset := off, bit, datatype := boolType, count := 1 } := by
  obtain ⟨h1, h2⟩ := takeDrop_upper [] (digits off ++ '.' :: digits bit) (by simp)
    (digits_head_not_upper off _)
  simp only [List.nil_append] at h1 h2
  cases area with
  | db => exact absurd rfl harea
  | marker | input | output =>
    simp [parseNodeS7Upper.areaForm, areaPrefix, nodeS7Area, h1, h2, offsetAndSuffix_some, digitsValue_digits,
      checked, hbit, pure, Except.pure]

theorem areaForm_code (area : Area) (harea : area ≠ .db) (off : Nat) (code tail : List Char)
    (trailing : Option (List Char)) (hc : code ≠ []) (hu : ∀ c ∈ code, isAsciiUpper c = true)
    (hos : offsetAndSuffix (digits off ++ tail) = some (digits off, trailing)) :
    parseNodeS7Upper.areaForm (areaPrefix area ++ (code ++ (digits off ++ tail))) =
      (do let (datatype, bit, count) ← nodeS7Type code trailing
          checked { area, db := 0, offset := off, bit, datatype, count }) := by
  obtain ⟨h1, h2⟩ := takeDrop_upper code (digits off ++ tail) hu (digits_head_not_upper off tail)
  cases area with
  | db => exact absurd rfl harea
  | marker | input | output =>
    simp [parseNodeS7Upper.areaForm, areaPrefix, nodeS7Area, h1, h2, hos, hc, digitsValue_digits]

/-! ## Round trip -/

theorem lengthText_text (kind : List Char) (n : Nat) (hk : kind ∈ textKinds) :
    lengthText (kind ++ '[' :: (digits n ++ [']'])) = digits n := by
  have ⟨_, hb, _⟩ := textKinds_chars kind hk
  simp [lengthText, splitFirst_append '[' _ kind hb]

theorem nodeChar_digits (n : Nat) : ∀ c ∈ digits n, nodeChar c = true := fun c hc => by
  simp [nodeChar, digit_renderChar c (digits_digit n c hc)]

theorem nodeChar_upper (c : Char) (h : isAsciiUpper c = true) : nodeChar c = true := by
  simp [nodeChar, renderChar, h]

theorem nodeChar_areaPrefix (area : Area) : ∀ c ∈ areaPrefix area, nodeChar c = true := by
  cases area <;> decide

/-- Closes the "every character is a nodeS7 character" side goals. -/
macro "chars" : tactic => `(tactic| (repeat' constructor) <;>
  first | exact nodeChar_digits _ | assumption | exact fun x hx => nodeChar_upper x (by simp_all))

/-- Every tag nodeS7 can name reads back from python-snap7's nodeS7 text. -/
theorem parseNodeS7_renderNodeS7 (t : Tag) (hf : NodeS7Form t) : parseNodeS7 (renderNodeS7 t) = .ok t := by
  obtain ⟨area, db, offset, bit, datatype, count⟩ := t
  obtain ⟨htype, hcount, hdb⟩ := hf
  simp only at htype hcount hdb
  subst hcount
  have hpunct : nodeChar ',' = true ∧ nodeChar '.' = true ∧ nodeChar 'X' = true ∧ nodeChar 'S' = true ∧
      nodeChar 'W' = true ∧ nodeChar 'D' = true ∧ nodeChar 'B' = true := by decide
  have hos0 := offsetAndSuffix_none offset
  by_cases harea : area = .db
  · subst harea
    cases htype with
    | bool bit hbit =>
      have hs : renderNodeS7 { area := .db, db, offset, bit, datatype := boolType, count := 1 } =
          ['D', 'B'] ++ digits db ++ ',' :: (['X'] ++ (digits offset ++ '.' :: digits bit)) := by
        simp [renderNodeS7, nodeS7Body]
      rw [hs, parseNodeS7_of_chars, parseNodeS7Upper_db db offset ['X'] _ _ (by simp) (by decide)
        (offsetAndSuffix_some offset bit), nodeS7Type_bool]
      · simp [bind, Except.bind, checked, hbit, pure, Except.pure]
      · simp [or_imp, forall_and, hpunct]
        <;> chars
    | code _ c hm =>
      obtain ⟨hc, hu, _, hb, _, _, hn, hl⟩ := nodeS7Codes_spec _ hm
      have ht := textType_name datatype hn
      have hs : renderNodeS7 { area := .db, db, offset, bit := 0, datatype := datatype, count := 1 } =
          ['D', 'B'] ++ digits db ++ ',' :: (c ++ (digits offset ++ [])) := by
        simp [renderNodeS7, nodeS7Body, hb, ht, hl]
      rw [hs, parseNodeS7_of_chars, parseNodeS7Upper_db db offset c _ _ hc hu hos0, nodeS7Type_code _ c hm]
      · simp [bind, Except.bind, checked, hb, pure, Except.pure]
      · simp [or_imp, forall_and, hpunct]
        <;> chars
    | string n =>
      have ht := textType_text stringType n (by decide)
      have hlt := lengthText_text stringType n (by decide)
      have hs : renderNodeS7 (Tag.mk .db db offset 0 (stringType ++ '[' :: (digits n ++ [']'])) 1) =
          ['D', 'B'] ++ digits db ++ ',' :: (['S'] ++ (digits offset ++ '.' :: digits n)) := by
        have hnb : stringType ++ '[' :: (digits n ++ [']']) ≠ boolType := by simp [stringType, boolType]
        simp only [renderNodeS7, nodeS7Body, hnb, ht, hlt, ite_false]; simp
      rw [hs, parseNodeS7_of_chars, parseNodeS7Upper_db db offset ['S'] _ _ (by simp) (by decide)
        (offsetAndSuffix_some offset n), nodeS7Type_string]
      · simp [bind, Except.bind, checked, boolType, stringType, pure, Except.pure]
      · simp [or_imp, forall_and, hpunct]
        <;> chars
    | wstring n =>
      have ht := textType_text wstringType n (by decide)
      have hlt := lengthText_text wstringType n (by decide)
      have hs : renderNodeS7 (Tag.mk .db db offset 0 (wstringType ++ '[' :: (digits n ++ [']'])) 1) =
          ['D', 'B'] ++ digits db ++ ',' :: (['W', 'S'] ++ (digits offset ++ '.' :: digits n)) := by
        have hnb : wstringType ++ '[' :: (digits n ++ [']']) ≠ boolType := by simp [wstringType, boolType]
        simp only [renderNodeS7, nodeS7Body, hnb, ht, hlt, ite_false]; simp [stringType, wstringType]
      rw [hs, parseNodeS7_of_chars, parseNodeS7Upper_db db offset ['W', 'S'] _ _ (by simp) (by decide)
        (offsetAndSuffix_some offset n), nodeS7Type_wstring]
      · simp [bind, Except.bind, checked, boolType, wstringType, pure, Except.pure]
      · simp [or_imp, forall_and, hpunct]
        <;> chars
  · have h0 := hdb harea
    subst h0
    have hr : ∀ body, renderNodeS7 { area, db := 0, offset, bit, datatype, count := 1 } = areaPrefix area ++ body ↔
        nodeS7Body { area, db := 0, offset, bit, datatype, count := 1 } = body := by
      intro body
      cases area <;> simp_all [renderNodeS7]
    have hpre := nodeChar_areaPrefix area
    cases htype with
    | bool bit hbit =>
      rw [(hr ([] ++ (digits offset ++ '.' :: digits bit))).mpr (by simp [nodeS7Body, harea]), parseNodeS7_of_chars,
        parseNodeS7Upper_area area harea offset [] _,
        areaForm_bool area harea offset bit hbit]
      simp [or_imp, forall_and, hpunct]
        <;> chars
    | code _ c hm =>
      obtain ⟨hc, hu, _, hb, _, _, hn, hl⟩ := nodeS7Codes_spec _ hm
      have ht := textType_name datatype hn
      rw [(hr (c ++ (digits offset ++ []))).mpr (by simp [nodeS7Body, hb, ht, hl]), parseNodeS7_of_chars,
        parseNodeS7Upper_area area harea offset c _, areaForm_code area harea offset c _ _ hc hu hos0,
        nodeS7Type_code _ c hm]
      · simp [bind, Except.bind, checked, hb, pure, Except.pure]
      · simp [or_imp, forall_and]
        <;> chars
    | string n =>
      have ht := textType_text stringType n (by decide)
      have hlt := lengthText_text stringType n (by decide)
      have hos := offsetAndSuffix_some offset n
      rw [(hr (['S'] ++ (digits offset ++ '.' :: digits n))).mpr (by
        have hnb : stringType ++ '[' :: (digits n ++ [']']) ≠ boolType := by simp [stringType, boolType]
        simp only [nodeS7Body, hnb, ht, hlt, ite_false]; simp),
        parseNodeS7_of_chars, parseNodeS7Upper_area area harea offset ['S'] _,
        areaForm_code area harea offset ['S'] _ _ (by simp) (by decide) hos, nodeS7Type_string]
      · simp [bind, Except.bind, checked, boolType, stringType, pure, Except.pure]
      · simp [or_imp, forall_and, hpunct]
        <;> chars
    | wstring n =>
      have ht := textType_text wstringType n (by decide)
      have hlt := lengthText_text wstringType n (by decide)
      have hos := offsetAndSuffix_some offset n
      rw [(hr (['W', 'S'] ++ (digits offset ++ '.' :: digits n))).mpr
          (by
          have hnb : wstringType ++ '[' :: (digits n ++ [']']) ≠ boolType := by simp [wstringType, boolType]
          simp only [nodeS7Body, hnb, ht, hlt, ite_false]; simp [stringType, wstringType]),
        parseNodeS7_of_chars, parseNodeS7Upper_area area harea offset ['W', 'S'] _,
        areaForm_code area harea offset ['W', 'S'] _ _ (by simp) (by decide) hos, nodeS7Type_wstring]
      · simp [bind, Except.bind, checked, boolType, wstringType, pure, Except.pure]
      · simp [or_imp, forall_and, hpunct]
        <;> chars

/-! ## The renderer that refuses -/

/-- python-snap7's `_nodes7_name_error t = None`: one BOOL bit, one value of a type with a
    typecode, or one STRING or WSTRING whose length is written without leading zeros; no DB
    number outside a DB. -/
def nodeS7Nameable (t : Tag) : Bool :=
  t.count == 1 && (t.area == .db || t.db == 0) &&
    if t.datatype = boolType then decide (t.bit ≤ 7)
    else t.bit == 0 &&
      ((nodeS7Codes.lookup t.datatype).isSome ||
        match textType t.datatype with
        | some (kind, n) => (kind == stringType || kind == wstringType) && t.datatype == kind ++ '[' :: (digits n ++ [']'])
        | none => false)

/-- `_render_nodes7` since gijzelaerr/python-snap7#1054: the nodeS7 text, or `none` where it raises. -/
def renderNodeS7? (t : Tag) : Option (List Char) :=
  if nodeS7Nameable t then some (renderNodeS7 t) else none

theorem lookup_mem {l : List (List Char × List Char)} {a b : List Char} (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons p l ih =>
    obtain ⟨k, v⟩ := p
    by_cases hk : a = k
    · subst hk
      simp [List.lookup] at h
      simp [h]
    · have hk' : (a == k) = false := by simpa using hk
      simp only [List.lookup, hk'] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- A tag the renderer accepts is one nodeS7 can name. -/
theorem nodeS7Form_of_nameable (t : Tag) (h : nodeS7Nameable t = true) : NodeS7Form t := by
  obtain ⟨area, db, offset, bit, datatype, count⟩ := t
  simp only [nodeS7Nameable, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
  obtain ⟨⟨hcount, harea⟩, htype⟩ := h
  refine ⟨?_, hcount, fun hne => ?_⟩
  · simp only
    by_cases hb : datatype = boolType
    · subst hb
      simp only [ite_true, decide_eq_true_eq] at htype
      exact .bool bit htype
    · simp only [hb, ite_false, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Option.isSome_iff_exists] at htype
      obtain ⟨hbit, hkind⟩ := htype
      subst hbit
      rcases hkind with ⟨c, hc⟩ | hs
      · exact .code datatype c (lookup_mem hc)
      · split at hs
        · rename_i kind n _
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hs
          obtain ⟨hk, heq⟩ := hs
          rw [heq]
          rcases hk with hk | hk <;> subst hk
          · exact .string n
          · exact .wstring n
        · simp at hs
  · rcases harea with h | h
    · exact absurd h hne
    · exact h

/-- Whatever the renderer writes reads back as the same tag. -/
theorem parseNodeS7_renderNodeS7? (t : Tag) (s : List Char) (h : renderNodeS7? t = some s) :
    parseNodeS7 s = .ok t := by
  unfold renderNodeS7? at h
  split at h
  · rename_i hn
    cases h
    exact parseNodeS7_renderNodeS7 t (nodeS7Form_of_nameable t hn)
  · cases h

/-- The renderer refuses no tag nodeS7 can name. -/
theorem renderNodeS7?_of_form (t : Tag) (hf : NodeS7Form t) : renderNodeS7? t = some (renderNodeS7 t) := by
  obtain ⟨area, db, offset, bit, datatype, count⟩ := t
  obtain ⟨htype, hcount, hdb⟩ := hf
  simp only at htype hcount hdb
  subst hcount
  have harea : (area == .db || db == 0) = true := by
    by_cases h : area = .db
    · simp [h]
    · simp [hdb h]
  simp only [renderNodeS7?, nodeS7Nameable, harea, Bool.true_and, beq_self_eq_true]
  cases htype with
  | bool bit hbit => simp [hbit]
  | code _ c hm =>
    obtain ⟨_, _, _, hb, _, _, _, hl⟩ := nodeS7Codes_spec _ hm
    simp [hb, hl]
  | string n =>
    have hnb : stringType ++ '[' :: (digits n ++ [']']) ≠ boolType := by simp [stringType, boolType]
    simp [hnb, textType_text stringType n (by decide)]
  | wstring n =>
    have hnb : wstringType ++ '[' :: (digits n ++ [']']) ≠ boolType := by simp [wstringType, boolType]
    simp [hnb, textType_text wstringType n (by decide)]

end LeanS7.TagAddress
