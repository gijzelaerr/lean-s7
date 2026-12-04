import Lean.Data.Json
import LeanS7.DbLayout

/-!
Checks `LeanS7.DbLayout` against the standard-access DBs of the public
s7-ground-truth project, exported by `integration/db_layout_ground_truth.py`
into `integration/db_layout_ground_truth.json`: every leaf's path, type size,
byte offset and bit, and every block's size.
-/

namespace LeanS7.DbLayoutConformance

open Lean LeanS7.DbLayout

def path : System.FilePath := "integration" / "db_layout_ground_truth.json"

def field (j : Json) (key : String) : Except String Json := j.getObjVal? key

def elemOf (name : String) : Except String Elem :=
  match Elem.ofName? name with
  | some e => pure e
  | none => throw s!"unknown datatype {name}"

def parseDims (j : Json) : Except String Dims := do
  let dims ← j.getArr?
  dims.toList.mapM fun d => do
    let pair ← d.getArr?
    unless pair.size == 2 do throw "array bounds must be [lo, hi]"
    return (← pair[0]!.getInt?, ← pair[1]!.getInt?)

mutual
partial def parseTy (j : Json) : Except String Ty := do
  if let .ok e := field j "elem" then
    return .elem (← elemOf (← e.getStr?))
  if let .ok s := field j "struct" then
    return .struct (← parseFields s)
  let dims ← parseDims (← field j "array")
  let elem ← field j "of"
  if let .ok e := field elem "elem" then
    return .array dims (← elemOf (← e.getStr?))
  return .structArray dims (← parseFields (← field elem "struct"))

partial def parseFields (j : Json) : Except String Fields := do
  let members ← j.getArr?
  members.toList.foldrM (init := Fields.nil) fun m rest => do
    return .cons (← (← field m "name").getStr?) (← parseTy (← field m "type")) rest
end

structure Expected where
  path : String
  datatype : String
  byte : Nat
  bit : Option Nat
  size : Nat

def parseLeaf (j : Json) : Except String Expected := do
  let bit ← match ← field j "bit" with
    | .null => pure none
    | b => some <$> b.getNat?
  return {
    path := ← (← field j "path").getStr?, datatype := ← (← field j "datatype").getStr?,
    byte := ← (← field j "byte_offset").getNat?, bit, size := ← (← field j "size").getNat? }

/-- Compare one block; returns the number of leaves checked. -/
def checkBlock (j : Json) : Except String (String × Bool × Nat) := do
  let name ← (← field j "name").getStr?
  let confirmed ← (← field j "plc_confirmed").getBool?
  let fs ← parseFields (← field j "fields")
  unless fs.wf do throw s!"{name}: declaration is not well-formed"
  let expected ← (← (← field j "leaves").getArr?).toList.mapM parseLeaf
  let size ← (← field j "size").getNat?
  let (leaves, actualSize) := layoutDb name fs
  unless leaves.length == expected.length do
    throw s!"{name}: {leaves.length} leaves, expected {expected.length}"
  for (l, e) in leaves.zip expected do
    let elem ← elemOf e.datatype
    unless l.path == e.path && l.elem == elem && l.byte == e.byte && l.bit == e.bit &&
        l.elem.size == e.size do
      throw s!"{name}: {l.path} at {l.byte}.{repr l.bit} (size {l.elem.size}), expected {e.path} at {e.byte}.{repr e.bit} (size {e.size})"
  unless actualSize == size do throw s!"{name}: size {actualSize}, expected {size}"
  return (name, confirmed, expected.length)

def validate : IO Unit := do
  let text ← IO.FS.readFile path
  let result : Except String (List (String × Bool × Nat)) := do
    let json ← Json.parse text
    let blocks ← (← field json "blocks").getArr?
    blocks.toList.mapM checkBlock
  match result with
  | .error err => throw <| IO.userError s!"DB layout ground truth: {err}"
  | .ok results =>
    let total := results.foldl (fun n (_, _, k) => n + k) 0
    let confirmed := results.filter (·.2.1)
    let confirmedLeaves := confirmed.foldl (fun n (_, _, k) => n + k) 0
    if results.isEmpty || confirmedLeaves == 0 then
      throw <| IO.userError "DB layout ground truth: no blocks checked"
    IO.println s!"DB layout ground truth: {total} leaves in {results.length} standard DBs matched ({confirmedLeaves} in {confirmed.length} PLC-confirmed DBs)"

end LeanS7.DbLayoutConformance
