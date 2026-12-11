/-
Declaration dependency graph of the Obelisk packages, read from the compiled environment.

For every user-facing constant c whose module is under `Obelisk` or `ObeliskV6`:
  * `ty`  : project constants occurring in c's type (what the statement mentions)
  * `pf`  : project constants occurring in c's value (what the proof / body uses), minus `ty`
  * `ext` : constants from outside the project (Lean core, Mathlib, Physlib) in type or value
Auxiliary constants (matchers, `proof_n`, equation lemmas, private aux defs) are inlined:
their own dependencies are attributed to the declaration that uses them.
Constructors, recursors and projections are attributed to their inductive type.
Output: one JSON object per line on stdout. Run through `python3 -m tools.obelisk depgraph`.
-/
import Lean
open Lean

def ours (env : Environment) (n : Name) : Option Name :=
  match env.getModuleIdxFor? n with
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    let r := m.getRoot
    if r == `Obelisk || r == `ObeliskV6 then some m else none
  | none => none

def lastStr (n : Name) : String :=
  match n with
  | .str _ s => s
  | .num p _ => lastStr p
  | .anonymous => ""

/-- generated or internal names that are not user-facing declarations -/
def isAux (env : Environment) (n : Name) : Bool :=
  n.isInternalDetail || isAuxRecursor env n || isNoConfusion env n ||
  (let s := lastStr n
   s.startsWith "match_" || s.startsWith "proof_" || s.startsWith "eq_" || s == "eq_def" ||
   s.startsWith "_" || s == "sizeOf_spec" || s == "ctorIdx" || s == "noConfusionType" || s == "congr_simp" || s == "repr" || s == "decEq" || s.startsWith "instDecidableEq" || s.startsWith "instRepr" || s.startsWith "instInhabited" || s.startsWith "instBEq" || s.startsWith "instHashable" || s == "injEq" || s == "inj" || s.endsWith "_def_1") ||
  (match n with | .num _ _ => true | _ => false)

/-- map constructors, recursors, projections to the type they belong to -/
def owner (env : Environment) (n : Name) : Name :=
  match env.find? n with
  | some (.ctorInfo c) => c.induct
  | some (.recInfo _) => n.getPrefix
  | _ =>
    match env.getProjectionFnInfo? n with
    | some p => match env.find? p.ctorName with
      | some (.ctorInfo c) => c.induct
      | _ => n
    | none => n

partial def resolve (env : Environment) (seen : IO.Ref NameSet) (acc : IO.Ref NameSet)
    (ext : IO.Ref NameSet) (n : Name) : IO Unit := do
  if (← seen.get).contains n then return
  seen.modify (·.insert n)
  match ours env n with
  | none => ext.modify (·.insert n)
  | some _ =>
    let o := owner env n
    if o != n then
      resolve env seen acc ext o
    else if isAux env n then
      match env.find? n with
      | some ci =>
        for d in ci.getUsedConstantsAsSet.toList do resolve env seen acc ext d
      | none => pure ()
    else
      acc.modify (·.insert n)

def depsOf (env : Environment) (self : Name) (e : Expr) : IO (NameSet × NameSet) := do
  let seen ← IO.mkRef ({} : NameSet)
  seen.modify (·.insert self)
  let acc ← IO.mkRef ({} : NameSet)
  let ext ← IO.mkRef ({} : NameSet)
  for d in e.getUsedConstants do resolve env seen acc ext d
  return (← acc.get, ← ext.get)

def kindOf (env : Environment) (n : Name) (ci : ConstantInfo) : String :=
  let inst := (Meta.instanceExtension.getState env).instanceNames.contains n
  match ci with
  | .thmInfo _ => "theorem"
  | .defnInfo _ => if inst then "instance" else "def"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .inductInfo i => if (isStructure env n) then "structure" else if i.numCtors == 0 then "inductive" else "inductive"
  | .quotInfo _ => "quot"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"

def jarr (s : NameSet) : Json := Json.arr (s.toList.map (fun n => Json.str n.toString)).toArray

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let imports := args.toArray.map fun a => ({ module := a.toName } : Import)
  let env ← importModules imports {} (trustLevel := 1024) (loadExts := true)
  let mut count := 0
  for (n, ci) in env.constants.toList do
    let some m := ours env n | continue
    if isAux env n then continue
    if owner env n != n then continue
    let (tyD, tyE) ← depsOf env n ci.type
    let (vD, vE) ← match ci.value? (allowOpaque := true) with
      | some v => depsOf env n v
      | none => pure ({}, {})
    -- structure / inductive: fields and constructor argument types are the "statement"
    let (cD, cE) ← match ci with
      | .inductInfo i => do
          let mut a : NameSet := {}
          let mut b : NameSet := {}
          for c in i.ctors do
            if let some cc := env.find? c then
              let (x, y) ← depsOf env n cc.type
              a := x.toList.foldl (·.insert ·) a
              b := y.toList.foldl (·.insert ·) b
          pure (a, b)
      | _ => pure ({}, {})
    let ty := cD.toList.foldl (·.insert ·) tyD
    let pf := vD.toList.foldl (fun s x => if ty.contains x then s else s.insert x) ({} : NameSet)
    let ext := vE.toList.foldl (·.insert ·) (cE.toList.foldl (·.insert ·) tyE)
    let doc ← findDocString? env n
    let rng := (declRangeExt.find? env n).map (·.range.pos.line)
    let j := Json.mkObj [
      ("n", n.toString), ("m", m.toString), ("k", kindOf env n ci),
      ("ty", jarr ty), ("pf", jarr pf), ("xt", jarr tyE), ("nx", Json.num ext.size),
      ("doc", match doc with | some d => Json.str (String.ofList (d.toList.take 400)) | none => Json.null),
      ("line", match rng with | some l => Json.num l | none => Json.null)]
    IO.println j.compress
    count := count + 1
  IO.eprintln s!"declarations: {count}"
