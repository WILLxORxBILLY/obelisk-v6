import Obelisk.FieldReadings
import Obelisk.DriftDiffusionConvergence

-- Agent-written (Claude Code session e13cf057, 2026-11-11), tracker #144
-- (records/runs/20261111-lattice-and-law/). AGENDA item 3: what new work may rest on.
--
-- This file is a check, not a proof. For every declaration of the modules listed in
-- `auditedModules` it follows, through types and through proof terms, every earlier Obelisk
-- declaration it depends on, and fails unless each one is either in a module of `allowedModules`
-- or is (or sits under) a name in `allowedConstants`. The allowed list is exactly what the
-- 2026-11-11 dependency scan found, less the declarations that rest on a basis since ruled out:
-- the angle test from A (W-091), drawn regions and the tent (W-085 to W-087), cells that move
-- (W-090), the cylinder as a rule (W-092). `Obelisk.cylinder` is allowed only as a set named in
-- an iff (`RightAngleLaw.law_iff_cylinder`); nothing audited here requires it of any place.
-- A declaration in `exempt` is skipped; each exemption states why.
--
-- Limits (review, 2026-11-11): (i) the audit is syntactic. It catches dependence through
-- declarations; a ruled-out idea written out again from scratch in a new module would pass.
-- (ii) For a structure only its own signature is followed, not the field types of its
-- constructor; the only such allowed type is `FixedCells`. (iii) A name on `allowedConstants`
-- also admits later declarations sitting under it; what they depend on is still checked.
--
-- Run: lake env lean check/RuledOutBasesAudit.lean   (exit 0 and one line per module when clean)
-- A new module is added to `auditedModules` and imported above; anything it needs beyond the
-- lists below has to be added here on purpose, with the ruling checked.

open Lean

namespace Obelisk.Audit

def auditedModules : List Name :=
  [`Obelisk.DriftDiffusion, `Obelisk.DriftDiffusionConvergence, `Obelisk.PlaceLattice,
   `Obelisk.LatticeDynamics, `Obelisk.FieldReadings]

/-- Modules untouched by the rulings (AGENDA item 3; `records/runs/20261110-inventory/MERGED.md`
section 4), and the audited modules themselves. -/
def allowedModules : List Name :=
  [`Obelisk.Core, `Obelisk.StateLaw, `Obelisk.Geometry, `Obelisk.Residual, `Obelisk.Model,
   `Obelisk.Coverage, `Obelisk.RightAngleLaw, `Obelisk.TwoPartState, `Obelisk.InteriorDynamics,
   `Obelisk.PixelNodes] ++ auditedModules

/-- Single declarations allowed from modules that are not allowed as a whole. A name sitting
under one of these (a structure's fields, a generated lemma) is allowed with it. -/
def allowedConstants : List Name :=
  [-- Interior: the map from a place to its point, and the horizontal plane
   `Obelisk.Interior.Plane, `Obelisk.Interior.dirVec, `Obelisk.Interior.norm_dirVec,
   `Obelisk.Interior.toPoint, `Obelisk.Interior.toPoint_axisDist,
   -- MoveKinds: the static predicate only (no move map)
   `Obelisk.MoveKinds.IsCell,
   -- FixedCells: the structure of fixed places only
   `Obelisk.FixedPlaces.FixedCells,
   -- ConeField: fields, innards and generators (no pairing from A, no label occupancy)
   `Obelisk.ConeField.PointField, `Obelisk.ConeField.Innards, `Obelisk.ConeField.Generator,
   `Obelisk.ConeField.kernelGen, `Obelisk.ConeField.shapeField, `Obelisk.ConeField.combinedGen,
   `Obelisk.ConeField.qAxis, `Obelisk.ConeField.qAxis_strict]

/-- Declarations skipped by the audit, each with its reason. -/
def exempt : List Name :=
  [-- States a fact ABOUT the old step map `SlideLaw.slideBy` (that no finite lattice off the
   -- surface is carried into itself by it); it necessarily names that map and uses it for
   -- nothing else. Nothing audited depends on this theorem (checked below).
   `Obelisk.LinkedPlaces.slide_closed_on_surface]

def modOf (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).map fun idx => env.header.moduleNames[idx.toNat]!

def directDeps (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | none => #[]
  | some ci =>
    let v := match ci with
      | .thmInfo v => v.value.getUsedConstants
      | .defnInfo v => v.value.getUsedConstants
      | .opaqueInfo v => v.value.getUsedConstants
      | _ => #[]
    ci.type.getUsedConstants ++ v

/-- Every earlier Obelisk declaration `start` depends on, through types and proof terms. -/
partial def depClosure (env : Environment) (start : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[start]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    for d in directDeps env c do
      match modOf env d with
      | some m => if (`Obelisk).isPrefixOf m && !seen.contains d then stack := stack.push d
      | none => pure ()
  return seen

def underAllowed (n : Name) : Bool := allowedConstants.any fun a => a.isPrefixOf n

/-- Lean stores a small closed proof it has seen before under the name of the first declaration
that needed it. For example `Obelisk.Interior.pair._proof_1 : (1 + 1).AtLeastTwo` is the fact
that the numeral 2 is at least two; later declarations that write `2` reuse it. Such a name says
nothing about `pair`. So an auxiliary name of this kind is not judged by its name: the audit
follows what its own type and proof use (`depClosure` descends into it like any other
declaration), and those are judged. -/
def isAux (n : Name) : Bool :=
  match n with
  | .str _ s => s.startsWith "_proof_" || s.startsWith "_simp_"
  | _ => false

def isAllowed (env : Environment) (n : Name) : Bool :=
  match modOf env n with
  | some m => allowedModules.contains m || underAllowed n || isAux n
  | none => true

#eval show CoreM Unit from do
  let env ← getEnv
  let mut bad : Array (Name × Name) := #[]
  for m in auditedModules do
    let some idx := env.header.moduleNames.idxOf? m | throwError "audited module not found: {m}"
    let names := env.header.moduleData[idx]!.constNames
    let mut count := 0
    let mut earlier : NameSet := {}
    for c in names do
      if exempt.any (fun e => e.isPrefixOf c) then continue
      count := count + 1
      for d in (depClosure env c).toList do
        if exempt.any (fun e => e.isPrefixOf d) then
          bad := bad.push (c, d)
        else if !isAllowed env d then
          bad := bad.push (c, d)
        else
          match modOf env d with
          | some dm => if !auditedModules.contains dm then earlier := earlier.insert d
          | none => pure ()
    IO.println s!"{m}: {count} declarations audited, resting on {earlier.toList.length} earlier Obelisk declarations, all allowed"
  if !bad.isEmpty then
    for (c, d) in bad do
      IO.println s!"NOT ALLOWED: {c} depends on {d}"
    throwError "ruled-out-bases audit failed: {bad.size} dependencies are not on the allowed lists"
  IO.println s!"exempt (skipped, reasons in the file): {exempt}"

end Obelisk.Audit
