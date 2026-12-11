import Lean
import Lean.Meta.Tactic.Grind.Main
open Lean Meta

/-!
For each theorem of `Obelisk` and `ObeliskV6`, try to prove that some instantiation meets
every hypothesis, or that no instantiation does. Prints `unsat <name>` for each theorem whose
hypotheses are proved impossible within the bounded `decide` / 2,500-heartbeat `grind` pass, then
one summary line `sat: met=<n> impossible=<n> open-prop=<n> open-data=<n> theorems=<n>`.

Scope: `met` and `impossible` are kernel-checked (`Meta.check`), while `open-prop` and `open-data`
are undecided within the heartbeat budget (for example, number-theoretic descent obstructions over
`ℚ` such as `Games.CHSH.optimum_anticommute`, refuted separately in `CHSHDefect.optimum_hyp_empty`,
are classified `open-prop`).
-/

def isOurs (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i =>
    let r := env.header.moduleNames[i.toNat]!.getRoot
    r == `Obelisk || r == `ObeliskV6
  | none => false

def budget (n : Nat) (x : MetaM α) : MetaM α := do
  let start ← IO.getNumHeartbeats
  withTheReader Core.Context (fun c => { c with initHeartbeats := start, maxHeartbeats := start + n }) x

/-- Replace every binder whose domain is a sort. Type variables become `carrier`; proposition
variables become `True`. -/
partial def instSorts (e : Expr) (carrier : Expr) : MetaM (Expr × Bool) := do
  if !e.isForall then return (e, false)
  let d := e.bindingDomain!
  if d.isSort then
    -- `(α : Type)` has domain `Sort (u+1)`. `(p : Prop)` has domain `Sort 0`.
    let value :=
      match d with
      | .sort u => if u.hasMVar || !u.isZero then carrier else mkConst ``True
      | _ => carrier
    let (body, _) ← instSorts (e.bindingBody!.instantiate1 value) carrier
    return (body, true)
  else
    withLocalDecl e.bindingName! e.bindingInfo! d fun fv => do
      let (body, changed) ← instSorts (e.bindingBody!.instantiate1 fv) carrier
      return (← mkForallFVars #[fv] body, changed)

def proofOfInhabited (xs : Array Expr) : MetaM Expr := do
  let mut prop := mkConst ``True
  let mut prf := mkConst ``True.intro
  for x in xs.reverse do
    let ty ← inferType x
    let u ← getLevel ty
    let inh ← synthInstance (mkApp (mkConst ``Inhabited [u]) ty)
    let w := mkApp2 (mkConst ``Inhabited.default [u]) ty inh
    let lam ← mkLambdaFVars #[x] prop
    let existsTy := mkApp2 (mkConst ``Exists [u]) ty lam
    let intro := mkApp4 (mkConst ``Exists.intro [u]) ty lam w prf
    prop := existsTy
    prf := intro
  Meta.check prf
  pure prf

def decideBool (p : Expr) : MetaM (Option Bool) := do
  let dec ← try
    budget 8000 (synthInstance (mkApp (mkConst ``Decidable) p))
  catch _ =>
    return none
  let d := mkApp2 (mkConst ``decide) p dec
  try
    budget 12000 do
      if ← isDefEq d (mkConst ``Bool.true) then
        let rfl ← mkEqRefl (mkConst ``Bool.true)
        let goal ← mkFreshExprMVar (← mkEq d (mkConst ``Bool.true))
        if ← isDefEq (← inferType rfl) (← inferType goal) then
          goal.mvarId!.assign rfl
          let proof ← mkAppM ``of_decide_eq_true #[goal]
          Meta.check proof
          return some true
      if ← isDefEq d (mkConst ``Bool.false) then
        let rfl ← mkEqRefl (mkConst ``Bool.false)
        let goal ← mkFreshExprMVar (← mkEq d (mkConst ``Bool.false))
        if ← isDefEq (← inferType rfl) (← inferType goal) then
          goal.mvarId!.assign rfl
          let proof ← mkAppM ``of_decide_eq_false #[goal]
          Meta.check proof
          return some false
      return none
  catch _ =>
    return none

def mkExists (xs : Array Expr) : MetaM Expr := do
  let mut prop := mkConst ``True
  for x in xs.reverse do
    let ty ← inferType x
    let u ← getLevel ty
    let lam ← mkLambdaFVars #[x] prop
    prop := mkApp2 (mkConst ``Exists [u]) ty lam
  pure prop

/-- `grind` on `¬p`, for a hypothesis bundle `decide` could not settle. A solved goal is a proof
that the hypotheses cannot be met. -/
def grindUnsat (p : Expr) : MetaM Bool := do
  -- Deep terms make `grind` blow the stack. The shallow ones are the arithmetic hypotheses.
  if p.approxDepth > 24 then return false
  try
    budget 2500 do
      let m ← mkFreshExprMVar (mkNot p)
      let params ← Grind.mkDefaultParams {}
      let result ← Grind.main m.mvarId! params
      if result.failure?.isSome then return false
      Meta.check m
      return true
  catch _ =>
    return false

def classify (type : Expr) : MetaM String := do
  forallTelescope type fun xs _ => do
    let mut props : Array Expr := #[]
    let mut data : Array Expr := #[]
    for x in xs do
      let ty ← inferType x
      let tyTy ← inferType ty
      if tyTy.isProp then props := props.push x else data := data.push x
    -- No constraint: a witness in each data type is enough.
    if props.isEmpty then
      try
        discard <| budget 8000 (proofOfInhabited data)
        return "sat"
      catch _ =>
        pure ()
    let all := data ++ props
    let p ← mkExists all
    match ← decideBool p with
    | some true => return "sat"
    | some false => return "unsat"
    | none =>
      if !props.isEmpty && (← grindUnsat p) then return "unsat"
      return (if props.isEmpty then "open-data" else "open-prop")

def classifyAny (type : Expr) : MetaM String := do
  -- A type variable instantiated by a carrier can show the hypotheses can be met.
  -- It cannot show they are impossible: another carrier might meet them.
  let (t0, changed) ← instSorts type (mkConst ``Unit)
  if !changed then
    classify t0
  else
    for carrier in #[mkConst ``Unit, mkConst ``Bool, mkConst ``Nat, mkConst ``Int] do
      let (t, _) ← instSorts type carrier
      if (← classify t) == "sat" then return "sat"
    return "open"

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[`Obelisk, `ObeliskV6] {} (trustLevel := 1024)
  let core : CoreM Unit := do
    let mut met : Nat := 0
    let mut impossible : Nat := 0
    let mut openProp : Nat := 0
    let mut openData : Nat := 0
    let mut seen : Nat := 0
    for (n, ci) in env.constants.toList do
      if !isOurs env n then continue
      let .thmInfo _ := ci | continue
      if n.isInternalDetail then continue
      seen := seen + 1
      let status ←
        try
          do
            let (status, _) ← (classifyAny ci.type).run
            pure status
        catch _ =>
          pure "open"
      match status with
      | "sat" => met := met + 1
      | "unsat" =>
        impossible := impossible + 1
        IO.println s!"unsat {n}"
      | "open-prop" => openProp := openProp + 1
      | _ => openData := openData + 1
      if seen % 500 == 0 then
        IO.eprintln s!"… {seen} theorems, met {met}, impossible {impossible}, open-prop {openProp}, open-data {openData}"
    IO.println s!"sat: met={met} impossible={impossible} open-prop={openProp} open-data={openData} theorems={seen}"
  let ctx : Core.Context := { fileName := "sat", fileMap := FileMap.ofString "" }
  let state : Core.State := { env }
  match ← (core.run ctx state).toBaseIO with
  | .ok _ => pure ()
  | .error _ => IO.eprintln "sat: the pass stopped"
