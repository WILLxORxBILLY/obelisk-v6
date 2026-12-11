import Lean
import Lean.Meta.Tactic.Grind.Main
open Lean Meta

/-!
Fast core-only (`cd core && lake env lean --run ../tools/hypotheses/SatBridges.lean`) kernel-checked
hypothesis-satisfiability audit for `ObeliskV6.Bridges.*`.

For every theorem in `ObeliskV6.Bridges.*`:
1. Checks unbounded `Inhabited` (when propositional hypotheses are empty) or `Decidable` `∃` (`Meta.check`).
2. Tries kernel-checked uniform candidate witnesses (`Inhabited.default`, `1`, `2`) for all data binders
   and `decide` / `grind` on the resulting closed proposition (`Meta.check` on the full `Exists.intro` term).
3. Tries `decide` / 2,500-heartbeat `grind` on `¬ ∃ ...` to detect `impossible` hypotheses (`Meta.check`).
-/

def bridgeMod? (env : Environment) (n : Name) : Option Name :=
  match env.getModuleIdxFor? n with
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    if m.toString.startsWith "ObeliskV6.Bridges." then some m else none
  | none => none

def budget (n : Nat) (x : MetaM α) : MetaM α := do
  let start ← IO.getNumHeartbeats
  withTheReader Core.Context (fun c => { c with initHeartbeats := start, maxHeartbeats := start + n }) x

partial def instSorts (e : Expr) (carrier : Expr) : MetaM (Expr × Bool) := do
  if !e.isForall then return (e, false)
  let d := e.bindingDomain!
  if d.isSort then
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

def decideProof? (p : Expr) : MetaM (Option (Bool × Expr)) := do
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
          return some (true, proof)
      if ← isDefEq d (mkConst ``Bool.false) then
        let rfl ← mkEqRefl (mkConst ``Bool.false)
        let goal ← mkFreshExprMVar (← mkEq d (mkConst ``Bool.false))
        if ← isDefEq (← inferType rfl) (← inferType goal) then
          goal.mvarId!.assign rfl
          let proof ← mkAppM ``of_decide_eq_false #[goal]
          Meta.check proof
          return some (false, proof)
      return none
  catch _ =>
    return none

def candidateFor? (ty : Expr) (mode : Nat) : MetaM (Option Expr) := do
  try
    budget 4000 do
      if mode == 1 then
        let w ← mkNumeral ty 1
        Meta.check w
        return some w
      if mode == 2 then
        let w ← mkNumeral ty 2
        Meta.check w
        return some w
      let u ← getLevel ty
      let inh ← synthInstance (mkApp (mkConst ``Inhabited [u]) ty)
      let w := mkApp2 (mkConst ``Inhabited.default [u]) ty inh
      Meta.check w
      return some w
  catch _ =>
    if mode != 0 then
      try
        budget 4000 do
          let u ← getLevel ty
          let inh ← synthInstance (mkApp (mkConst ``Inhabited [u]) ty)
          let w := mkApp2 (mkConst ``Inhabited.default [u]) ty inh
          Meta.check w
          return some w
      catch _ =>
        return none
    else
      return none

/-- Try instantiating every binder sequentially with candidate `mode` (`0` = default, `1` = 1, `2` = 2)
and proving every propositional binder by `decide` or `rfl`, checking the resulting witness in the kernel. -/
partial def tryWitnessMode (e : Expr) (mode : Nat) : MetaM Bool := do
  if !e.isForall then return true
  let dom := e.bindingDomain!
  let domTy ← inferType dom
  if domTy.isProp then
    -- Try `decide` first, then `rfl` if `dom` is an equality
    if let some (true, prf) ← decideProof? dom then
      return (← tryWitnessMode (e.bindingBody!.instantiate1 prf) mode)
    if let some (_, lhs, rhs) := dom.eq? then
      let ok ← try
        budget 4000 do
          if ← isDefEq lhs rhs then
            let prf ← mkEqRefl lhs
            if ← isDefEq (← inferType prf) dom then
              Meta.check prf
              return some prf
          return none
      catch _ => pure none
      if let some prf := ok then
        return (← tryWitnessMode (e.bindingBody!.instantiate1 prf) mode)
    return false
  else
    let some w ← candidateFor? dom mode | return false
    tryWitnessMode (e.bindingBody!.instantiate1 w) mode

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

def mkExists (xs : Array Expr) : MetaM Expr := do
  let mut prop := mkConst ``True
  for x in xs.reverse do
    let ty ← inferType x
    let u ← getLevel ty
    let lam ← mkLambdaFVars #[x] prop
    prop := mkApp2 (mkConst ``Exists [u]) ty lam
  pure prop

def grindUnsat (p : Expr) : MetaM Bool := do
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
  for mode in #[0, 1, 2] do
    if ← tryWitnessMode type mode then return "sat"
  forallTelescope type fun xs _ => do
    let mut props : Array Expr := #[]
    let mut data : Array Expr := #[]
    for x in xs do
      let ty ← inferType x
      let tyTy ← inferType ty
      if tyTy.isProp then props := props.push x else data := data.push x
    if props.isEmpty then
      try
        discard <| budget 8000 (proofOfInhabited data)
        return "sat"
      catch _ =>
        pure ()
    let all := data ++ props
    let p ← mkExists all
    match ← decideProof? p with
    | some (true, _) => return "sat"
    | some (false, _) => return "unsat"
    | none =>
      if !props.isEmpty && (← grindUnsat p) then return "unsat"
      return (if props.isEmpty then "open-data" else "open-prop")

def classifyAny (type : Expr) : MetaM String := do
  let (t0, changed) ← instSorts type (mkConst ``Unit)
  if !changed then
    classify t0
  else
    let mut sawProp := false
    for carrier in #[mkConst ``Unit, mkConst ``Bool, mkConst ``Nat, mkConst ``Int, mkConst ``Rat] do
      let (t, _) ← instSorts type carrier
      let st ← classify t
      if st == "sat" then return "sat"
      if st == "open-prop" then sawProp := true
    return (if sawProp then "open-prop" else "open-data")

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[`Obelisk] {} (trustLevel := 1024)
  let core : CoreM Unit := do
    let mut met : Nat := 0
    let mut impossible : Nat := 0
    let mut openProp : Nat := 0
    let mut openData : Nat := 0
    let mut seen : Nat := 0
    for (n, ci) in env.constants.toList do
      let some mod := bridgeMod? env n | continue
      let .thmInfo _ := ci | continue
      if n.isInternalDetail then continue
      seen := seen + 1
      let status ←
        try
          let (st, _) ← (classifyAny ci.type).run
          pure st
        catch _ =>
          pure "open-data"
      match status with
      | "sat" =>
        met := met + 1
        IO.println s!"sat-thm {mod} {n}"
      | "unsat" =>
        impossible := impossible + 1
        IO.println s!"unsat {mod} {n}"
      | "open-prop" =>
        openProp := openProp + 1
        IO.println s!"open-prop {mod} {n}"
      | _ =>
        openData := openData + 1
    IO.println s!"sat-bridges: met={met} impossible={impossible} open-prop={openProp} open-data={openData} theorems={seen}"
  let ctx : Core.Context := { fileName := "sat-bridges", fileMap := FileMap.ofString "" }
  let state : Core.State := { env }
  match ← (core.run ctx state).toBaseIO with
  | .ok _ => pure ()
  | .error _ => IO.eprintln "sat-bridges: the pass stopped"
