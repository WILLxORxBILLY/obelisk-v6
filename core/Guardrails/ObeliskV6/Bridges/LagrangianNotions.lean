import ObeliskV6.Bridges.LagrangianNotions

/-! # Guard entries for `ObeliskV6.Bridges.LagrangianNotions`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.LagrangianNotions — `core/ObeliskV6/Bridges/LagrangianNotions.lean` -/

/--
info: def ObeliskV6.Bridges.LagrangianNotions.IsLagrangian : {α : Type} → (α → Prop) → (α → α → Prop) → (α → Prop) → Prop :=
fun {α : Type} (q : α → Prop) (b : α → α → Prop) (L : α → Prop) =>
  (∀ (x : α), L x → q x) ∧ ∀ (y : α), L y ↔ ∀ (x : α), L x → b x y
-/
#guard_msgs in
#print ObeliskV6.Bridges.LagrangianNotions.IsLagrangian

/--
info: def ObeliskV6.Bridges.LagrangianNotions.isLagrangianOn : {α : Type} →
  [BEq α] → List α → (α → Bool) → (α → α → Bool) → List α → Bool :=
fun {α : Type} [BEq α] (U : List α) (q : α → Bool) (b : α → α → Bool) (L : List α) =>
  L.all q && U.all fun (y : α) => L.contains y == L.all fun (x : α) => b x y
-/
#guard_msgs in
#print ObeliskV6.Bridges.LagrangianNotions.isLagrangianOn

/--
info: def ObeliskV6.Bridges.LagrangianNotions.lineOf : {F : Type} → [Lean.Grind.Field F] → F → F → F × F → Prop :=
fun {F : Type} [Lean.Grind.Field F] (u v : F) (p : F × F) => u * p.snd - v * p.fst = 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.LagrangianNotions.lineOf

/--
info: 'ObeliskV6.Bridges.LagrangianNotions.lagrangianPorts_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LagrangianNotions.lagrangianPorts_iff

/--
info: ObeliskV6.Bridges.LagrangianNotions.lagrangianPorts_iff {F : Type} [Lean.Grind.Field F] (A B C u v : F)
  (hp : u ≠ 0 ∨ v ≠ 0) :
  ObeliskV6.Forms.LagrangianPorts.Lagrangian A B C u v ↔
    ObeliskV6.Bridges.LagrangianNotions.IsLagrangian
      (fun (p : F × F) => ObeliskV6.Forms.LagrangianPorts.bil A B C p.fst p.snd p.fst p.snd = 0)
      (fun (p p' : F × F) => ObeliskV6.Forms.LagrangianPorts.bil A B C p.fst p.snd p'.fst p'.snd = 0)
      (ObeliskV6.Bridges.LagrangianNotions.lineOf u v)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LagrangianNotions.lagrangianPorts_iff

/--
info: def ObeliskV6.Bridges.LagrangianNotions.hypOrth : Nat → Nat × Nat → Nat × Nat → Bool :=
fun (n : Nat) (x y : Nat × Nat) => (x.fst * y.snd + x.snd * y.fst) % n == 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.LagrangianNotions.hypOrth

/--
info: 'ObeliskV6.Bridges.LagrangianNotions.hyperbolic_satisfies' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LagrangianNotions.hyperbolic_satisfies

/--
info: ObeliskV6.Bridges.LagrangianNotions.hyperbolic_satisfies :
  ([1, 2, 3, 4, 5, 6, 7].all fun (n : Nat) =>
      (ObeliskV6.Forms.Hyperbolic.lagrangians n).all
        (ObeliskV6.Bridges.LagrangianNotions.isLagrangianOn (ObeliskV6.Forms.allPairs n) (ObeliskV6.Forms.isoQ n)
          (ObeliskV6.Bridges.LagrangianNotions.hypOrth n))) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.LagrangianNotions.hyperbolic_satisfies

/--
info: 'ObeliskV6.Bridges.LagrangianNotions.hyperbolic_from_all_subsets' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LagrangianNotions.hyperbolic_from_all_subsets

/--
info: ObeliskV6.Bridges.LagrangianNotions.hyperbolic_from_all_subsets :
  ([1, 2, 3].all fun (n : Nat) =>
      List.filter
          (ObeliskV6.Bridges.LagrangianNotions.isLagrangianOn (ObeliskV6.Forms.allPairs n) (ObeliskV6.Forms.isoQ n)
            (ObeliskV6.Bridges.LagrangianNotions.hypOrth n))
          (ObeliskV6.Forms.subs (ObeliskV6.Forms.allPairs n)) ==
        ObeliskV6.Forms.Hyperbolic.lagrangians n) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.LagrangianNotions.hyperbolic_from_all_subsets

/--
info: 'ObeliskV6.Bridges.LagrangianNotions.hyperbolic_from_choose' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LagrangianNotions.hyperbolic_from_choose

/--
info: ObeliskV6.Bridges.LagrangianNotions.hyperbolic_from_choose :
  ([1, 2, 3, 4, 5].all fun (n : Nat) =>
      List.filter
          (ObeliskV6.Bridges.LagrangianNotions.isLagrangianOn (ObeliskV6.Forms.allPairs n) (ObeliskV6.Forms.isoQ n)
            (ObeliskV6.Bridges.LagrangianNotions.hypOrth n))
          (ObeliskV6.Forms.choose n (ObeliskV6.Forms.allPairs n)) ==
        ObeliskV6.Forms.Hyperbolic.lagrangians n) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.LagrangianNotions.hyperbolic_from_choose

/--
info: def ObeliskV6.Bridges.LagrangianNotions.cellOrth : Nat → Nat → Bool :=
fun (v w : Nat) => !ObeliskV6.Bridges.ManyCells.sympN v w
-/
#guard_msgs in
#print ObeliskV6.Bridges.LagrangianNotions.cellOrth

/--
info: def ObeliskV6.Bridges.LagrangianNotions.cellSpinZero : Nat → Bool :=
fun (v : Nat) => !ObeliskV6.Bridges.ManyCells.qN v
-/
#guard_msgs in
#print ObeliskV6.Bridges.LagrangianNotions.cellSpinZero

/--
info: 'ObeliskV6.Bridges.LagrangianNotions.manyCells_satisfies' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LagrangianNotions.manyCells_satisfies

/--
info: ObeliskV6.Bridges.LagrangianNotions.manyCells_satisfies :
  ObeliskV6.Bridges.ManyCells.lagrangians.all
      (ObeliskV6.Bridges.LagrangianNotions.isLagrangianOn (List.range 16) (fun (x : Nat) => true)
        ObeliskV6.Bridges.LagrangianNotions.cellOrth) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.LagrangianNotions.manyCells_satisfies

/--
info: 'ObeliskV6.Bridges.LagrangianNotions.manyCells_characterised' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LagrangianNotions.manyCells_characterised

/--
info: ObeliskV6.Bridges.LagrangianNotions.manyCells_characterised :
  (List.filter
          (ObeliskV6.Bridges.LagrangianNotions.isLagrangianOn (List.range 16) (fun (x : Nat) => true)
            ObeliskV6.Bridges.LagrangianNotions.cellOrth)
          (ObeliskV6.Forms.choose 4 (List.range 16))).isPerm
      ObeliskV6.Bridges.ManyCells.lagrangians =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.LagrangianNotions.manyCells_characterised

/--
info: 'ObeliskV6.Bridges.LagrangianNotions.bosonic_satisfies' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LagrangianNotions.bosonic_satisfies

/--
info: ObeliskV6.Bridges.LagrangianNotions.bosonic_satisfies :
  ObeliskV6.Bridges.Games.LagrangianSquare.bosonic.all
      (ObeliskV6.Bridges.LagrangianNotions.isLagrangianOn (List.range 16)
        ObeliskV6.Bridges.LagrangianNotions.cellSpinZero ObeliskV6.Bridges.LagrangianNotions.cellOrth) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.LagrangianNotions.bosonic_satisfies

/--
info: 'ObeliskV6.Bridges.LagrangianNotions.bosonic_characterised' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LagrangianNotions.bosonic_characterised

/--
info: ObeliskV6.Bridges.LagrangianNotions.bosonic_characterised :
  (List.filter
          (ObeliskV6.Bridges.LagrangianNotions.isLagrangianOn (List.range 16)
            ObeliskV6.Bridges.LagrangianNotions.cellSpinZero ObeliskV6.Bridges.LagrangianNotions.cellOrth)
          (ObeliskV6.Forms.choose 4 (List.range 16))).isPerm
      ObeliskV6.Bridges.Games.LagrangianSquare.bosonic =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.LagrangianNotions.bosonic_characterised
