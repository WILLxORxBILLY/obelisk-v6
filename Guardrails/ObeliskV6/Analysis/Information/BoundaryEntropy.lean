import ObeliskV6.Analysis.Information.BoundaryEntropy

/-! # Guard entries for `ObeliskV6.Analysis.Information.BoundaryEntropy`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.BoundaryEntropy — `ObeliskV6/Analysis/Information/BoundaryEntropy.lean` -/

/--
info: 'ObeliskV6.Analysis.Information.BoundaryEntropy.shannon_eq_ent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.BoundaryEntropy.shannon_eq_ent

/--
info: ObeliskV6.Analysis.Information.BoundaryEntropy.shannon_eq_ent (r : ℝ) :
  ObeliskV6.Analysis.Information.FormEntropy.shannon r =
    ObeliskV6.Analysis.Information.Shannon.ent ![(1 + r) / 2, (1 - r) / 2]
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.BoundaryEntropy.shannon_eq_ent

/--
info: def ObeliskV6.Analysis.Information.BoundaryEntropy.foldCost : ℝ → ℝ :=
fun (h : ℝ) => Real.log 2 - Real.binEntropy (1 - h / 2)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.BoundaryEntropy.foldCost

/--
info: 'ObeliskV6.Analysis.Information.BoundaryEntropy.foldCost_eq_shannon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.BoundaryEntropy.foldCost_eq_shannon

/--
info: ObeliskV6.Analysis.Information.BoundaryEntropy.foldCost_eq_shannon (r : ℝ) :
  ObeliskV6.Analysis.Information.BoundaryEntropy.foldCost (1 - r) =
    Real.log 2 - ObeliskV6.Analysis.Information.FormEntropy.shannon r
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.BoundaryEntropy.foldCost_eq_shannon

/--
info: 'ObeliskV6.Analysis.Information.BoundaryEntropy.fold_cost_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.BoundaryEntropy.fold_cost_eq

/--
info: ObeliskV6.Analysis.Information.BoundaryEntropy.fold_cost_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
  ObeliskV6.Analysis.Information.Shannon.loss ObeliskV6.Analysis.Information.Shannon.forget
      ![(1 + r) / 2, (1 - r) / 2] =
    ObeliskV6.Analysis.Information.BoundaryEntropy.foldCost (1 - r)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.BoundaryEntropy.fold_cost_eq

/--
info: 'ObeliskV6.Analysis.Information.BoundaryEntropy.foldCost_strictAnti' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.BoundaryEntropy.foldCost_strictAnti

/--
info: ObeliskV6.Analysis.Information.BoundaryEntropy.foldCost_strictAnti :
  StrictAntiOn ObeliskV6.Analysis.Information.BoundaryEntropy.foldCost (Set.Icc 0 1)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.BoundaryEntropy.foldCost_strictAnti

/--
info: 'ObeliskV6.Analysis.Information.BoundaryEntropy.foldCost_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.BoundaryEntropy.foldCost_zero

/--
info: ObeliskV6.Analysis.Information.BoundaryEntropy.foldCost_zero :
  ObeliskV6.Analysis.Information.BoundaryEntropy.foldCost 0 = Real.log 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.BoundaryEntropy.foldCost_zero

/--
info: 'ObeliskV6.Analysis.Information.BoundaryEntropy.foldCost_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.BoundaryEntropy.foldCost_one

/--
info: ObeliskV6.Analysis.Information.BoundaryEntropy.foldCost_one :
  ObeliskV6.Analysis.Information.BoundaryEntropy.foldCost 1 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.BoundaryEntropy.foldCost_one

/--
info: 'ObeliskV6.Analysis.Information.BoundaryEntropy.pure_cost_is_order_parameter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.BoundaryEntropy.pure_cost_is_order_parameter

/--
info: ObeliskV6.Analysis.Information.BoundaryEntropy.pure_cost_is_order_parameter (e : ℕ → ℚ)
  (he : ObeliskV6.Cited.ZSMV.Eq_4_4 ObeliskV6.Fusion.vec2.size (fun (x : ℕ) => 1) e) :
  ObeliskV6.Analysis.Information.BoundaryEntropy.foldCost 0 = Real.log (↑(e 0) : ℝ) ∧
    ObeliskV6.Analysis.Information.BoundaryEntropy.foldCost 0 = ObeliskV6.Analysis.FoldBit.loss 0 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.BoundaryEntropy.pure_cost_is_order_parameter

/--
info: 'ObeliskV6.Analysis.Information.BoundaryEntropy.qubit_fold_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.BoundaryEntropy.qubit_fold_cost

/--
info: ObeliskV6.Analysis.Information.BoundaryEntropy.qubit_fold_cost (x y : ℝ) :
  ObeliskV6.Analysis.FoldBit.loss x y =
    ObeliskV6.Analysis.Information.BoundaryEntropy.foldCost (1 - y) -
      ObeliskV6.Analysis.Information.BoundaryEntropy.foldCost (1 - x)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.BoundaryEntropy.qubit_fold_cost

/--
info: 'ObeliskV6.Analysis.Information.BoundaryEntropy.boundary_iff_cost_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.BoundaryEntropy.boundary_iff_cost_eq

/--
info: ObeliskV6.Analysis.Information.BoundaryEntropy.boundary_iff_cost_eq {Θ : Type} (p : Obelisk.Pt ℝ Θ) (h0 : 0 ≤ p.h)
  (h1 : p.h < 1) (hr : 0 ≤ p.r) (hr1 : p.r ≤ 1) :
  Obelisk.OnLateralInterface p ↔
    ObeliskV6.Analysis.Information.BoundaryEntropy.foldCost (1 - p.r) =
      ObeliskV6.Analysis.Information.BoundaryEntropy.foldCost p.h
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.BoundaryEntropy.boundary_iff_cost_eq

/--
info: 'ObeliskV6.Analysis.Information.BoundaryEntropy.exterior_iff_cost_gt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.BoundaryEntropy.exterior_iff_cost_gt

/--
info: ObeliskV6.Analysis.Information.BoundaryEntropy.exterior_iff_cost_gt {Θ : Type} (p : Obelisk.Pt ℝ Θ) (h0 : 0 ≤ p.h)
  (h1 : p.h < 1) (hr : 0 ≤ p.r) (hr1 : p.r ≤ 1) :
  1 - p.h < p.r ↔
    ObeliskV6.Analysis.Information.BoundaryEntropy.foldCost p.h <
      ObeliskV6.Analysis.Information.BoundaryEntropy.foldCost (1 - p.r)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.BoundaryEntropy.exterior_iff_cost_gt
