import ObeliskV6.Analysis.Substrate.RevolutionVolumes

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.RevolutionVolumes`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.RevolutionVolumes — `ObeliskV6/Analysis/Substrate/RevolutionVolumes.lean` -/

/--
info: @[reducible] def Obelisk.Substrate.Revolution.Point : Type :=
EuclideanSpace ℝ (Fin 2) × ℝ
-/
#guard_msgs in
#print Obelisk.Substrate.Revolution.Point

/--
info: def Obelisk.Substrate.Revolution.cone : Set Obelisk.Substrate.Revolution.Point :=
{p : Obelisk.Substrate.Revolution.Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ 1 - p.2}
-/
#guard_msgs in
#print Obelisk.Substrate.Revolution.cone

/--
info: def Obelisk.Substrate.Revolution.cylinder : Set Obelisk.Substrate.Revolution.Point :=
{p : Obelisk.Substrate.Revolution.Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ 1}
-/
#guard_msgs in
#print Obelisk.Substrate.Revolution.cylinder

/--
info: 'Obelisk.Substrate.Revolution.cone_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Revolution.cone_isClosed

/--
info: Obelisk.Substrate.Revolution.cone_isClosed : IsClosed Obelisk.Substrate.Revolution.cone
-/
#guard_msgs in
#check Obelisk.Substrate.Revolution.cone_isClosed

/--
info: 'Obelisk.Substrate.Revolution.cylinder_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Revolution.cylinder_isClosed

/--
info: Obelisk.Substrate.Revolution.cylinder_isClosed : IsClosed Obelisk.Substrate.Revolution.cylinder
-/
#guard_msgs in
#check Obelisk.Substrate.Revolution.cylinder_isClosed

/--
info: 'Obelisk.Substrate.Revolution.volume_slices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Revolution.volume_slices

/--
info: Obelisk.Substrate.Revolution.volume_slices (r : ℝ → ℝ) (hr : Continuous r) (hr0 : ∀ z ∈ Set.Icc 0 1, 0 ≤ r z) :
  (MeasureTheory.volume : Set Obelisk.Substrate.Revolution.Point → ENNReal)
      {p : Obelisk.Substrate.Revolution.Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ r p.2} =
    ENNReal.ofReal (∫ (z : ℝ) in 0..1, r z ^ 2 * Real.pi)
-/
#guard_msgs in
#check Obelisk.Substrate.Revolution.volume_slices

/--
info: 'Obelisk.Substrate.Revolution.volume_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Revolution.volume_cone

/--
info: Obelisk.Substrate.Revolution.volume_cone :
  (MeasureTheory.volume : Set Obelisk.Substrate.Revolution.Point → ENNReal) Obelisk.Substrate.Revolution.cone =
    ENNReal.ofReal (Real.pi / 3)
-/
#guard_msgs in
#check Obelisk.Substrate.Revolution.volume_cone

/--
info: 'Obelisk.Substrate.Revolution.volume_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Revolution.volume_cylinder

/--
info: Obelisk.Substrate.Revolution.volume_cylinder :
  (MeasureTheory.volume : Set Obelisk.Substrate.Revolution.Point → ENNReal) Obelisk.Substrate.Revolution.cylinder =
    ENNReal.ofReal Real.pi
-/
#guard_msgs in
#check Obelisk.Substrate.Revolution.volume_cylinder
