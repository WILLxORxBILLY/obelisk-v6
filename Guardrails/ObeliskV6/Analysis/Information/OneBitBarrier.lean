import ObeliskV6.Analysis.Information.OneBitBarrier

/-! # Guard entries for `ObeliskV6.Analysis.Information.OneBitBarrier`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.OneBitBarrier — `ObeliskV6/Analysis/Information/OneBitBarrier.lean` -/

/--
info: 'ObeliskV6.Analysis.Information.OneBitBarrier.barrier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitBarrier.barrier

/--
info: ObeliskV6.Analysis.Information.OneBitBarrier.barrier (A : Finset ℝ) (h0 : 0 ∉ A) (h1 : 1 ∈ A) (hm1 : -1 ∈ A)
  (w : ℝ → ℝ → ℝ) (hnn : ∀ (t a : ℝ), 0 ≤ w t a) (htot : ∀ (t : ℝ), ∑ a ∈ A, w t a = 1)
  (hcont : ∀ (a : ℝ), Continuous fun (t : ℝ) => w t a) (hstart : ∀ a ∈ A, w 0 a = if a = 1 then 1 else 0)
  (hend : ∀ a ∈ A, w 1 a = if a = -1 then 1 else 0) : ∃ t ∈ Set.Icc 0 1, ∑ a ∈ A, w t a ^ 2 ≤ 1 / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitBarrier.barrier

/--
info: 'ObeliskV6.Analysis.Information.OneBitBarrier.straight_path' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitBarrier.straight_path

/--
info: ObeliskV6.Analysis.Information.OneBitBarrier.straight_path (t : ℝ) :
  1 / 2 ≤ (1 - t) ^ 2 + t ^ 2 ∧ ((1 - t) ^ 2 + t ^ 2 = 1 / 2 ↔ t = 1 / 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitBarrier.straight_path

/--
info: 'ObeliskV6.Analysis.Information.OneBitBarrier.collision_entropy_ge_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitBarrier.collision_entropy_ge_one

/--
info: ObeliskV6.Analysis.Information.OneBitBarrier.collision_entropy_ge_one {C : ℝ} (hC : 0 < C) (h : C ≤ 1 / 2) :
  1 ≤ -Real.logb 2 C
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitBarrier.collision_entropy_ge_one

/--
info: 'ObeliskV6.Analysis.Information.OneBitBarrier.two_point_collision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitBarrier.two_point_collision

/--
info: ObeliskV6.Analysis.Information.OneBitBarrier.two_point_collision (p : ℝ) :
  -Real.log ((1 - p) ^ 2 + p ^ 2) = ObeliskV6.Analysis.Information.FormEntropy.collision (1 - 2 * p)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitBarrier.two_point_collision

/--
info: 'ObeliskV6.Analysis.Information.OneBitBarrier.barrier_iff_center' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitBarrier.barrier_iff_center

/--
info: ObeliskV6.Analysis.Information.OneBitBarrier.barrier_iff_center (p : ℝ) : (1 - p) ^ 2 + p ^ 2 = 1 / 2 ↔ 1 - 2 * p = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitBarrier.barrier_iff_center

/--
info: 'ObeliskV6.Analysis.Information.OneBitBarrier.same_bit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitBarrier.same_bit

/--
info: ObeliskV6.Analysis.Information.OneBitBarrier.same_bit :
  ObeliskV6.Analysis.Information.Shannon.ent ![1 / 2, 1 / 2] = Real.log 2 ∧
    ObeliskV6.Analysis.Information.BoundaryEntropy.foldCost 0 = Real.log 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitBarrier.same_bit

/--
info: 'ObeliskV6.Analysis.Information.OneBitBarrier.coherent_path' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitBarrier.coherent_path

/--
info: ObeliskV6.Analysis.Information.OneBitBarrier.coherent_path (t : ℝ) :
  Real.sin (Real.pi * t) ^ 2 + 0 ^ 2 + Real.cos (Real.pi * t) ^ 2 = 1 ^ 2 ∧
    ObeliskV6.Analysis.Information.FormEntropy.shannon 1 = 0 ∧
      ObeliskV6.Analysis.Information.BlochBall.readEnt (Real.sin (Real.pi * (1 / 2)), 0, Real.cos (Real.pi * (1 / 2)))
          (0, 0, 1) =
        Real.log 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitBarrier.coherent_path

/--
info: 'ObeliskV6.Analysis.Information.OneBitBarrier.purity_dominant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitBarrier.purity_dominant

/--
info: ObeliskV6.Analysis.Information.OneBitBarrier.purity_dominant (r : ℝ) :
  1 / 2 < (1 + r ^ 2) / 2 ↔ (1 + r) / 2 ≠ (1 - r) / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitBarrier.purity_dominant
