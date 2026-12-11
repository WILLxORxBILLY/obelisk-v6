import ObeliskV6.Analysis.Information.MemoryPolygon

/-! # Guard entries for `ObeliskV6.Analysis.Information.MemoryPolygon`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.MemoryPolygon — `ObeliskV6/Analysis/Information/MemoryPolygon.lean` -/

/--
info: 'ObeliskV6.Analysis.Information.MemoryPolygon.cos_gap_c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryPolygon.cos_gap_c

/--
info: ObeliskV6.Analysis.Information.MemoryPolygon.cos_gap_c (k : ℕ) (c : ℝ) (n : ℤ) (hk : 0 < k) (hc0 : 0 ≤ c)
  (hc : c ≤ Real.pi / (↑k : ℝ)) : Real.cos (c + 2 * Real.pi * (↑n : ℝ) / (↑k : ℝ)) ≤ Real.cos c
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryPolygon.cos_gap_c

/--
info: 'ObeliskV6.Analysis.Information.MemoryPolygon.cos_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryPolygon.cos_gap

/--
info: ObeliskV6.Analysis.Information.MemoryPolygon.cos_gap (m k : ℕ) (n : ℤ) (hk : 3 ≤ k) (hkm : k ≤ m) :
  Real.cos (Real.pi / (↑m : ℝ) + 2 * Real.pi * (↑n : ℝ) / (↑k : ℝ)) ≤ Real.cos (Real.pi / (↑m : ℝ))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryPolygon.cos_gap

/--
info: def ObeliskV6.Analysis.Information.MemoryPolygon.v : ℝ → ℝ × ℝ :=
fun (φ : ℝ) => (Real.cos φ, Real.sin φ)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.MemoryPolygon.v

/--
info: def ObeliskV6.Analysis.Information.MemoryPolygon.refl : ℝ → ℝ × ℝ → ℝ × ℝ :=
fun (β : ℝ) (x : ℝ × ℝ) =>
  (Real.cos (2 * β) * x.1 + Real.sin (2 * β) * x.2, Real.sin (2 * β) * x.1 - Real.cos (2 * β) * x.2)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.MemoryPolygon.refl

/--
info: 'ObeliskV6.Analysis.Information.MemoryPolygon.refl_v' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryPolygon.refl_v

/--
info: ObeliskV6.Analysis.Information.MemoryPolygon.refl_v (β φ : ℝ) :
  ObeliskV6.Analysis.Information.MemoryPolygon.refl β (ObeliskV6.Analysis.Information.MemoryPolygon.v φ) =
    ObeliskV6.Analysis.Information.MemoryPolygon.v (2 * β - φ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryPolygon.refl_v

/--
info: 'ObeliskV6.Analysis.Information.MemoryPolygon.dot_v' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryPolygon.dot_v

/--
info: ObeliskV6.Analysis.Information.MemoryPolygon.dot_v (φ ψ : ℝ) :
  (ObeliskV6.Analysis.Information.MemoryPolygon.v φ).1 * (ObeliskV6.Analysis.Information.MemoryPolygon.v ψ).1 +
      (ObeliskV6.Analysis.Information.MemoryPolygon.v φ).2 * (ObeliskV6.Analysis.Information.MemoryPolygon.v ψ).2 =
    Real.cos (φ - ψ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryPolygon.dot_v

/--
info: 'ObeliskV6.Analysis.Information.MemoryPolygon.polygon_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryPolygon.polygon_invariant

/--
info: ObeliskV6.Analysis.Information.MemoryPolygon.polygon_invariant (m k : ℕ) (hk : 3 ≤ k) (hkm : k ≤ m) (a : ℝ) (ha : 0 ≤ a)
  (hA : a * Real.cos (Real.pi / (↑m : ℝ)) ≤ Real.cos (Real.pi / (↑k : ℝ))) (j l : ℤ) (β : ℝ)
  (hβ : β = 0 ∨ β = Real.pi / (↑m : ℝ)) :
  have α := Real.pi / (2 * (↑m : ℝ)) - Real.pi / (2 * (↑k : ℝ));
  have x :=
    ObeliskV6.Analysis.Information.MemoryPolygon.refl β
      (ObeliskV6.Analysis.Information.MemoryPolygon.v (α + 2 * Real.pi * (↑j : ℝ) / (↑k : ℝ)));
  have n := ObeliskV6.Analysis.Information.MemoryPolygon.v (α + Real.pi / (↑k : ℝ) + 2 * Real.pi * (↑l : ℝ) / (↑k : ℝ));
  n.1 * (a * x.1) + n.2 * (a * x.2) ≤ Real.cos (Real.pi / (↑k : ℝ))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryPolygon.polygon_invariant

/--
info: 'ObeliskV6.Analysis.Information.MemoryPolygon.polygon_invariant_bisector' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryPolygon.polygon_invariant_bisector

/--
info: ObeliskV6.Analysis.Information.MemoryPolygon.polygon_invariant_bisector (m k : ℕ) (hk : 3 ≤ k) (hkm : k ≤ m) (a : ℝ)
  (ha : 0 ≤ a) (hA : a * Real.cos (Real.pi / (↑k : ℝ) - Real.pi / (↑m : ℝ)) ≤ Real.cos (Real.pi / (↑k : ℝ))) (j l : ℤ)
  (β : ℝ) (hβ : β = 0 ∨ β = Real.pi / (↑m : ℝ)) :
  have α := Real.pi / (2 * (↑m : ℝ));
  have x :=
    ObeliskV6.Analysis.Information.MemoryPolygon.refl β
      (ObeliskV6.Analysis.Information.MemoryPolygon.v (α + 2 * Real.pi * (↑j : ℝ) / (↑k : ℝ)));
  have n := ObeliskV6.Analysis.Information.MemoryPolygon.v (α + Real.pi / (↑k : ℝ) + 2 * Real.pi * (↑l : ℝ) / (↑k : ℝ));
  n.1 * (a * x.1) + n.2 * (a * x.2) ≤ Real.cos (Real.pi / (↑k : ℝ))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryPolygon.polygon_invariant_bisector

/--
info: 'ObeliskV6.Analysis.Information.MemoryPolygon.index_at_threshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryPolygon.index_at_threshold

/--
info: ObeliskV6.Analysis.Information.MemoryPolygon.index_at_threshold (m k : ℝ) (hm : Real.cos (Real.pi / m) ≠ 0) :
  2 * (Real.cos (Real.pi / k) / Real.cos (Real.pi / m)) ^ 2 * (1 + Real.cos (2 * Real.pi / m)) =
    4 * Real.cos (Real.pi / k) ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryPolygon.index_at_threshold

/--
info: 'ObeliskV6.Analysis.Information.MemoryPolygon.index_bisector' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryPolygon.index_bisector

/--
info: ObeliskV6.Analysis.Information.MemoryPolygon.index_bisector (m k : ℝ) :
  2 * (Real.cos (Real.pi / k) / Real.cos (Real.pi / k - Real.pi / m)) ^ 2 * (1 + Real.cos (2 * Real.pi / m)) =
    4 * Real.cos (Real.pi / k) ^ 2 * Real.cos (Real.pi / m) ^ 2 / Real.cos (Real.pi / k - Real.pi / m) ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryPolygon.index_bisector
