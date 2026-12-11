import ObeliskV6.Analysis.Information.UnreadEntropy

/-! # Guard entries for `ObeliskV6.Analysis.Information.UnreadEntropy`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.UnreadEntropy — `ObeliskV6/Analysis/Information/UnreadEntropy.lean` -/

/--
info: def ObeliskV6.Analysis.Information.UnreadEntropy.F : ℝ → ℝ :=
fun (r : ℝ) => Real.binEntropy ((1 + r) / 2) - (1 - r ^ 2) * Real.log 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.UnreadEntropy.F

/--
info: def ObeliskV6.Analysis.Information.UnreadEntropy.G : ℝ → ℝ :=
fun (r : ℝ) => (Real.log (1 - r) - Real.log (1 + r)) / 2 + 2 * r * Real.log 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.UnreadEntropy.G

/--
info: 'ObeliskV6.Analysis.Information.UnreadEntropy.hasDerivAt_F' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.UnreadEntropy.hasDerivAt_F

/--
info: ObeliskV6.Analysis.Information.UnreadEntropy.hasDerivAt_F {r : ℝ} (h0 : -1 < r) (h1 : r < 1) :
  HasDerivAt ObeliskV6.Analysis.Information.UnreadEntropy.F (ObeliskV6.Analysis.Information.UnreadEntropy.G r) r
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.UnreadEntropy.hasDerivAt_F

/--
info: 'ObeliskV6.Analysis.Information.UnreadEntropy.hasDerivAt_G' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.UnreadEntropy.hasDerivAt_G

/--
info: ObeliskV6.Analysis.Information.UnreadEntropy.hasDerivAt_G {r : ℝ} (h0 : -1 < r) (h1 : r < 1) :
  HasDerivAt ObeliskV6.Analysis.Information.UnreadEntropy.G (2 * Real.log 2 - 1 / (1 - r ^ 2)) r
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.UnreadEntropy.hasDerivAt_G

/--
info: 'ObeliskV6.Analysis.Information.UnreadEntropy.G_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.UnreadEntropy.G_zero

/--
info: ObeliskV6.Analysis.Information.UnreadEntropy.G_zero : ObeliskV6.Analysis.Information.UnreadEntropy.G 0 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.UnreadEntropy.G_zero

/--
info: 'ObeliskV6.Analysis.Information.UnreadEntropy.G_concave' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.UnreadEntropy.G_concave

/--
info: ObeliskV6.Analysis.Information.UnreadEntropy.G_concave :
  ConcaveOn ℝ (Set.Ico 0 1) ObeliskV6.Analysis.Information.UnreadEntropy.G
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.UnreadEntropy.G_concave

/--
info: 'ObeliskV6.Analysis.Information.UnreadEntropy.G_chord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.UnreadEntropy.G_chord

/--
info: ObeliskV6.Analysis.Information.UnreadEntropy.G_chord {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r < 1) :
  s * ObeliskV6.Analysis.Information.UnreadEntropy.G r ≤ r * ObeliskV6.Analysis.Information.UnreadEntropy.G s
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.UnreadEntropy.G_chord

/--
info: 'ObeliskV6.Analysis.Information.UnreadEntropy.F_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.UnreadEntropy.F_zero

/--
info: ObeliskV6.Analysis.Information.UnreadEntropy.F_zero : ObeliskV6.Analysis.Information.UnreadEntropy.F 0 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.UnreadEntropy.F_zero

/--
info: 'ObeliskV6.Analysis.Information.UnreadEntropy.F_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.UnreadEntropy.F_one

/--
info: ObeliskV6.Analysis.Information.UnreadEntropy.F_one : ObeliskV6.Analysis.Information.UnreadEntropy.F 1 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.UnreadEntropy.F_one

/--
info: 'ObeliskV6.Analysis.Information.UnreadEntropy.F_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.UnreadEntropy.F_continuous

/--
info: ObeliskV6.Analysis.Information.UnreadEntropy.F_continuous : Continuous ObeliskV6.Analysis.Information.UnreadEntropy.F
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.UnreadEntropy.F_continuous

/--
info: 'ObeliskV6.Analysis.Information.UnreadEntropy.F_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.UnreadEntropy.F_nonneg

/--
info: ObeliskV6.Analysis.Information.UnreadEntropy.F_nonneg {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
  0 ≤ ObeliskV6.Analysis.Information.UnreadEntropy.F r
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.UnreadEntropy.F_nonneg

/--
info: 'ObeliskV6.Analysis.Information.UnreadEntropy.vn_deficit_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.UnreadEntropy.vn_deficit_le

/--
info: ObeliskV6.Analysis.Information.UnreadEntropy.vn_deficit_le {r : ℝ} (h : |r| ≤ 1) :
  1 - Real.binEntropy ((1 + r) / 2) / Real.log 2 ≤ r ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.UnreadEntropy.vn_deficit_le

/--
info: 'ObeliskV6.Analysis.Information.UnreadEntropy.min_deficit_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.UnreadEntropy.min_deficit_eq

/--
info: ObeliskV6.Analysis.Information.UnreadEntropy.min_deficit_eq (r : ℝ) :
  1 - -Real.logb 2 ((1 + |r|) / 2) = Real.logb 2 (1 + |r|)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.UnreadEntropy.min_deficit_eq

/--
info: 'ObeliskV6.Analysis.Information.UnreadEntropy.collision_deficit_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.UnreadEntropy.collision_deficit_eq

/--
info: ObeliskV6.Analysis.Information.UnreadEntropy.collision_deficit_eq (r : ℝ) :
  ((1 + r) / 2) ^ 2 + ((1 - r) / 2) ^ 2 = (1 + r ^ 2) / 2 ∧ 1 - -Real.logb 2 ((1 + r ^ 2) / 2) = Real.logb 2 (1 + r ^ 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.UnreadEntropy.collision_deficit_eq
