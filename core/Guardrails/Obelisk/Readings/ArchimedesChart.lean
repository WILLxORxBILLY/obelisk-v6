import Obelisk.Readings.ArchimedesChart

/-! # Guard entries for `Obelisk.Readings.ArchimedesChart`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/ArchimedesChart.lean` -/

/--
info: def Obelisk.ArchimedesChart.chartSq : Rat → Rat → Rat :=
fun (x y : Rat) => y ^ 2 - x ^ 2
-/
#guard_msgs in
#print Obelisk.ArchimedesChart.chartSq

/--
info: 'Obelisk.ArchimedesChart.chart_distance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ArchimedesChart.chart_distance

/--
info: Obelisk.ArchimedesChart.chart_distance (x y : Rat) : Obelisk.ArchimedesChart.chartSq x y + x ^ 2 = y ^ 2
-/
#guard_msgs in
#check Obelisk.ArchimedesChart.chart_distance

/--
info: 'Obelisk.ArchimedesChart.chart_setpoints' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ArchimedesChart.chart_setpoints

/--
info: Obelisk.ArchimedesChart.chart_setpoints (x y : Rat) :
  Obelisk.ArchimedesChart.chartSq x x = 0 ∧ Obelisk.ArchimedesChart.chartSq y y = 0
-/
#guard_msgs in
#check Obelisk.ArchimedesChart.chart_setpoints

/--
info: 'Obelisk.ArchimedesChart.chart_in_half_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ArchimedesChart.chart_in_half_ball

/--
info: Obelisk.ArchimedesChart.chart_in_half_ball (x y : Rat) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
  0 ≤ Obelisk.ArchimedesChart.chartSq x y ∧ Obelisk.ArchimedesChart.chartSq x y + x ^ 2 ≤ 1
-/
#guard_msgs in
#check Obelisk.ArchimedesChart.chart_in_half_ball

/--
info: 'Obelisk.ArchimedesChart.shell_slice_hatbox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ArchimedesChart.shell_slice_hatbox

/--
info: Obelisk.ArchimedesChart.shell_slice_hatbox (z y₁ y₂ : Rat) :
  Obelisk.ArchimedesChart.chartSq z y₂ - Obelisk.ArchimedesChart.chartSq z y₁ = y₂ ^ 2 - y₁ ^ 2
-/
#guard_msgs in
#check Obelisk.ArchimedesChart.shell_slice_hatbox

/--
info: 'Obelisk.ArchimedesChart.slice_ball_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ArchimedesChart.slice_ball_unique

/--
info: Obelisk.ArchimedesChart.slice_ball_unique (c R2 : Rat) :
  (∀ (x : Rat), 0 < x → x ≤ 1 → R2 - (x - c) ^ 2 = 1 - x ^ 2) ↔ c = 0 ∧ R2 = 1
-/
#guard_msgs in
#check Obelisk.ArchimedesChart.slice_ball_unique

/--
info: 'Obelisk.ArchimedesChart.slope_slices_round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ArchimedesChart.slope_slices_round

/--
info: Obelisk.ArchimedesChart.slope_slices_round (m c R2 : Rat) :
  (∀ (x : Rat), 0 < x → x ≤ 1 → m ^ 2 * (1 - x ^ 2) = R2 - c * x ^ 2) ↔ R2 = m ^ 2 ∧ c = m ^ 2
-/
#guard_msgs in
#check Obelisk.ArchimedesChart.slope_slices_round

/--
info: 'Obelisk.ArchimedesChart.euclidean_round_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ArchimedesChart.euclidean_round_iff

/--
info: Obelisk.ArchimedesChart.euclidean_round_iff (m : Rat) (hm : 0 < m) :
  (∀ (x : Rat), 0 < x → x ≤ 1 → m ^ 2 * (1 - x ^ 2) = m ^ 2 - x ^ 2) ↔ m = 1
-/
#guard_msgs in
#check Obelisk.ArchimedesChart.euclidean_round_iff

/--
info: 'Obelisk.ArchimedesChart.metric_equal_arms_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ArchimedesChart.metric_equal_arms_iff

/--
info: Obelisk.ArchimedesChart.metric_equal_arms_iff (m c d : Rat) (hd : d ≠ 0) : (m * d) ^ 2 = c * d ^ 2 ↔ m ^ 2 = c
-/
#guard_msgs in
#check Obelisk.ArchimedesChart.metric_equal_arms_iff

/--
info: def Obelisk.ArchimedesChart.blockDet : Rat → Rat → Rat → Rat :=
fun (t a b : Rat) => (t + a) / 2 * ((t - a) / 2) - (b / 2) ^ 2
-/
#guard_msgs in
#print Obelisk.ArchimedesChart.blockDet

/--
info: 'Obelisk.ArchimedesChart.block_det_mirror_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ArchimedesChart.block_det_mirror_odd

/--
info: Obelisk.ArchimedesChart.block_det_mirror_odd (x y co si : Rat) (unit : co ^ 2 + si ^ 2 = 1) :
  Obelisk.ArchimedesChart.blockDet x (y * co) (y * si) = (x ^ 2 - y ^ 2) / 4 ∧
    Obelisk.ArchimedesChart.blockDet y (x * co) (x * si) = (y ^ 2 - x ^ 2) / 4 ∧
      Obelisk.ArchimedesChart.blockDet y (x * co) (x * si) = -Obelisk.ArchimedesChart.blockDet x (y * co) (y * si)
-/
#guard_msgs in
#check Obelisk.ArchimedesChart.block_det_mirror_odd

/--
info: 'Obelisk.ArchimedesChart.coherence_eq_partner_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ArchimedesChart.coherence_eq_partner_det

/--
info: Obelisk.ArchimedesChart.coherence_eq_partner_det (x y u w co si : Rat) (unit : co ^ 2 + si ^ 2 = 1)
  (chart : u ^ 2 + w ^ 2 + x ^ 2 = y ^ 2) : (u ^ 2 + w ^ 2) / 4 = Obelisk.ArchimedesChart.blockDet y (x * co) (x * si)
-/
#guard_msgs in
#check Obelisk.ArchimedesChart.coherence_eq_partner_det

/--
info: 'Obelisk.ArchimedesChart.offdiag_eq_gap_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ArchimedesChart.offdiag_eq_gap_product

/--
info: Obelisk.ArchimedesChart.offdiag_eq_gap_product (μ ν b₁ b₂ l₁ l₂ : Rat) (sum : l₁ + l₂ = μ + ν)
  (prod : l₁ * l₂ = μ * ν - (b₁ ^ 2 + b₂ ^ 2)) : b₁ ^ 2 + b₂ ^ 2 = (l₁ - μ) * (μ - l₂)
-/
#guard_msgs in
#check Obelisk.ArchimedesChart.offdiag_eq_gap_product

/--
info: 'Obelisk.ArchimedesChart.partner_eigenvalues_are_gaps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ArchimedesChart.partner_eigenvalues_are_gaps

/--
info: Obelisk.ArchimedesChart.partner_eigenvalues_are_gaps (x y co si : Rat) (unit : co ^ 2 + si ^ 2 = 1) :
  have l₁ := (1 + y) / 2;
  have l₂ := (1 - y) / 2;
  have μ := (1 + x) / 2;
  have charPoly := fun (e : Rat) => ((y + x * co) / 2 - e) * ((y - x * co) / 2 - e) - (x * si / 2) ^ 2;
  charPoly (l₁ - μ) = 0 ∧ charPoly (μ - l₂) = 0
-/
#guard_msgs in
#check Obelisk.ArchimedesChart.partner_eigenvalues_are_gaps

/--
info: 'Obelisk.ArchimedesChart.cell_iff_upper_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ArchimedesChart.cell_iff_upper_gt

/--
info: Obelisk.ArchimedesChart.cell_iff_upper_gt (x y : Rat) :
  0 < x ∧ x ≤ y ∧ y ≤ 1 ↔ ((1 + y) / 2 + (1 - y) / 2) / 2 < (1 + x) / 2 ∧ (1 + x) / 2 ≤ (1 + y) / 2 ∧ 0 ≤ (1 - y) / 2
-/
#guard_msgs in
#check Obelisk.ArchimedesChart.cell_iff_upper_gt

/--
info: def Obelisk.ArchimedesChart.cellBox : Rat → Rat → Rat → Rat → Rat :=
fun (x₁ x₂ y₁ y₂ : Rat) => (x₂ - x₁) * (y₂ ^ 2 - y₁ ^ 2) / 2
-/
#guard_msgs in
#print Obelisk.ArchimedesChart.cellBox

/--
info: 'Obelisk.ArchimedesChart.cellBox_additive_in_m' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ArchimedesChart.cellBox_additive_in_m

/--
info: Obelisk.ArchimedesChart.cellBox_additive_in_m (x₁ x₂ x₃ y₁ y₂ : Rat) :
  Obelisk.ArchimedesChart.cellBox x₁ x₃ y₁ y₂ =
    Obelisk.ArchimedesChart.cellBox x₁ x₂ y₁ y₂ + Obelisk.ArchimedesChart.cellBox x₂ x₃ y₁ y₂
-/
#guard_msgs in
#check Obelisk.ArchimedesChart.cellBox_additive_in_m

/--
info: 'Obelisk.ArchimedesChart.cellBox_translation_invariant_in_m' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ArchimedesChart.cellBox_translation_invariant_in_m

/--
info: Obelisk.ArchimedesChart.cellBox_translation_invariant_in_m (x₁ x₂ y₁ y₂ t : Rat) :
  Obelisk.ArchimedesChart.cellBox (x₁ + t) (x₂ + t) y₁ y₂ = Obelisk.ArchimedesChart.cellBox x₁ x₂ y₁ y₂
-/
#guard_msgs in
#check Obelisk.ArchimedesChart.cellBox_translation_invariant_in_m

/--
info: 'Obelisk.ArchimedesChart.flat_is_quadrant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ArchimedesChart.flat_is_quadrant

/--
info: Obelisk.ArchimedesChart.flat_is_quadrant (j m : Rat) : 0 < m ∧ m ≤ j ↔ 0 ≤ j - m ∧ j - m < j + m
-/
#guard_msgs in
#check Obelisk.ArchimedesChart.flat_is_quadrant

/--
info: 'Obelisk.ArchimedesChart.interval_isometry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ArchimedesChart.interval_isometry

/--
info: Obelisk.ArchimedesChart.interval_isometry (g : Rat → Rat) (a b : Rat) (hab : a < b)
  (iso : ∀ (p q : Rat), a ≤ p → p ≤ b → a ≤ q → q ≤ b → (g p - g q) ^ 2 = (p - q) ^ 2) :
  (∀ (q : Rat), a ≤ q → q ≤ b → g q = g a + (q - a)) ∨ ∀ (q : Rat), a ≤ q → q ≤ b → g q = g a - (q - a)
-/
#guard_msgs in
#check Obelisk.ArchimedesChart.interval_isometry
