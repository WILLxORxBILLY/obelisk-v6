import ObeliskV6.Analysis.Substrate.Dual

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.Dual`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.Dual — `ObeliskV6/Analysis/Substrate/Dual.lean` -/

/--
info: 'Obelisk.Substrate.form_add_both' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_add_both

/--
info: Obelisk.Substrate.form_add_both.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x y z w : E) :
  Obelisk.Substrate.form J (x + y) (z + w) =
    Obelisk.Substrate.form J x z + Obelisk.Substrate.form J x w + Obelisk.Substrate.form J y z +
      Obelisk.Substrate.form J y w
-/
#guard_msgs in
#check Obelisk.Substrate.form_add_both

/--
info: 'Obelisk.Substrate.form_sub_both' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_sub_both

/--
info: Obelisk.Substrate.form_sub_both.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x y z w : E) :
  Obelisk.Substrate.form J (x - y) (z - w) =
    Obelisk.Substrate.form J x z - Obelisk.Substrate.form J x w - Obelisk.Substrate.form J y z +
      Obelisk.Substrate.form J y w
-/
#guard_msgs in
#check Obelisk.Substrate.form_sub_both

/--
info: 'Obelisk.Substrate.form_neg_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_neg_left

/--
info: Obelisk.Substrate.form_neg_left.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x y : E) : Obelisk.Substrate.form J (-x) y = -Obelisk.Substrate.form J x y
-/
#guard_msgs in
#check Obelisk.Substrate.form_neg_left

/--
info: 'Obelisk.Substrate.form_neg_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_neg_right

/--
info: Obelisk.Substrate.form_neg_right.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x y : E) : Obelisk.Substrate.form J x (-y) = -Obelisk.Substrate.form J x y
-/
#guard_msgs in
#check Obelisk.Substrate.form_neg_right

/--
info: 'Obelisk.Substrate.metric_cauchy_schwarz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.metric_cauchy_schwarz

/--
info: Obelisk.Substrate.metric_cauchy_schwarz.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (h : Obelisk.Substrate.FormallyReal J) (x y : E) :
  Obelisk.Substrate.metric J x y * Obelisk.Substrate.metric J x y ≤
    Obelisk.Substrate.metric J x x * Obelisk.Substrate.metric J y y
-/
#guard_msgs in
#check Obelisk.Substrate.metric_cauchy_schwarz

/--
info: 'Obelisk.Substrate.form_mul_le_mul_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_mul_le_mul_sqrt

/--
info: Obelisk.Substrate.form_mul_le_mul_sqrt.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (h : Obelisk.Substrate.FormallyReal J) {u v : E} (hu : (J.trace : E → ℝ) u = 0)
  (hv : (J.trace : E → ℝ) v = 0) :
  Obelisk.Substrate.form J u v * Obelisk.Substrate.form J u v ≤
    Obelisk.Substrate.form J u u * Obelisk.Substrate.form J v v
-/
#guard_msgs in
#check Obelisk.Substrate.form_mul_le_mul_sqrt

/--
info: 'Obelisk.Substrate.form_le_radius_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_le_radius_mul

/--
info: Obelisk.Substrate.form_le_radius_mul.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (h : Obelisk.Substrate.FormallyReal J) (x y : E) :
  Obelisk.Substrate.form J (Obelisk.Substrate.horizontal J x) (Obelisk.Substrate.horizontal J y) ≤
    Obelisk.Substrate.radius J x * Obelisk.Substrate.radius J y
-/
#guard_msgs in
#check Obelisk.Substrate.form_le_radius_mul

/--
info: 'Obelisk.Substrate.metric_le_of_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.metric_le_of_cone

/--
info: Obelisk.Substrate.metric_le_of_cone.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (h : Obelisk.Substrate.FormallyReal J) {x y : E}
  (hx : |(J.trace : E → ℝ) x| + Obelisk.Substrate.radius J x ≤ 1) (hy : y ∈ Obelisk.Substrate.CylinderBall J) :
  Obelisk.Substrate.metric J x y ≤ 1
-/
#guard_msgs in
#check Obelisk.Substrate.metric_le_of_cone

/--
info: 'Obelisk.Substrate.cylinder_iff_polar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cylinder_iff_polar

/--
info: Obelisk.Substrate.cylinder_iff_polar.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (h : Obelisk.Substrate.FormallyReal J) (y : E) :
  y ∈ Obelisk.Substrate.CylinderBall J ↔ ∀ x ∈ Obelisk.Substrate.ConeBall J, Obelisk.Substrate.metric J x y ≤ 1
-/
#guard_msgs in
#check Obelisk.Substrate.cylinder_iff_polar
