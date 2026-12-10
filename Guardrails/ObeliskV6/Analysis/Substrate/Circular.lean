import ObeliskV6.Analysis.Substrate.Circular

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.Circular`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.Circular — `ObeliskV6/Analysis/Substrate/Circular.lean` -/

/--
info: 'Obelisk.Substrate.spin3_horizontal_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spin3_horizontal_form

/--
info: Obelisk.Substrate.spin3_horizontal_form (x y : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.form Obelisk.Substrate.spin3Law (Obelisk.Substrate.horizontal Obelisk.Substrate.spin3Law x)
      (Obelisk.Substrate.horizontal Obelisk.Substrate.spin3Law y) =
    x.2.1 * y.2.1 + x.2.2 * y.2.2
-/
#guard_msgs in
#check Obelisk.Substrate.spin3_horizontal_form

/--
info: 'Obelisk.Substrate.spin3_leftTraceForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spin3_leftTraceForm

/--
info: Obelisk.Substrate.spin3_leftTraceForm (x y : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.leftTraceForm Obelisk.Substrate.spin3Law x y = 3 * (x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2)
-/
#guard_msgs in
#check Obelisk.Substrate.spin3_leftTraceForm

/--
info: def Obelisk.Substrate.tangent : ℝ → ℝ → ℝ → Obelisk.Substrate.Spin3 :=
fun (a b c : ℝ) => (a, b, c)
-/
#guard_msgs in
#print Obelisk.Substrate.tangent

/--
info: 'Obelisk.Substrate.tangent_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.tangent_inner

/--
info: Obelisk.Substrate.tangent_inner (a b c a' b' c' : ℝ) :
  Obelisk.Substrate.leftTraceForm Obelisk.Substrate.spin3Law (Obelisk.Substrate.tangent a b c)
      (Obelisk.Substrate.tangent a' b' c') =
    3 * (a * a' + b * b' + c * c')
-/
#guard_msgs in
#check Obelisk.Substrate.tangent_inner

/--
info: 'Obelisk.Substrate.cone_s_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cone_s_form

/--
info: Obelisk.Substrate.cone_s_form (s θ : ℝ) :
  Obelisk.Substrate.leftTraceForm Obelisk.Substrate.spin3Law (Obelisk.Substrate.tangent 1 (Real.cos θ) (Real.sin θ))
      (Obelisk.Substrate.tangent 1 (Real.cos θ) (Real.sin θ)) =
    6
-/
#guard_msgs in
#check Obelisk.Substrate.cone_s_form

/--
info: 'Obelisk.Substrate.cone_s_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cone_s_cross

/--
info: Obelisk.Substrate.cone_s_cross (s θ : ℝ) :
  Obelisk.Substrate.leftTraceForm Obelisk.Substrate.spin3Law (Obelisk.Substrate.tangent 1 (Real.cos θ) (Real.sin θ))
      (Obelisk.Substrate.tangent 0 (-s * Real.sin θ) (s * Real.cos θ)) =
    0
-/
#guard_msgs in
#check Obelisk.Substrate.cone_s_cross

/--
info: 'Obelisk.Substrate.cone_theta_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cone_theta_form

/--
info: Obelisk.Substrate.cone_theta_form (s θ : ℝ) :
  Obelisk.Substrate.leftTraceForm Obelisk.Substrate.spin3Law
      (Obelisk.Substrate.tangent 0 (-s * Real.sin θ) (s * Real.cos θ))
      (Obelisk.Substrate.tangent 0 (-s * Real.sin θ) (s * Real.cos θ)) =
    3 * s ^ 2
-/
#guard_msgs in
#check Obelisk.Substrate.cone_theta_form

/--
info: 'Obelisk.Substrate.cylinder_t_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cylinder_t_form

/--
info: Obelisk.Substrate.cylinder_t_form (t θ : ℝ) :
  Obelisk.Substrate.leftTraceForm Obelisk.Substrate.spin3Law (Obelisk.Substrate.tangent 1 0 0)
      (Obelisk.Substrate.tangent 1 0 0) =
    3
-/
#guard_msgs in
#check Obelisk.Substrate.cylinder_t_form

/--
info: 'Obelisk.Substrate.cylinder_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cylinder_cross

/--
info: Obelisk.Substrate.cylinder_cross (t θ : ℝ) :
  Obelisk.Substrate.leftTraceForm Obelisk.Substrate.spin3Law (Obelisk.Substrate.tangent 1 0 0)
      (Obelisk.Substrate.tangent 0 (-Real.sin θ) (Real.cos θ)) =
    0
-/
#guard_msgs in
#check Obelisk.Substrate.cylinder_cross

/--
info: 'Obelisk.Substrate.cylinder_theta_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cylinder_theta_form

/--
info: Obelisk.Substrate.cylinder_theta_form (t θ : ℝ) :
  Obelisk.Substrate.leftTraceForm Obelisk.Substrate.spin3Law (Obelisk.Substrate.tangent 0 (-Real.sin θ) (Real.cos θ))
      (Obelisk.Substrate.tangent 0 (-Real.sin θ) (Real.cos θ)) =
    3
-/
#guard_msgs in
#check Obelisk.Substrate.cylinder_theta_form

/--
info: def Obelisk.Substrate.coneForm : ℝ → ℝ × ℝ × ℝ :=
fun (s : ℝ) => (6, 0, 3 * s ^ 2)
-/
#guard_msgs in
#print Obelisk.Substrate.coneForm

/--
info: def Obelisk.Substrate.cylinderForm : ℝ × ℝ × ℝ :=
(3, 0, 3)
-/
#guard_msgs in
#print Obelisk.Substrate.cylinderForm

/--
info: 'Obelisk.Substrate.coneForm_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.coneForm_det

/--
info: Obelisk.Substrate.coneForm_det (s : ℝ) (hs : s ≠ 0) :
  (Obelisk.Substrate.coneForm s).1 * (Obelisk.Substrate.coneForm s).2.2 - (Obelisk.Substrate.coneForm s).2.1 ^ 2 ≠ 0
-/
#guard_msgs in
#check Obelisk.Substrate.coneForm_det

/--
info: 'Obelisk.Substrate.cylinderForm_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cylinderForm_det

/--
info: Obelisk.Substrate.cylinderForm_det :
  Obelisk.Substrate.cylinderForm.1 * Obelisk.Substrate.cylinderForm.2.2 - Obelisk.Substrate.cylinderForm.2.1 ^ 2 ≠ 0
-/
#guard_msgs in
#check Obelisk.Substrate.cylinderForm_det

/--
info: def Obelisk.Substrate.coneChart : ℝ → ℝ → ℝ × ℝ :=
fun (s θ : ℝ) => (√6 * s, θ / √2)
-/
#guard_msgs in
#print Obelisk.Substrate.coneChart

/--
info: 'Obelisk.Substrate.coneChart_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.coneChart_flat

/--
info: Obelisk.Substrate.coneChart_flat (s θ : ℝ) (hs : 0 < s) :
  (Obelisk.Substrate.coneForm s).1 / √6 ^ 2 = 1 ∧ (Obelisk.Substrate.coneForm s).2.2 * √2 ^ 2 / s ^ 2 = 6
-/
#guard_msgs in
#check Obelisk.Substrate.coneChart_flat

/--
info: 'Obelisk.Substrate.cylinderChart_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cylinderChart_flat

/--
info: Obelisk.Substrate.cylinderChart_flat : Obelisk.Substrate.cylinderForm = (3, 0, 3)
-/
#guard_msgs in
#check Obelisk.Substrate.cylinderChart_flat
