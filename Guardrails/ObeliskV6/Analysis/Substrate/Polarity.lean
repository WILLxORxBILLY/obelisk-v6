import ObeliskV6.Analysis.Substrate.Polarity

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.Polarity`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.Polarity — `ObeliskV6/Analysis/Substrate/Polarity.lean` -/

/--
info: def Obelisk.Substrate.radius.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → E → ℝ :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) (x : E) =>
  √(Obelisk.Substrate.form J (Obelisk.Substrate.horizontal J x) (Obelisk.Substrate.horizontal J x))
-/
#guard_msgs in
#print Obelisk.Substrate.radius

/--
info: 'Obelisk.Substrate.radius_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.radius_nonneg

/--
info: Obelisk.Substrate.radius_nonneg.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x : E) : 0 ≤ Obelisk.Substrate.radius J x
-/
#guard_msgs in
#check Obelisk.Substrate.radius_nonneg

/--
info: 'Obelisk.Substrate.radius_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.radius_sq

/--
info: Obelisk.Substrate.radius_sq.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  (h : Obelisk.Substrate.FormallyReal J) (x : E) :
  Obelisk.Substrate.radius J x ^ 2 =
    Obelisk.Substrate.form J (Obelisk.Substrate.horizontal J x) (Obelisk.Substrate.horizontal J x)
-/
#guard_msgs in
#check Obelisk.Substrate.radius_sq

/--
info: def Obelisk.Substrate.ConeBall.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → Set E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) =>
  {x : E | |(J.trace : E → ℝ) x| + Obelisk.Substrate.radius J x ≤ 1}
-/
#guard_msgs in
#print Obelisk.Substrate.ConeBall

/--
info: def Obelisk.Substrate.CylinderBall.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → Set E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) =>
  {x : E | max |(J.trace : E → ℝ) x| (Obelisk.Substrate.radius J x) ≤ 1}
-/
#guard_msgs in
#print Obelisk.Substrate.CylinderBall

/--
info: def Obelisk.Substrate.Rim.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → Set E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) =>
  {x : E | (J.trace : E → ℝ) x = 0 ∧ Obelisk.Substrate.radius J x = 1}
-/
#guard_msgs in
#print Obelisk.Substrate.Rim

/--
info: 'Obelisk.Substrate.mem_cone_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mem_cone_iff

/--
info: Obelisk.Substrate.mem_cone_iff.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  (x : E) : x ∈ Obelisk.Substrate.ConeBall J ↔ |(J.trace : E → ℝ) x| + Obelisk.Substrate.radius J x ≤ 1
-/
#guard_msgs in
#check Obelisk.Substrate.mem_cone_iff

/--
info: 'Obelisk.Substrate.mem_cylinder_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mem_cylinder_iff

/--
info: Obelisk.Substrate.mem_cylinder_iff.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x : E) :
  x ∈ Obelisk.Substrate.CylinderBall J ↔ max |(J.trace : E → ℝ) x| (Obelisk.Substrate.radius J x) ≤ 1
-/
#guard_msgs in
#check Obelisk.Substrate.mem_cylinder_iff

/--
info: 'Obelisk.Substrate.mem_rim_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mem_rim_iff

/--
info: Obelisk.Substrate.mem_rim_iff.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  (x : E) : x ∈ Obelisk.Substrate.Rim J ↔ (J.trace : E → ℝ) x = 0 ∧ Obelisk.Substrate.radius J x = 1
-/
#guard_msgs in
#check Obelisk.Substrate.mem_rim_iff

/--
info: 'Obelisk.Substrate.cone_subset_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cone_subset_cylinder

/--
info: Obelisk.Substrate.cone_subset_cylinder.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x : E) :
  x ∈ Obelisk.Substrate.ConeBall J → x ∈ Obelisk.Substrate.CylinderBall J
-/
#guard_msgs in
#check Obelisk.Substrate.cone_subset_cylinder

/--
info: 'Obelisk.Substrate.rim_subset_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.rim_subset_cone

/--
info: Obelisk.Substrate.rim_subset_cone.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x : E) : x ∈ Obelisk.Substrate.Rim J → x ∈ Obelisk.Substrate.ConeBall J
-/
#guard_msgs in
#check Obelisk.Substrate.rim_subset_cone

/--
info: 'Obelisk.Substrate.rim_subset_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.rim_subset_cylinder

/--
info: Obelisk.Substrate.rim_subset_cylinder.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x : E) : x ∈ Obelisk.Substrate.Rim J → x ∈ Obelisk.Substrate.CylinderBall J
-/
#guard_msgs in
#check Obelisk.Substrate.rim_subset_cylinder

/--
info: 'Obelisk.Substrate.cone_boundary_subset_cylinder_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cone_boundary_subset_cylinder_boundary

/--
info: Obelisk.Substrate.cone_boundary_subset_cylinder_boundary.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x : E) (hx : |(J.trace : E → ℝ) x| + Obelisk.Substrate.radius J x = 1) :
  max |(J.trace : E → ℝ) x| (Obelisk.Substrate.radius J x) ≤ 1
-/
#guard_msgs in
#check Obelisk.Substrate.cone_boundary_subset_cylinder_boundary

/--
info: 'Obelisk.Substrate.cylinder_boundary_subset_cone_boundary_of_rim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cylinder_boundary_subset_cone_boundary_of_rim

/--
info: Obelisk.Substrate.cylinder_boundary_subset_cone_boundary_of_rim.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x : E) (hx : x ∈ Obelisk.Substrate.Rim J) :
  |(J.trace : E → ℝ) x| + Obelisk.Substrate.radius J x = 1
-/
#guard_msgs in
#check Obelisk.Substrate.cylinder_boundary_subset_cone_boundary_of_rim

/--
info: 'Obelisk.Substrate.common_rim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.common_rim

/--
info: Obelisk.Substrate.common_rim.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  (x : E) (hr : Obelisk.Substrate.radius J x ≠ 0) (hcone : |(J.trace : E → ℝ) x| + Obelisk.Substrate.radius J x = 1)
  (hcyl : max |(J.trace : E → ℝ) x| (Obelisk.Substrate.radius J x) = 1) : x ∈ Obelisk.Substrate.Rim J
-/
#guard_msgs in
#check Obelisk.Substrate.common_rim

/--
info: 'Obelisk.Substrate.cone_radius_eq_one_of_rim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.cone_radius_eq_one_of_rim

/--
info: Obelisk.Substrate.cone_radius_eq_one_of_rim.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (h : Obelisk.Substrate.FormallyReal J) (x : E)
  (hx : x ∈ Obelisk.Substrate.Rim J) :
  Obelisk.Substrate.form J (Obelisk.Substrate.horizontal J x) (Obelisk.Substrate.horizontal J x) = 1
-/
#guard_msgs in
#check Obelisk.Substrate.cone_radius_eq_one_of_rim

/--
info: def Obelisk.Substrate.lateralRadialSetpoint.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → ℝ → E → E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) (α : ℝ) (u : E) =>
  α • J.e + (1 - α) • u
-/
#guard_msgs in
#print Obelisk.Substrate.lateralRadialSetpoint

/--
info: def Obelisk.Substrate.lateralAxialSetpoint.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → ℝ → E → E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) (ρ : ℝ) (u : E) =>
  (1 - ρ) • J.e + ρ • u
-/
#guard_msgs in
#print Obelisk.Substrate.lateralAxialSetpoint

/--
info: 'Obelisk.Substrate.lateralRadialSetpoint_on_cone_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.lateralRadialSetpoint_on_cone_boundary

/--
info: Obelisk.Substrate.lateralRadialSetpoint_on_cone_boundary.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {α : ℝ} {u : E} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hu : (J.trace : E → ℝ) u = 0)
  (hn : Obelisk.Substrate.form J u u = 1) :
  |(J.trace : E → ℝ) (Obelisk.Substrate.lateralRadialSetpoint J α u)| +
      Obelisk.Substrate.radius J (Obelisk.Substrate.lateralRadialSetpoint J α u) =
    1
-/
#guard_msgs in
#check Obelisk.Substrate.lateralRadialSetpoint_on_cone_boundary

/--
info: 'Obelisk.Substrate.lateralAxialSetpoint_on_cone_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.lateralAxialSetpoint_on_cone_boundary

/--
info: Obelisk.Substrate.lateralAxialSetpoint_on_cone_boundary.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {ρ : ℝ} {u : E} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hu : (J.trace : E → ℝ) u = 0)
  (hn : Obelisk.Substrate.form J u u = 1) :
  |(J.trace : E → ℝ) (Obelisk.Substrate.lateralAxialSetpoint J ρ u)| +
      Obelisk.Substrate.radius J (Obelisk.Substrate.lateralAxialSetpoint J ρ u) =
    1
-/
#guard_msgs in
#check Obelisk.Substrate.lateralAxialSetpoint_on_cone_boundary

/--
info: 'Obelisk.Substrate.lateral_setpoint_arms_equal_and_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.lateral_setpoint_arms_equal_and_orthogonal

/--
info: Obelisk.Substrate.lateral_setpoint_arms_equal_and_orthogonal.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (α ρ : ℝ) {u : E} (hu : (J.trace : E → ℝ) u = 0)
  (hn : Obelisk.Substrate.form J u u = 1) :
  have x := α • J.e + ρ • u;
  have armR := x - Obelisk.Substrate.lateralRadialSetpoint J α u;
  have armV := x - Obelisk.Substrate.lateralAxialSetpoint J ρ u;
  Obelisk.Substrate.leftTraceForm J armR armR = 3 * (α + ρ - 1) ^ 2 ∧
    Obelisk.Substrate.leftTraceForm J armV armV = 3 * (α + ρ - 1) ^ 2 ∧ Obelisk.Substrate.leftTraceForm J armR armV = 0
-/
#guard_msgs in
#check Obelisk.Substrate.lateral_setpoint_arms_equal_and_orthogonal
