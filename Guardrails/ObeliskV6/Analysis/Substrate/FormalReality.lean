import ObeliskV6.Analysis.Substrate.FormalReality

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.FormalReality`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.FormalReality — `ObeliskV6/Analysis/Substrate/FormalReality.lean` -/

/--
info: def Obelisk.Substrate.FormallyReal.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → Prop :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) =>
  ∀ {ι : Type} (s : Finset ι) (a : ι → E), ∑ i ∈ s, J.mul (a i) (a i) = 0 → ∀ i ∈ s, a i = 0
-/
#guard_msgs in
#print Obelisk.Substrate.FormallyReal

/--
info: 'Obelisk.Substrate.FormallyReal.eq_zero_of_two_squares' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.FormallyReal.eq_zero_of_two_squares

/--
info: Obelisk.Substrate.FormallyReal.eq_zero_of_two_squares.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (h : Obelisk.Substrate.FormallyReal J) (x y : E)
  (hxy : J.mul x x + J.mul y y = 0) : x = 0 ∧ y = 0
-/
#guard_msgs in
#check Obelisk.Substrate.FormallyReal.eq_zero_of_two_squares

/--
info: 'Obelisk.Substrate.unit_square_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.unit_square_smul

/--
info: Obelisk.Substrate.unit_square_smul.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (c : ℝ) : J.mul (c • J.e) (c • J.e) = c ^ 2 • J.e
-/
#guard_msgs in
#check Obelisk.Substrate.unit_square_smul

/--
info: 'Obelisk.Substrate.form_eq_zero_iff_of_trace_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_eq_zero_iff_of_trace_zero

/--
info: Obelisk.Substrate.form_eq_zero_iff_of_trace_zero.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (h : Obelisk.Substrate.FormallyReal J) {u : E} (hu : (J.trace : E → ℝ) u = 0) :
  Obelisk.Substrate.form J u u = 0 ↔ u = 0
-/
#guard_msgs in
#check Obelisk.Substrate.form_eq_zero_iff_of_trace_zero

/--
info: 'Obelisk.Substrate.form_nonneg_of_trace_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_nonneg_of_trace_zero

/--
info: Obelisk.Substrate.form_nonneg_of_trace_zero.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (h : Obelisk.Substrate.FormallyReal J) {u : E} (hu : (J.trace : E → ℝ) u = 0) :
  0 ≤ Obelisk.Substrate.form J u u
-/
#guard_msgs in
#check Obelisk.Substrate.form_nonneg_of_trace_zero

/--
info: 'Obelisk.Substrate.form_pos_of_trace_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_pos_of_trace_zero

/--
info: Obelisk.Substrate.form_pos_of_trace_zero.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (h : Obelisk.Substrate.FormallyReal J) {u : E} (hu : (J.trace : E → ℝ) u = 0)
  (hu0 : u ≠ 0) : 0 < Obelisk.Substrate.form J u u
-/
#guard_msgs in
#check Obelisk.Substrate.form_pos_of_trace_zero
