import ObeliskV6.Analysis.Substrate.Form

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.Form`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.Form — `ObeliskV6/Analysis/Substrate/Form.lean` -/

/--
info: def Obelisk.Substrate.companion.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) =>
  LinearMap.mk₂ ℝ (fun (x y : E) => 4 * (J.trace : E → ℝ) x * (J.trace : E → ℝ) y - 2 * (J.trace : E → ℝ) (J.mul x y)) ⋯
    ⋯ ⋯ ⋯
-/
#guard_msgs in
#print Obelisk.Substrate.companion

/--
info: def Obelisk.Substrate.normMap.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → QuadraticForm ℝ E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) =>
  { toFun := J.norm, toFun_smul := ⋯, exists_companion' := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.normMap

/--
info: 'Obelisk.Substrate.normMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.normMap_apply

/--
info: Obelisk.Substrate.normMap_apply.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x : E) : (Obelisk.Substrate.normMap J : E → ℝ) x = J.norm x
-/
#guard_msgs in
#check Obelisk.Substrate.normMap_apply

/--
info: 'Obelisk.Substrate.normMap_polar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.normMap_polar

/--
info: Obelisk.Substrate.normMap_polar.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x y : E) :
  QuadraticMap.polar (⇑(Obelisk.Substrate.normMap J) : E → ℝ) x y = J.norm (x + y) - J.norm x - J.norm y
-/
#guard_msgs in
#check Obelisk.Substrate.normMap_polar

/--
info: def Obelisk.Substrate.form.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → E → E → ℝ :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) (x y : E) =>
  -QuadraticMap.polar (⇑(Obelisk.Substrate.normMap J) : E → ℝ) x y / 2
-/
#guard_msgs in
#print Obelisk.Substrate.form

/--
info: 'Obelisk.Substrate.form_eq_beta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_eq_beta

/--
info: Obelisk.Substrate.form_eq_beta.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  (x y : E) : Obelisk.Substrate.form J x y = Obelisk.Substrate.beta J x y
-/
#guard_msgs in
#check Obelisk.Substrate.form_eq_beta

/--
info: 'Obelisk.Substrate.form_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_self

/--
info: Obelisk.Substrate.form_self.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  (x : E) : Obelisk.Substrate.form J x x = -J.norm x
-/
#guard_msgs in
#check Obelisk.Substrate.form_self

/--
info: 'Obelisk.Substrate.form_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_comm

/--
info: Obelisk.Substrate.form_comm.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  (x y : E) : Obelisk.Substrate.form J x y = Obelisk.Substrate.form J y x
-/
#guard_msgs in
#check Obelisk.Substrate.form_comm

/--
info: 'Obelisk.Substrate.form_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_add_left

/--
info: Obelisk.Substrate.form_add_left.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x y z : E) :
  Obelisk.Substrate.form J (x + y) z = Obelisk.Substrate.form J x z + Obelisk.Substrate.form J y z
-/
#guard_msgs in
#check Obelisk.Substrate.form_add_left

/--
info: 'Obelisk.Substrate.form_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_add_right

/--
info: Obelisk.Substrate.form_add_right.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x y z : E) :
  Obelisk.Substrate.form J x (y + z) = Obelisk.Substrate.form J x y + Obelisk.Substrate.form J x z
-/
#guard_msgs in
#check Obelisk.Substrate.form_add_right

/--
info: 'Obelisk.Substrate.form_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_smul_left

/--
info: Obelisk.Substrate.form_smul_left.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (c : ℝ) (x y : E) :
  Obelisk.Substrate.form J (c • x) y = c * Obelisk.Substrate.form J x y
-/
#guard_msgs in
#check Obelisk.Substrate.form_smul_left

/--
info: 'Obelisk.Substrate.form_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_smul_right

/--
info: Obelisk.Substrate.form_smul_right.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (c : ℝ) (x y : E) :
  Obelisk.Substrate.form J x (c • y) = c * Obelisk.Substrate.form J x y
-/
#guard_msgs in
#check Obelisk.Substrate.form_smul_right

/--
info: 'Obelisk.Substrate.form_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_zero_left

/--
info: Obelisk.Substrate.form_zero_left.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x : E) : Obelisk.Substrate.form J 0 x = 0
-/
#guard_msgs in
#check Obelisk.Substrate.form_zero_left

/--
info: 'Obelisk.Substrate.form_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.form_zero_right

/--
info: Obelisk.Substrate.form_zero_right.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x : E) : Obelisk.Substrate.form J x 0 = 0
-/
#guard_msgs in
#check Obelisk.Substrate.form_zero_right
