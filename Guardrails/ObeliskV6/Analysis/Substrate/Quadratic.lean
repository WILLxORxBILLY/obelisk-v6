import ObeliskV6.Analysis.Substrate.Quadratic

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.Quadratic`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.Quadratic — `ObeliskV6/Analysis/Substrate/Quadratic.lean` -/

/--
info: 'Obelisk.Substrate.mul_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mul_add_right

/--
info: Obelisk.Substrate.mul_add_right.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x y z : E) : J.mul x (y + z) = J.mul x y + J.mul x z
-/
#guard_msgs in
#check Obelisk.Substrate.mul_add_right

/--
info: 'Obelisk.Substrate.mul_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mul_smul_right

/--
info: Obelisk.Substrate.mul_smul_right.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (c : ℝ) (x y : E) : J.mul x (c • y) = c • J.mul x y
-/
#guard_msgs in
#check Obelisk.Substrate.mul_smul_right

/--
info: 'Obelisk.Substrate.mul_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mul_zero_left

/--
info: Obelisk.Substrate.mul_zero_left.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x : E) : J.mul 0 x = 0
-/
#guard_msgs in
#check Obelisk.Substrate.mul_zero_left

/--
info: 'Obelisk.Substrate.mul_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mul_zero_right

/--
info: Obelisk.Substrate.mul_zero_right.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x : E) : J.mul x 0 = 0
-/
#guard_msgs in
#check Obelisk.Substrate.mul_zero_right

/--
info: 'Obelisk.Substrate.mul_neg_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mul_neg_right

/--
info: Obelisk.Substrate.mul_neg_right.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x y : E) : J.mul x (-y) = -J.mul x y
-/
#guard_msgs in
#check Obelisk.Substrate.mul_neg_right

/--
info: 'Obelisk.Substrate.mul_neg_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mul_neg_left

/--
info: Obelisk.Substrate.mul_neg_left.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  (x y : E) : J.mul (-x) y = -J.mul x y
-/
#guard_msgs in
#check Obelisk.Substrate.mul_neg_left

/--
info: 'Obelisk.Substrate.mul_sub_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mul_sub_right

/--
info: Obelisk.Substrate.mul_sub_right.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x y z : E) : J.mul x (y - z) = J.mul x y - J.mul x z
-/
#guard_msgs in
#check Obelisk.Substrate.mul_sub_right

/--
info: 'Obelisk.Substrate.mul_sub_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mul_sub_left

/--
info: Obelisk.Substrate.mul_sub_left.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  (x y z : E) : J.mul (x - y) z = J.mul x z - J.mul y z
-/
#guard_msgs in
#check Obelisk.Substrate.mul_sub_left

/--
info: 'Obelisk.Substrate.unit_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.unit_ne_zero

/--
info: Obelisk.Substrate.unit_ne_zero.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) : J.e ≠ 0
-/
#guard_msgs in
#check Obelisk.Substrate.unit_ne_zero

/--
info: 'Obelisk.Substrate.norm_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.norm_smul

/--
info: Obelisk.Substrate.norm_smul.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  (c : ℝ) (x : E) : J.norm (c • x) = c ^ 2 * J.norm x
-/
#guard_msgs in
#check Obelisk.Substrate.norm_smul

/--
info: 'Obelisk.Substrate.norm_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.norm_unit

/--
info: Obelisk.Substrate.norm_unit.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) :
  J.norm J.e = 1
-/
#guard_msgs in
#check Obelisk.Substrate.norm_unit

/--
info: 'Obelisk.Substrate.square_of_trace_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.square_of_trace_zero

/--
info: Obelisk.Substrate.square_of_trace_zero.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (hu : (J.trace : E → ℝ) u = 0) : J.mul u u = -J.norm u • J.e
-/
#guard_msgs in
#check Obelisk.Substrate.square_of_trace_zero

/--
info: 'Obelisk.Substrate.mul_of_trace_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mul_of_trace_zero

/--
info: Obelisk.Substrate.mul_of_trace_zero.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u v : E) (hu : (J.trace : E → ℝ) u = 0) (hv : (J.trace : E → ℝ) v = 0) :
  J.mul u v = ((J.norm u + J.norm v - J.norm (u + v)) / 2) • J.e
-/
#guard_msgs in
#check Obelisk.Substrate.mul_of_trace_zero

/--
info: def Obelisk.Substrate.beta.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → E → E → ℝ :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) (u v : E) =>
  (J.norm u + J.norm v - J.norm (u + v)) / 2
-/
#guard_msgs in
#print Obelisk.Substrate.beta

/--
info: 'Obelisk.Substrate.beta_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.beta_self

/--
info: Obelisk.Substrate.beta_self.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  (u : E) : Obelisk.Substrate.beta J u u = -J.norm u
-/
#guard_msgs in
#check Obelisk.Substrate.beta_self

/--
info: 'Obelisk.Substrate.mul_eq_beta_of_trace_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mul_eq_beta_of_trace_zero

/--
info: Obelisk.Substrate.mul_eq_beta_of_trace_zero.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u v : E) (hu : (J.trace : E → ℝ) u = 0) (hv : (J.trace : E → ℝ) v = 0) :
  J.mul u v = Obelisk.Substrate.beta J u v • J.e
-/
#guard_msgs in
#check Obelisk.Substrate.mul_eq_beta_of_trace_zero

/-! ## ObeliskV6.Analysis.Substrate.Quadratic — `ObeliskV6/Analysis/Substrate/Quadratic.lean` -/

/--
info: structure Obelisk.Substrate.QuadraticLaw.{u_1} (E : Type u_1) [AddCommGroup E] [Module ℝ E] : Type u_1
number of parameters: 3
fields:
  Obelisk.Substrate.QuadraticLaw.mul : E → E → E
  Obelisk.Substrate.QuadraticLaw.e : E
  Obelisk.Substrate.QuadraticLaw.mul_e : ∀ (x : E), self.mul self.e x = x
  Obelisk.Substrate.QuadraticLaw.mul_comm : ∀ (x y : E), self.mul x y = self.mul y x
  Obelisk.Substrate.QuadraticLaw.mul_add : ∀ (x y z : E), self.mul (x + y) z = self.mul x z + self.mul y z
  Obelisk.Substrate.QuadraticLaw.mul_smul : ∀ (c : ℝ) (x y : E), self.mul (c • x) y = c • self.mul x y
  Obelisk.Substrate.QuadraticLaw.trace : E →ₗ[ℝ] ℝ
  Obelisk.Substrate.QuadraticLaw.trace_e : (self.trace : E → ℝ) self.e = 1
  Obelisk.Substrate.QuadraticLaw.norm : E → ℝ
  Obelisk.Substrate.QuadraticLaw.square : ∀ (x : E),
      self.mul x x = 2 • (self.trace : E → ℝ) x • x - self.norm x • self.e
constructor:
  Obelisk.Substrate.QuadraticLaw.mk.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (mul : E → E → E) (e : E)
    (mul_e : ∀ (x : E), mul e x = x) (mul_comm : ∀ (x y : E), mul x y = mul y x)
    (mul_add : ∀ (x y z : E), mul (x + y) z = mul x z + mul y z)
    (mul_smul : ∀ (c : ℝ) (x y : E), mul (c • x) y = c • mul x y) (trace : E →ₗ[ℝ] ℝ) (trace_e : (trace : E → ℝ) e = 1)
    (norm : E → ℝ) (square : ∀ (x : E), mul x x = 2 • (trace : E → ℝ) x • x - norm x • e) :
    Obelisk.Substrate.QuadraticLaw E
-/
#guard_msgs in
#print Obelisk.Substrate.QuadraticLaw
