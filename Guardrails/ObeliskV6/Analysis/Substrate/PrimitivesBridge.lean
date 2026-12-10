import ObeliskV6.Analysis.Substrate.PrimitivesBridge

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.PrimitivesBridge`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.PrimitivesBridge — `ObeliskV6/Analysis/Substrate/PrimitivesBridge.lean` -/

/--
info: 'Obelisk.Substrate.eq_trace_smul_add_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.eq_trace_smul_add_horizontal

/--
info: Obelisk.Substrate.eq_trace_smul_add_horizontal.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x : E) : (J.trace : E → ℝ) x • J.e + Obelisk.Substrate.horizontal J x = x
-/
#guard_msgs in
#check Obelisk.Substrate.eq_trace_smul_add_horizontal

/--
info: 'Obelisk.Substrate.mul_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mul_decomp

/--
info: Obelisk.Substrate.mul_decomp.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  (x y : E) :
  J.mul x y =
    ((J.trace : E → ℝ) x * (J.trace : E → ℝ) y +
            Obelisk.Substrate.form J (Obelisk.Substrate.horizontal J x) (Obelisk.Substrate.horizontal J y)) •
          J.e +
        (J.trace : E → ℝ) x • Obelisk.Substrate.horizontal J y +
      (J.trace : E → ℝ) y • Obelisk.Substrate.horizontal J x
-/
#guard_msgs in
#check Obelisk.Substrate.mul_decomp

/--
info: 'Obelisk.Substrate.trace_mul_eq_metric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.trace_mul_eq_metric

/--
info: Obelisk.Substrate.trace_mul_eq_metric.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x y : E) : (J.trace : E → ℝ) (J.mul x y) = Obelisk.Substrate.metric J x y
-/
#guard_msgs in
#check Obelisk.Substrate.trace_mul_eq_metric

/--
info: 'Obelisk.Substrate.trace_leftMul_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.trace_leftMul_mul

/--
info: Obelisk.Substrate.trace_leftMul_mul.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) [FiniteDimensional ℝ E] (x y : E) :
  (LinearMap.trace ℝ E : (E →ₗ[ℝ] E) → ℝ) (Obelisk.Substrate.leftMul J (J.mul x y)) =
    (↑(Module.finrank ℝ E) : ℝ) * Obelisk.Substrate.metric J x y
-/
#guard_msgs in
#check Obelisk.Substrate.trace_leftMul_mul

/--
info: 'Obelisk.Substrate.leftTraceForm_eq_trace_leftMul_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.leftTraceForm_eq_trace_leftMul_mul

/--
info: Obelisk.Substrate.leftTraceForm_eq_trace_leftMul_mul.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 3) (x y : E) :
  Obelisk.Substrate.leftTraceForm J x y =
    (LinearMap.trace ℝ E : (E →ₗ[ℝ] E) → ℝ) (Obelisk.Substrate.leftMul J (J.mul x y))
-/
#guard_msgs in
#check Obelisk.Substrate.leftTraceForm_eq_trace_leftMul_mul

/--
info: 'Obelisk.Substrate.spin3_leftTraceForm_eq_trace_leftMul_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spin3_leftTraceForm_eq_trace_leftMul_mul

/--
info: Obelisk.Substrate.spin3_leftTraceForm_eq_trace_leftMul_mul (x y : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.leftTraceForm Obelisk.Substrate.spin3Law x y =
    (LinearMap.trace ℝ Obelisk.Substrate.Spin3 : (Obelisk.Substrate.Spin3 →ₗ[ℝ] Obelisk.Substrate.Spin3) → ℝ)
      (Obelisk.Substrate.leftMul Obelisk.Substrate.spin3Law (Obelisk.Substrate.spin3Law.mul x y))
-/
#guard_msgs in
#check Obelisk.Substrate.spin3_leftTraceForm_eq_trace_leftMul_mul

/--
info: def Obelisk.Substrate.meridianField.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      (J : Obelisk.Substrate.QuadraticLaw E) →
        {Θ : Type} → Obelisk.Substrate.MeridianDirections J Θ → Obelisk.Pt ℝ Θ → E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) {Θ : Type}
    (μ : Obelisk.Substrate.MeridianDirections J Θ) (p : Obelisk.Pt ℝ Θ) =>
  (1 - p.h) • J.e + p.r • μ.dir p.θ
-/
#guard_msgs in
#print Obelisk.Substrate.meridianField

/--
info: 'Obelisk.Substrate.meridianField_apex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.meridianField_apex

/--
info: Obelisk.Substrate.meridianField_apex.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections J Θ) (θ : Θ) :
  Obelisk.Substrate.meridianField J μ (Obelisk.apex θ) = 0
-/
#guard_msgs in
#check Obelisk.Substrate.meridianField_apex

/--
info: 'Obelisk.Substrate.trace_meridianField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.trace_meridianField

/--
info: Obelisk.Substrate.trace_meridianField.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections J Θ)
  (p : Obelisk.Pt ℝ Θ) : (J.trace : E → ℝ) (Obelisk.Substrate.meridianField J μ p) = Obelisk.ThreeOrders.x p
-/
#guard_msgs in
#check Obelisk.Substrate.trace_meridianField

/--
info: 'Obelisk.Substrate.horizontal_meridianField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.horizontal_meridianField

/--
info: Obelisk.Substrate.horizontal_meridianField.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections J Θ)
  (p : Obelisk.Pt ℝ Θ) :
  Obelisk.Substrate.horizontal J (Obelisk.Substrate.meridianField J μ p) = Obelisk.ThreeOrders.y p • μ.dir p.θ
-/
#guard_msgs in
#check Obelisk.Substrate.horizontal_meridianField

/--
info: 'Obelisk.Substrate.meridianField_eq_spectral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.meridianField_eq_spectral

/--
info: Obelisk.Substrate.meridianField_eq_spectral.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections J Θ)
  (p : Obelisk.Pt ℝ Θ) :
  Obelisk.Substrate.meridianField J μ p =
    (1 - p.h + p.r) • Obelisk.Substrate.spectralIdempotent J (μ.dir p.θ) 1 +
      (1 - p.h - p.r) • Obelisk.Substrate.spectralIdempotent J (μ.dir p.θ) (-1)
-/
#guard_msgs in
#check Obelisk.Substrate.meridianField_eq_spectral

/--
info: 'Obelisk.Substrate.norm_meridianField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.norm_meridianField

/--
info: Obelisk.Substrate.norm_meridianField.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections J Θ)
  (p : Obelisk.Pt ℝ Θ) : J.norm (Obelisk.Substrate.meridianField J μ p) = (1 - p.h) ^ 2 - p.r ^ 2
-/
#guard_msgs in
#check Obelisk.Substrate.norm_meridianField

/--
info: 'Obelisk.Substrate.meridianField_swap_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.meridianField_swap_eq_mul

/--
info: Obelisk.Substrate.meridianField_swap_eq_mul.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections J Θ)
  (p : Obelisk.Pt ℝ Θ) :
  Obelisk.Substrate.meridianField J μ (Obelisk.swap p) = J.mul (μ.dir p.θ) (Obelisk.Substrate.meridianField J μ p)
-/
#guard_msgs in
#check Obelisk.Substrate.meridianField_swap_eq_mul

/--
info: 'Obelisk.Substrate.onLateralInterface_spectral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.onLateralInterface_spectral

/--
info: Obelisk.Substrate.onLateralInterface_spectral.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections J Θ) (p : Obelisk.Pt ℝ Θ)
  (hp : Obelisk.OnLateralInterface p) :
  Obelisk.Substrate.meridianField J μ p = (2 * (1 - p.h)) • Obelisk.Substrate.spectralIdempotent J (μ.dir p.θ) 1 ∧
    J.norm (Obelisk.Substrate.meridianField J μ p) = 0
-/
#guard_msgs in
#check Obelisk.Substrate.onLateralInterface_spectral

/--
info: 'Obelisk.Substrate.inInterior_norm_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.inInterior_norm_pos

/--
info: Obelisk.Substrate.inInterior_norm_pos.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections J Θ) (p : Obelisk.Pt ℝ Θ)
  (hp : Obelisk.InInterior p) : 0 < J.norm (Obelisk.Substrate.meridianField J μ p)
-/
#guard_msgs in
#check Obelisk.Substrate.inInterior_norm_pos

/--
info: 'Obelisk.Substrate.isCell_norm_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.isCell_norm_nonpos

/--
info: Obelisk.Substrate.isCell_norm_nonpos.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections J Θ) (p : Obelisk.Pt ℝ Θ)
  (hp : Obelisk.IsCell p) : J.norm (Obelisk.Substrate.meridianField J μ p) ≤ 0
-/
#guard_msgs in
#check Obelisk.Substrate.isCell_norm_nonpos

/--
info: 'Obelisk.Substrate.inStrictExterior_to_substrate_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.inStrictExterior_to_substrate_exterior

/--
info: Obelisk.Substrate.inStrictExterior_to_substrate_exterior.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections J Θ) (p : Obelisk.Pt ℝ Θ)
  (hp : Obelisk.InStrictExterior p) : Obelisk.Substrate.Exterior J (Obelisk.Substrate.meridianField J μ p)
-/
#guard_msgs in
#check Obelisk.Substrate.inStrictExterior_to_substrate_exterior

/--
info: def Obelisk.Substrate.spin3CircleDir : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law ℝ :=
{ dir := fun (θ : ℝ) => (0, Real.cos θ, Real.sin θ), trace_zero := Obelisk.Substrate.spin3CircleDir._proof_1,
  unit_form := Obelisk.Substrate.spin3CircleDir._proof_2 }
-/
#guard_msgs in
#print Obelisk.Substrate.spin3CircleDir

/--
info: 'Obelisk.Substrate.spin3_swap_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spin3_swap_eq_mul

/--
info: Obelisk.Substrate.spin3_swap_eq_mul (p : Obelisk.Pt ℝ ℝ) :
  Obelisk.Substrate.meridianField Obelisk.Substrate.spin3Law Obelisk.Substrate.spin3CircleDir (Obelisk.swap p) =
    Obelisk.Substrate.spin3Law.mul (0, Real.cos p.θ, Real.sin p.θ)
      (Obelisk.Substrate.meridianField Obelisk.Substrate.spin3Law Obelisk.Substrate.spin3CircleDir p)
-/
#guard_msgs in
#check Obelisk.Substrate.spin3_swap_eq_mul

/--
info: def Obelisk.Substrate.l1PlanewiseSquare : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3 :=
fun (x : Obelisk.Substrate.Spin3) => (x.1 ^ 2 + (|x.2.1| + |x.2.2|) ^ 2, 2 * x.1 * x.2.1, 2 * x.1 * x.2.2)
-/
#guard_msgs in
#print Obelisk.Substrate.l1PlanewiseSquare

/--
info: 'Obelisk.Substrate.l1PlanewiseSquare_in_span' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.l1PlanewiseSquare_in_span

/--
info: Obelisk.Substrate.l1PlanewiseSquare_in_span (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.l1PlanewiseSquare x =
    (2 * x.1) • x + ((|x.2.1| + |x.2.2|) ^ 2 - x.1 ^ 2) • Obelisk.Substrate.spin3Law.e
-/
#guard_msgs in
#check Obelisk.Substrate.l1PlanewiseSquare_in_span

/--
info: 'Obelisk.Substrate.l1PlanewiseSquare_agrees_on_axes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.l1PlanewiseSquare_agrees_on_axes

/--
info: Obelisk.Substrate.l1PlanewiseSquare_agrees_on_axes (α r : ℝ) :
  Obelisk.Substrate.l1PlanewiseSquare (α, r, 0) = Obelisk.Substrate.spin3Law.mul (α, r, 0) (α, r, 0) ∧
    Obelisk.Substrate.l1PlanewiseSquare (α, 0, r) = Obelisk.Substrate.spin3Law.mul (α, 0, r) (α, 0, r)
-/
#guard_msgs in
#check Obelisk.Substrate.l1PlanewiseSquare_agrees_on_axes

/--
info: 'Obelisk.Substrate.l1PlanewiseSquare_not_parallelogram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.l1PlanewiseSquare_not_parallelogram

/--
info: Obelisk.Substrate.l1PlanewiseSquare_not_parallelogram :
  Obelisk.Substrate.l1PlanewiseSquare ((0, 1, 0) + (0, 0, 1)) +
      Obelisk.Substrate.l1PlanewiseSquare ((0, 1, 0) - (0, 0, 1)) ≠
    2 • Obelisk.Substrate.l1PlanewiseSquare (0, 1, 0) + 2 • Obelisk.Substrate.l1PlanewiseSquare (0, 0, 1)
-/
#guard_msgs in
#check Obelisk.Substrate.l1PlanewiseSquare_not_parallelogram

/--
info: 'Obelisk.Substrate.no_bilinear_mul_for_l1PlanewiseSquare' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.no_bilinear_mul_for_l1PlanewiseSquare

/--
info: Obelisk.Substrate.no_bilinear_mul_for_l1PlanewiseSquare
  (mul : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3)
  (hadd_l : ∀ (x y z : Obelisk.Substrate.Spin3), mul (x + y) z = mul x z + mul y z)
  (hadd_r : ∀ (x y z : Obelisk.Substrate.Spin3), mul x (y + z) = mul x y + mul x z)
  (hsmul_l : ∀ (c : ℝ) (x y : Obelisk.Substrate.Spin3), mul (c • x) y = c • mul x y)
  (hsmul_r : ∀ (c : ℝ) (x y : Obelisk.Substrate.Spin3), mul x (c • y) = c • mul x y) :
  (fun (x : Obelisk.Substrate.Spin3) => mul x x) ≠ Obelisk.Substrate.l1PlanewiseSquare
-/
#guard_msgs in
#check Obelisk.Substrate.no_bilinear_mul_for_l1PlanewiseSquare

/-! ## ObeliskV6.Analysis.Substrate.PrimitivesBridge — `ObeliskV6/Analysis/Substrate/PrimitivesBridge.lean` -/

/--
info: structure Obelisk.Substrate.MeridianDirections.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (Θ : Type) : Type u_1
number of parameters: 5
fields:
  Obelisk.Substrate.MeridianDirections.dir : Θ → E
  Obelisk.Substrate.MeridianDirections.trace_zero : ∀ (θ : Θ), (J.trace : E → ℝ) (self.dir θ) = 0
  Obelisk.Substrate.MeridianDirections.unit_form : ∀ (θ : Θ), Obelisk.Substrate.form J (self.dir θ) (self.dir θ) = 1
constructor:
  Obelisk.Substrate.MeridianDirections.mk.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
    {J : Obelisk.Substrate.QuadraticLaw E} {Θ : Type} (dir : Θ → E)
    (trace_zero : ∀ (θ : Θ), (J.trace : E → ℝ) (dir θ) = 0)
    (unit_form : ∀ (θ : Θ), Obelisk.Substrate.form J (dir θ) (dir θ) = 1) : Obelisk.Substrate.MeridianDirections J Θ
-/
#guard_msgs in
#print Obelisk.Substrate.MeridianDirections
