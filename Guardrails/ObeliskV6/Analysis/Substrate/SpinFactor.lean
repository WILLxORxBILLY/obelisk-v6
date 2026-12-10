import ObeliskV6.Analysis.Substrate.SpinFactor

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.SpinFactor`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.SpinFactor — `ObeliskV6/Analysis/Substrate/SpinFactor.lean` -/

/--
info: def Obelisk.Substrate.pairLaw : Obelisk.Substrate.QuadraticLaw (ℝ × ℝ) :=
{ mul := fun (x y : ℝ × ℝ) => (x.1 * y.1, x.2 * y.2), e := (1, 1), mul_e := Obelisk.Substrate.pairLaw._proof_1,
  mul_comm := Obelisk.Substrate.pairLaw._proof_2, mul_add := Obelisk.Substrate.pairLaw._proof_3,
  mul_smul := Obelisk.Substrate.pairLaw._proof_4, trace := (1 / 2) • (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ),
  trace_e := Obelisk.Substrate.pairLaw._proof_7, norm := fun (x : ℝ × ℝ) => x.1 * x.2,
  square := Obelisk.Substrate.pairLaw._proof_8 }
-/
#guard_msgs in
#print Obelisk.Substrate.pairLaw

/--
info: 'Obelisk.Substrate.pairLaw_formallyReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairLaw_formallyReal

/--
info: Obelisk.Substrate.pairLaw_formallyReal : Obelisk.Substrate.FormallyReal Obelisk.Substrate.pairLaw
-/
#guard_msgs in
#check Obelisk.Substrate.pairLaw_formallyReal

/--
info: @[reducible] def Obelisk.Substrate.Spin3 : Type :=
ℝ × ℝ × ℝ
-/
#guard_msgs in
#print Obelisk.Substrate.Spin3

/--
info: def Obelisk.Substrate.spin3Law : Obelisk.Substrate.QuadraticLaw Obelisk.Substrate.Spin3 :=
{
  mul := fun (x y : Obelisk.Substrate.Spin3) =>
    (x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2, x.1 * y.2.1 + y.1 * x.2.1, x.1 * y.2.2 + y.1 * x.2.2),
  e := (1, 0, 0), mul_e := Obelisk.Substrate.spin3Law._proof_1, mul_comm := Obelisk.Substrate.spin3Law._proof_2,
  mul_add := Obelisk.Substrate.spin3Law._proof_3, mul_smul := Obelisk.Substrate.spin3Law._proof_4,
  trace := LinearMap.fst ℝ ℝ (ℝ × ℝ), trace_e := Obelisk.Substrate.spin3Law._proof_5,
  norm := fun (x : Obelisk.Substrate.Spin3) => x.1 ^ 2 - (x.2.1 ^ 2 + x.2.2 ^ 2),
  square := Obelisk.Substrate.spin3Law._proof_6 }
-/
#guard_msgs in
#print Obelisk.Substrate.spin3Law

/--
info: 'Obelisk.Substrate.spin3Law_formallyReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spin3Law_formallyReal

/--
info: Obelisk.Substrate.spin3Law_formallyReal : Obelisk.Substrate.FormallyReal Obelisk.Substrate.spin3Law
-/
#guard_msgs in
#check Obelisk.Substrate.spin3Law_formallyReal
