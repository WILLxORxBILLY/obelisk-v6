import ObeliskV6.Analysis.Substrate.PairingInvariants

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.PairingInvariants`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.PairingInvariants — `ObeliskV6/Analysis/Substrate/PairingInvariants.lean` -/

/--
info: def Obelisk.Substrate.pairingField : {Θ : Type} →
  Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ → Obelisk.Pt ℝ Θ → Matrix (Fin 2) (Fin 2) ℝ :=
fun {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ) (p : Obelisk.Pt ℝ Θ) =>
  Obelisk.Substrate.pairingOp (Obelisk.Substrate.meridianField Obelisk.Substrate.spin3Law μ p)
-/
#guard_msgs in
#print Obelisk.Substrate.pairingField

/--
info: def Obelisk.Substrate.pairingDir : {Θ : Type} →
  Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ → Θ → Matrix (Fin 2) (Fin 2) ℝ :=
fun {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ) (θ : Θ) =>
  Obelisk.Substrate.pairingOp (μ.dir θ)
-/
#guard_msgs in
#print Obelisk.Substrate.pairingDir

/--
info: def Obelisk.Substrate.boundaryProjector : {Θ : Type} →
  Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ → Θ → Matrix (Fin 2) (Fin 2) ℝ :=
fun {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ) (θ : Θ) =>
  Obelisk.Substrate.pairingOp (Obelisk.Substrate.spectralIdempotent Obelisk.Substrate.spin3Law (μ.dir θ) 1)
-/
#guard_msgs in
#print Obelisk.Substrate.boundaryProjector

/--
info: 'Obelisk.Substrate.pairingField_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingField_eq

/--
info: Obelisk.Substrate.pairingField_eq {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ)
  (p : Obelisk.Pt ℝ Θ) : Obelisk.Substrate.pairingField μ p = (1 - p.h) • 1 + p.r • Obelisk.Substrate.pairingDir μ p.θ
-/
#guard_msgs in
#check Obelisk.Substrate.pairingField_eq

/--
info: 'Obelisk.Substrate.pairingField_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingField_det

/--
info: Obelisk.Substrate.pairingField_det {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ)
  (p : Obelisk.Pt ℝ Θ) : (Obelisk.Substrate.pairingField μ p).det = (1 - p.h) ^ 2 - p.r ^ 2
-/
#guard_msgs in
#check Obelisk.Substrate.pairingField_det

/--
info: 'Obelisk.Substrate.pairingField_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingField_trace

/--
info: Obelisk.Substrate.pairingField_trace {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ)
  (p : Obelisk.Pt ℝ Θ) : (Obelisk.Substrate.pairingField μ p).trace = 2 * (1 - p.h)
-/
#guard_msgs in
#check Obelisk.Substrate.pairingField_trace

/--
info: 'Obelisk.Substrate.pairingField_apex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingField_apex

/--
info: Obelisk.Substrate.pairingField_apex {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ)
  (θ : Θ) : Obelisk.Substrate.pairingField μ (Obelisk.apex θ) = 0
-/
#guard_msgs in
#check Obelisk.Substrate.pairingField_apex

/--
info: 'Obelisk.Substrate.inInterior_iff_det_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.inInterior_iff_det_pos

/--
info: Obelisk.Substrate.inInterior_iff_det_pos {Θ : Type}
  (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ) (p : Obelisk.Pt ℝ Θ) (hh0 : 0 ≤ p.h)
  (hh1 : p.h < 1) (hr0 : 0 ≤ p.r) : Obelisk.InInterior p ↔ 0 < (Obelisk.Substrate.pairingField μ p).det
-/
#guard_msgs in
#check Obelisk.Substrate.inInterior_iff_det_pos

/--
info: 'Obelisk.Substrate.onLateralInterface_iff_det_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.onLateralInterface_iff_det_zero

/--
info: Obelisk.Substrate.onLateralInterface_iff_det_zero {Θ : Type}
  (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ) (p : Obelisk.Pt ℝ Θ) (hh0 : 0 ≤ p.h)
  (hh1 : p.h < 1) (hr0 : 0 ≤ p.r) : Obelisk.OnLateralInterface p ↔ (Obelisk.Substrate.pairingField μ p).det = 0
-/
#guard_msgs in
#check Obelisk.Substrate.onLateralInterface_iff_det_zero

/--
info: 'Obelisk.Substrate.isCell_iff_det_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.isCell_iff_det_nonpos

/--
info: Obelisk.Substrate.isCell_iff_det_nonpos {Θ : Type}
  (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ) (p : Obelisk.Pt ℝ Θ) (hh1 : p.h < 1)
  (hr0 : 0 ≤ p.r) (hr1 : p.r ≤ 1) : Obelisk.IsCell p ↔ (Obelisk.Substrate.pairingField μ p).det ≤ 0
-/
#guard_msgs in
#check Obelisk.Substrate.isCell_iff_det_nonpos

/--
info: 'Obelisk.Substrate.boundaryProjector_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.boundaryProjector_idem

/--
info: Obelisk.Substrate.boundaryProjector_idem {Θ : Type}
  (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ) (θ : Θ) :
  Obelisk.Substrate.boundaryProjector μ θ * Obelisk.Substrate.boundaryProjector μ θ =
    Obelisk.Substrate.boundaryProjector μ θ
-/
#guard_msgs in
#check Obelisk.Substrate.boundaryProjector_idem

/--
info: 'Obelisk.Substrate.boundaryProjector_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.boundaryProjector_trace

/--
info: Obelisk.Substrate.boundaryProjector_trace {Θ : Type}
  (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ) (θ : Θ) :
  (Obelisk.Substrate.boundaryProjector μ θ).trace = 1
-/
#guard_msgs in
#check Obelisk.Substrate.boundaryProjector_trace

/--
info: 'Obelisk.Substrate.boundaryProjector_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.boundaryProjector_det

/--
info: Obelisk.Substrate.boundaryProjector_det {Θ : Type}
  (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ) (θ : Θ) :
  (Obelisk.Substrate.boundaryProjector μ θ).det = 0
-/
#guard_msgs in
#check Obelisk.Substrate.boundaryProjector_det

/--
info: 'Obelisk.Substrate.pairingField_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingField_boundary

/--
info: Obelisk.Substrate.pairingField_boundary {Θ : Type}
  (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ) (p : Obelisk.Pt ℝ Θ)
  (hp : Obelisk.OnLateralInterface p) :
  Obelisk.Substrate.pairingField μ p = (2 * (1 - p.h)) • Obelisk.Substrate.boundaryProjector μ p.θ
-/
#guard_msgs in
#check Obelisk.Substrate.pairingField_boundary

/--
info: 'Obelisk.Substrate.pairingDir_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingDir_mul_self

/--
info: Obelisk.Substrate.pairingDir_mul_self {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ)
  (θ : Θ) : Obelisk.Substrate.pairingDir μ θ * Obelisk.Substrate.pairingDir μ θ = 1
-/
#guard_msgs in
#check Obelisk.Substrate.pairingDir_mul_self

/--
info: 'Obelisk.Substrate.pairingDir_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingDir_trace

/--
info: Obelisk.Substrate.pairingDir_trace {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ)
  (θ : Θ) : (Obelisk.Substrate.pairingDir μ θ).trace = 0
-/
#guard_msgs in
#check Obelisk.Substrate.pairingDir_trace

/--
info: 'Obelisk.Substrate.pairingDir_commute' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingDir_commute

/--
info: Obelisk.Substrate.pairingDir_commute {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ)
  (p : Obelisk.Pt ℝ Θ) :
  Obelisk.Substrate.pairingDir μ p.θ * Obelisk.Substrate.pairingField μ p =
    Obelisk.Substrate.pairingField μ p * Obelisk.Substrate.pairingDir μ p.θ
-/
#guard_msgs in
#check Obelisk.Substrate.pairingDir_commute

/--
info: 'Obelisk.Substrate.pairingField_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingField_swap

/--
info: Obelisk.Substrate.pairingField_swap {Θ : Type} (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ)
  (p : Obelisk.Pt ℝ Θ) :
  Obelisk.Substrate.pairingField μ (Obelisk.swap p) =
    Obelisk.Substrate.pairingDir μ p.θ * Obelisk.Substrate.pairingField μ p
-/
#guard_msgs in
#check Obelisk.Substrate.pairingField_swap

/--
info: 'Obelisk.Substrate.pairingField_swap_jordan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingField_swap_jordan

/--
info: Obelisk.Substrate.pairingField_swap_jordan {Θ : Type}
  (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ) (p : Obelisk.Pt ℝ Θ) :
  Obelisk.Substrate.pairingField μ (Obelisk.swap p) =
    (1 / 2) •
      (Obelisk.Substrate.pairingDir μ p.θ * Obelisk.Substrate.pairingField μ p +
        Obelisk.Substrate.pairingField μ p * Obelisk.Substrate.pairingDir μ p.θ)
-/
#guard_msgs in
#check Obelisk.Substrate.pairingField_swap_jordan

/--
info: def Obelisk.Substrate.twoChanLine : ℝ → Obelisk.Substrate.Spin3 :=
fun (d : ℝ) => (d / 2, d / 2, 0)
-/
#guard_msgs in
#print Obelisk.Substrate.twoChanLine

/--
info: def Obelisk.Substrate.twoChanSecond : ℝ → Obelisk.Substrate.Spin3 :=
fun (d : ℝ) => (d ^ 2 / 2 - 1, d ^ 2 / 2, 0)
-/
#guard_msgs in
#print Obelisk.Substrate.twoChanSecond

/--
info: 'Obelisk.Substrate.twoChanLine_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanLine_eq

/--
info: Obelisk.Substrate.twoChanLine_eq (d : ℝ) : Obelisk.Substrate.twoChanLine d = d • Obelisk.Substrate.chanOne
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanLine_eq

/--
info: 'Obelisk.Substrate.twoChanSecond_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanSecond_eq

/--
info: Obelisk.Substrate.twoChanSecond_eq (d : ℝ) :
  Obelisk.Substrate.twoChanSecond d = (d ^ 2 - 1) • Obelisk.Substrate.chanOne - Obelisk.Substrate.chanPsi
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanSecond_eq

/--
info: 'Obelisk.Substrate.pairingOp_twoChanLine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingOp_twoChanLine

/--
info: Obelisk.Substrate.pairingOp_twoChanLine (d : ℝ) :
  Obelisk.Substrate.pairingOp (Obelisk.Substrate.twoChanLine d) = !![d, 0; 0, 0]
-/
#guard_msgs in
#check Obelisk.Substrate.pairingOp_twoChanLine

/--
info: 'Obelisk.Substrate.pairingOp_twoChanSecond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingOp_twoChanSecond

/--
info: Obelisk.Substrate.pairingOp_twoChanSecond (d : ℝ) :
  Obelisk.Substrate.pairingOp (Obelisk.Substrate.twoChanSecond d) = !![d ^ 2 - 1, 0; 0, -1]
-/
#guard_msgs in
#check Obelisk.Substrate.pairingOp_twoChanSecond

/--
info: 'Obelisk.Substrate.twoChanLine_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanLine_sq

/--
info: Obelisk.Substrate.twoChanLine_sq (d : ℝ) :
  Obelisk.Substrate.spin3Law.mul (Obelisk.Substrate.twoChanLine d) (Obelisk.Substrate.twoChanLine d) =
    Obelisk.Substrate.spin3Law.e + Obelisk.Substrate.twoChanSecond d
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanLine_sq

/--
info: 'Obelisk.Substrate.twoChanLine_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanLine_mul_self

/--
info: Obelisk.Substrate.twoChanLine_mul_self (d : ℝ) :
  Obelisk.Substrate.spin3Law.mul (Obelisk.Substrate.twoChanLine d) (Obelisk.Substrate.twoChanLine d) =
    d • Obelisk.Substrate.twoChanLine d
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanLine_mul_self

/--
info: 'Obelisk.Substrate.twoChanSecond_mul_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanSecond_mul_line

/--
info: Obelisk.Substrate.twoChanSecond_mul_line (d : ℝ) :
  Obelisk.Substrate.spin3Law.mul (Obelisk.Substrate.twoChanSecond d) (Obelisk.Substrate.twoChanLine d) =
    (d ^ 2 - 1) • Obelisk.Substrate.twoChanLine d
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanSecond_mul_line

/--
info: 'Obelisk.Substrate.twoChanLine_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanLine_norm

/--
info: Obelisk.Substrate.twoChanLine_norm (d : ℝ) : Obelisk.Substrate.spin3Law.norm (Obelisk.Substrate.twoChanLine d) = 0
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanLine_norm

/--
info: 'Obelisk.Substrate.twoChanSecond_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanSecond_norm

/--
info: Obelisk.Substrate.twoChanSecond_norm (d : ℝ) :
  Obelisk.Substrate.spin3Law.norm (Obelisk.Substrate.twoChanSecond d) = -(d ^ 2 - 1)
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanSecond_norm

/--
info: 'Obelisk.Substrate.recouplingOf_eq_axisOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.recouplingOf_eq_axisOp

/--
info: Obelisk.Substrate.recouplingOf_eq_axisOp (d s : ℝ) :
  Obelisk.Substrate.recouplingOf d s = Obelisk.Substrate.axisOp (1 / d) (s / d)
-/
#guard_msgs in
#check Obelisk.Substrate.recouplingOf_eq_axisOp

/--
info: 'Obelisk.Substrate.mirrorAxis_involutive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mirrorAxis_involutive

/--
info: Obelisk.Substrate.mirrorAxis_involutive (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.mirrorAxis u v (Obelisk.Substrate.mirrorAxis u v x) = x
-/
#guard_msgs in
#check Obelisk.Substrate.mirrorAxis_involutive

/--
info: 'Obelisk.Substrate.mirrorAxis_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mirrorAxis_mul

/--
info: Obelisk.Substrate.mirrorAxis_mul (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) (x y : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.mirrorAxis u v (Obelisk.Substrate.spin3Law.mul x y) =
    Obelisk.Substrate.spin3Law.mul (Obelisk.Substrate.mirrorAxis u v x) (Obelisk.Substrate.mirrorAxis u v y)
-/
#guard_msgs in
#check Obelisk.Substrate.mirrorAxis_mul

/--
info: def Obelisk.Substrate.mirrorAxisLin : ℝ → ℝ → Obelisk.Substrate.Spin3 →ₗ[ℝ] Obelisk.Substrate.Spin3 :=
fun (u v : ℝ) => { toFun := Obelisk.Substrate.mirrorAxis u v, map_add' := ⋯, map_smul' := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.mirrorAxisLin

/--
info: 'Obelisk.Substrate.recoupling_axis_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.recoupling_axis_unit

/--
info: Obelisk.Substrate.recoupling_axis_unit (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) : (1 / d) ^ 2 + (s / d) ^ 2 = 1
-/
#guard_msgs in
#check Obelisk.Substrate.recoupling_axis_unit

/--
info: def Obelisk.Substrate.twoChanRepair : (d s : ℝ) →
  d ≠ 0 → s ^ 2 = d ^ 2 - 1 → Obelisk.Substrate.Spin3 ≃ₗ[ℝ] Obelisk.Substrate.Spin3 :=
fun (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) =>
  LinearEquiv.ofInvolutive (Obelisk.Substrate.mirrorAxisLin (1 / d) (s / d)) ⋯
-/
#guard_msgs in
#print Obelisk.Substrate.twoChanRepair

/--
info: 'Obelisk.Substrate.twoChanRepair_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanRepair_apply

/--
info: Obelisk.Substrate.twoChanRepair_apply (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) (x : Obelisk.Substrate.Spin3) :
  (Obelisk.Substrate.twoChanRepair d s hd hs : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3) x =
    Obelisk.Substrate.mirrorAxis (1 / d) (s / d) x
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanRepair_apply

/--
info: 'Obelisk.Substrate.pairingOp_twoChanRepair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairingOp_twoChanRepair

/--
info: Obelisk.Substrate.pairingOp_twoChanRepair (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1)
  (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.pairingOp
      ((Obelisk.Substrate.twoChanRepair d s hd hs : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3) x) =
    Obelisk.Substrate.recouplingOf d s * Obelisk.Substrate.pairingOp x * Obelisk.Substrate.recouplingOf d s
-/
#guard_msgs in
#check Obelisk.Substrate.pairingOp_twoChanRepair

/--
info: 'Obelisk.Substrate.twoChanRepair_isAut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanRepair_isAut

/--
info: Obelisk.Substrate.twoChanRepair_isAut (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
  Obelisk.Substrate.IsAut Obelisk.Substrate.spin3Law (Obelisk.Substrate.twoChanRepair d s hd hs)
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanRepair_isAut

/--
info: 'Obelisk.Substrate.twoChanRepair_chanOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanRepair_chanOne

/--
info: Obelisk.Substrate.twoChanRepair_chanOne (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
  (Obelisk.Substrate.twoChanRepair d s hd hs : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3)
      Obelisk.Substrate.chanOne =
    (1 / 2, (2 / d ^ 2 - 1) / 2, 2 * s / d ^ 2 / 2)
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanRepair_chanOne

/--
info: 'Obelisk.Substrate.twoChanRepair_chanPsi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanRepair_chanPsi

/--
info: Obelisk.Substrate.twoChanRepair_chanPsi (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
  (Obelisk.Substrate.twoChanRepair d s hd hs : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3)
      Obelisk.Substrate.chanPsi =
    (1 / 2, -(2 / d ^ 2 - 1) / 2, -(2 * s / d ^ 2) / 2)
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanRepair_chanPsi

/--
info: 'Obelisk.Substrate.twoChan_axis_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChan_axis_unit

/--
info: Obelisk.Substrate.twoChan_axis_unit (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
  (2 / d ^ 2 - 1) ^ 2 + (2 * s / d ^ 2) ^ 2 = 1
-/
#guard_msgs in
#check Obelisk.Substrate.twoChan_axis_unit

/--
info: 'Obelisk.Substrate.mirrorAxis_eq_repair_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mirrorAxis_eq_repair_conj

/--
info: Obelisk.Substrate.mirrorAxis_eq_repair_conj (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1)
  (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.mirrorAxis (2 / d ^ 2 - 1) (2 * s / d ^ 2) x =
    (Obelisk.Substrate.twoChanRepair d s hd hs : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3)
      (Obelisk.Substrate.mirrorOne
        ((Obelisk.Substrate.twoChanRepair d s hd hs : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3) x))
-/
#guard_msgs in
#check Obelisk.Substrate.mirrorAxis_eq_repair_conj

/--
info: 'Obelisk.Substrate.two_rootHalf_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.two_rootHalf_sq

/--
info: Obelisk.Substrate.two_rootHalf_sq : (2 * Obelisk.Substrate.rootHalf) ^ 2 = 2
-/
#guard_msgs in
#check Obelisk.Substrate.two_rootHalf_sq

/--
info: 'Obelisk.Substrate.twoChanLine_ising' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanLine_ising

/--
info: Obelisk.Substrate.twoChanLine_ising :
  Obelisk.Substrate.twoChanLine (2 * Obelisk.Substrate.rootHalf) = Obelisk.Substrate.isingElt ObeliskV6.Fusion.Ising.L.N
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanLine_ising

/--
info: 'Obelisk.Substrate.twoChanSecond_ising' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanSecond_ising

/--
info: Obelisk.Substrate.twoChanSecond_ising :
  Obelisk.Substrate.twoChanSecond (2 * Obelisk.Substrate.rootHalf) =
    Obelisk.Substrate.isingElt ObeliskV6.Fusion.Ising.L.eta
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanSecond_ising

/--
info: 'Obelisk.Substrate.inv_two_rootHalf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.inv_two_rootHalf

/--
info: Obelisk.Substrate.inv_two_rootHalf : 1 / (2 * Obelisk.Substrate.rootHalf) = Obelisk.Substrate.rootHalf
-/
#guard_msgs in
#check Obelisk.Substrate.inv_two_rootHalf

/--
info: 'Obelisk.Substrate.recouplingOf_ising' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.recouplingOf_ising

/--
info: Obelisk.Substrate.recouplingOf_ising :
  Obelisk.Substrate.recouplingOf (2 * Obelisk.Substrate.rootHalf) 1 = Obelisk.Substrate.recoupling
-/
#guard_msgs in
#check Obelisk.Substrate.recouplingOf_ising

/--
info: 'Obelisk.Substrate.twoChanRepair_ising' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanRepair_ising

/--
info: Obelisk.Substrate.twoChanRepair_ising (hd : 2 * Obelisk.Substrate.rootHalf ≠ 0)
  (hs : 1 ^ 2 = (2 * Obelisk.Substrate.rootHalf) ^ 2 - 1) (x : Obelisk.Substrate.Spin3) :
  (Obelisk.Substrate.twoChanRepair (2 * Obelisk.Substrate.rootHalf) 1 hd hs :
        Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3)
      x =
    (Obelisk.Substrate.repair : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Spin3) x
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanRepair_ising

/--
info: def Obelisk.Substrate.twoChanDim : ℕ → ℝ :=
fun (n : ℕ) => 2 * Real.cos (Real.pi / (↑n : ℝ))
-/
#guard_msgs in
#print Obelisk.Substrate.twoChanDim

/--
info: 'Obelisk.Substrate.twoChanDim_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanDim_sq

/--
info: Obelisk.Substrate.twoChanDim_sq (n : ℕ) : Obelisk.Substrate.twoChanDim n ^ 2 = 2 + 2 * Real.cos (2 * Real.pi / (↑n : ℝ))
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanDim_sq

/--
info: 'Obelisk.Substrate.twoChanDim_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanDim_pos

/--
info: Obelisk.Substrate.twoChanDim_pos (n : ℕ) (hn : 3 ≤ n) : 0 < Obelisk.Substrate.twoChanDim n
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanDim_pos

/--
info: 'Obelisk.Substrate.twoChanDim_exists_s' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanDim_exists_s

/--
info: Obelisk.Substrate.twoChanDim_exists_s (n : ℕ) (hn : 3 ≤ n) :
  ∃ (s : ℝ), 0 ≤ s ∧ s ^ 2 = Obelisk.Substrate.twoChanDim n ^ 2 - 1
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanDim_exists_s

/--
info: 'Obelisk.Substrate.twoChanDim_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanDim_four

/--
info: Obelisk.Substrate.twoChanDim_four : Obelisk.Substrate.twoChanDim 4 ^ 2 = 2
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanDim_four

/--
info: 'Obelisk.Substrate.twoChanAxis_cos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanAxis_cos

/--
info: Obelisk.Substrate.twoChanAxis_cos (n : ℕ) (hn : 3 ≤ n) :
  (2 / Obelisk.Substrate.twoChanDim n ^ 2 - 1) * (1 + Real.cos (2 * Real.pi / (↑n : ℝ))) =
    -Real.cos (2 * Real.pi / (↑n : ℝ))
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanAxis_cos

/--
info: 'Obelisk.Substrate.twoChanAxis_not_rational' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanAxis_not_rational

/--
info: Obelisk.Substrate.twoChanAxis_not_rational (n : ℕ) (hn : 5 ≤ n) (h6 : n ≠ 6) (h10 : n ≠ 10) (a b : ℕ) (hb : 0 < b) :
  2 / Obelisk.Substrate.twoChanDim n ^ 2 - 1 ≠ Real.cos (Real.pi * (↑a : ℝ) / (↑b : ℝ))
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanAxis_not_rational

/--
info: 'Obelisk.Substrate.twoChanAxis_not_rational_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanAxis_not_rational_all

/--
info: Obelisk.Substrate.twoChanAxis_not_rational_all (n : ℕ) (hn : 5 ≤ n) (a b : ℕ) (hb : 0 < b) :
  2 / Obelisk.Substrate.twoChanDim n ^ 2 - 1 ≠ Real.cos (Real.pi * (↑a : ℝ) / (↑b : ℝ))
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanAxis_not_rational_all

/--
info: 'Obelisk.Substrate.twoChanDim_pairRotation_iterate_ne_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.twoChanDim_pairRotation_iterate_ne_id

/--
info: Obelisk.Substrate.twoChanDim_pairRotation_iterate_ne_id (n : ℕ) (hn : 5 ≤ n) (s : ℝ)
  (hs : s ^ 2 = Obelisk.Substrate.twoChanDim n ^ 2 - 1) (k : ℕ) (hk : 0 < k) :
  (Obelisk.Substrate.pairRotation (2 / Obelisk.Substrate.twoChanDim n ^ 2 - 1)
        (2 * s / Obelisk.Substrate.twoChanDim n ^ 2))^[k] ≠
    id
-/
#guard_msgs in
#check Obelisk.Substrate.twoChanDim_pairRotation_iterate_ne_id
