import ObeliskV6.Analysis.Junction.Compensator

/-! # Guard entries for `ObeliskV6.Analysis.Junction.Compensator`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Junction.Compensator — `ObeliskV6/Analysis/Junction/Compensator.lean` -/

/--
info: def Obelisk.Junction.X : Matrix (Fin 2) (Fin 2) ℝ :=
!![0, 1; 1, 0]
-/
#guard_msgs in
#print Obelisk.Junction.X

/--
info: def Obelisk.Junction.Z : Matrix (Fin 2) (Fin 2) ℝ :=
!![1, 0; 0, -1]
-/
#guard_msgs in
#print Obelisk.Junction.Z

/--
info: 'Obelisk.Junction.absorb_anticomm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.absorb_anticomm

/--
info: Obelisk.Junction.absorb_anticomm : Obelisk.Junction.Z * Obelisk.Junction.X = -(Obelisk.Junction.X * Obelisk.Junction.Z)
-/
#guard_msgs in
#check Obelisk.Junction.absorb_anticomm

/--
info: 'Obelisk.Junction.absorb_rephase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.absorb_rephase

/--
info: Obelisk.Junction.absorb_rephase (α β : ℝ) :
  β • Obelisk.Junction.Z * α • Obelisk.Junction.X = -(α • Obelisk.Junction.X * β • Obelisk.Junction.Z)
-/
#guard_msgs in
#check Obelisk.Junction.absorb_rephase

/--
info: 'Obelisk.Junction.both_boundaries_blind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.both_boundaries_blind

/--
info: Obelisk.Junction.both_boundaries_blind (w : ZMod 2 × ZMod 2) : (w.2, w.1) = w → w.1 + w.2 = 0
-/
#guard_msgs in
#check Obelisk.Junction.both_boundaries_blind

/--
info: def Obelisk.Junction.J0 : Matrix (Fin 2) (Fin 2) ℝ :=
Obelisk.Junction.X * Obelisk.Junction.Z
-/
#guard_msgs in
#print Obelisk.Junction.J0

/--
info: def Obelisk.Junction.H : Matrix (Fin 2) (Fin 2) ℝ :=
(√2)⁻¹ • (Obelisk.Junction.X + Obelisk.Junction.Z)
-/
#guard_msgs in
#print Obelisk.Junction.H

/--
info: def Obelisk.Junction.Q : Matrix (Fin 2) (Fin 2) ℝ :=
(√2)⁻¹ • (1 + Obelisk.Junction.J0)
-/
#guard_msgs in
#print Obelisk.Junction.Q

/--
info: def Obelisk.Junction.Qinv : Matrix (Fin 2) (Fin 2) ℝ :=
(√2)⁻¹ • (1 - Obelisk.Junction.J0)
-/
#guard_msgs in
#print Obelisk.Junction.Qinv

/--
info: 'Obelisk.Junction.J0_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.J0_eq

/--
info: Obelisk.Junction.J0_eq : Obelisk.Junction.J0 = !![0, -1; 1, 0]
-/
#guard_msgs in
#check Obelisk.Junction.J0_eq

/--
info: 'Obelisk.Junction.H_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.H_eq

/--
info: Obelisk.Junction.H_eq : Obelisk.Junction.H = !![(√2)⁻¹, (√2)⁻¹; (√2)⁻¹, -(√2)⁻¹]
-/
#guard_msgs in
#check Obelisk.Junction.H_eq

/--
info: 'Obelisk.Junction.Q_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Q_eq

/--
info: Obelisk.Junction.Q_eq : Obelisk.Junction.Q = !![(√2)⁻¹, -(√2)⁻¹; (√2)⁻¹, (√2)⁻¹]
-/
#guard_msgs in
#check Obelisk.Junction.Q_eq

/--
info: 'Obelisk.Junction.Qinv_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Qinv_eq

/--
info: Obelisk.Junction.Qinv_eq : Obelisk.Junction.Qinv = !![(√2)⁻¹, (√2)⁻¹; -(√2)⁻¹, (√2)⁻¹]
-/
#guard_msgs in
#check Obelisk.Junction.Qinv_eq

/--
info: 'Obelisk.Junction.J0_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.J0_sq

/--
info: Obelisk.Junction.J0_sq : Obelisk.Junction.J0 * Obelisk.Junction.J0 = -1
-/
#guard_msgs in
#check Obelisk.Junction.J0_sq

/--
info: 'Obelisk.Junction.H_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.H_sq

/--
info: Obelisk.Junction.H_sq : Obelisk.Junction.H * Obelisk.Junction.H = 1
-/
#guard_msgs in
#check Obelisk.Junction.H_sq

/--
info: 'Obelisk.Junction.H_X' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.H_X

/--
info: Obelisk.Junction.H_X : Obelisk.Junction.H * Obelisk.Junction.X = Obelisk.Junction.Z * Obelisk.Junction.H
-/
#guard_msgs in
#check Obelisk.Junction.H_X

/--
info: 'Obelisk.Junction.H_J0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.H_J0

/--
info: Obelisk.Junction.H_J0 : Obelisk.Junction.H * Obelisk.Junction.J0 = -(Obelisk.Junction.J0 * Obelisk.Junction.H)
-/
#guard_msgs in
#check Obelisk.Junction.H_J0

/--
info: 'Obelisk.Junction.Q_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Q_sq

/--
info: Obelisk.Junction.Q_sq : Obelisk.Junction.Q * Obelisk.Junction.Q = Obelisk.Junction.J0
-/
#guard_msgs in
#check Obelisk.Junction.Q_sq

/--
info: 'Obelisk.Junction.Q_pow_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Q_pow_four

/--
info: Obelisk.Junction.Q_pow_four : Obelisk.Junction.Q ^ 4 = -1
-/
#guard_msgs in
#check Obelisk.Junction.Q_pow_four

/--
info: 'Obelisk.Junction.Q_pow_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Q_pow_eight

/--
info: Obelisk.Junction.Q_pow_eight : Obelisk.Junction.Q ^ 8 = 1
-/
#guard_msgs in
#check Obelisk.Junction.Q_pow_eight

/--
info: 'Obelisk.Junction.Q_Qinv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Q_Qinv

/--
info: Obelisk.Junction.Q_Qinv : Obelisk.Junction.Q * Obelisk.Junction.Qinv = 1
-/
#guard_msgs in
#check Obelisk.Junction.Q_Qinv

/--
info: 'Obelisk.Junction.H_Q_H' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.H_Q_H

/--
info: Obelisk.Junction.H_Q_H :
  Obelisk.Junction.H * Obelisk.Junction.Q * Obelisk.Junction.H = -(Obelisk.Junction.Q * Obelisk.Junction.J0)
-/
#guard_msgs in
#check Obelisk.Junction.H_Q_H

/--
info: 'Obelisk.Junction.X_Q_X' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.X_Q_X

/--
info: Obelisk.Junction.X_Q_X : Obelisk.Junction.X * Obelisk.Junction.Q * Obelisk.Junction.X = Obelisk.Junction.Qinv
-/
#guard_msgs in
#check Obelisk.Junction.X_Q_X

/--
info: 'Obelisk.Junction.X_mul_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.X_mul_Q

/--
info: Obelisk.Junction.X_mul_Q : Obelisk.Junction.X * Obelisk.Junction.Q = Obelisk.Junction.H
-/
#guard_msgs in
#check Obelisk.Junction.X_mul_Q

/--
info: 'Obelisk.Junction.invariant_detector_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.invariant_detector_unique

/--
info: Obelisk.Junction.invariant_detector_unique (U : Matrix (Fin 2) (Fin 2) ℝ) (hs : U.transpose = U)
  (hJ : U * Obelisk.Junction.J0 = -(Obelisk.Junction.J0 * U)) (hH : Obelisk.Junction.H * U = U * Obelisk.Junction.H)
  (hU : U * U = 1) : U = Obelisk.Junction.H ∨ U = -Obelisk.Junction.H
-/
#guard_msgs in
#check Obelisk.Junction.invariant_detector_unique

/--
info: 'Obelisk.Junction.single_qtype_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.single_qtype_obstruction

/--
info: Obelisk.Junction.single_qtype_obstruction (z : ℂ) : (starRingEnd ℂ : ℂ → ℂ) z * z ≠ -1
-/
#guard_msgs in
#check Obelisk.Junction.single_qtype_obstruction

/--
info: 'Obelisk.Junction.kramers_pair_reverses_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.kramers_pair_reverses_parity

/--
info: Obelisk.Junction.kramers_pair_reverses_parity.{u_1} {A : Type u_1} [Ring A] [Algebra ℂ A] (θ : A →+* A)
  (hθ : ∀ (c : ℂ) (a : A), (θ : A → A) (c • a) = (starRingEnd ℂ : ℂ → ℂ) c • (θ : A → A) a) (γ₁ γ₂ : A)
  (h1 : (θ : A → A) γ₁ = γ₂) (h2 : (θ : A → A) γ₂ = -γ₁) (hac : γ₁ * γ₂ = -(γ₂ * γ₁)) :
  (θ : A → A) (-Complex.I • (γ₁ * γ₂)) = -(-Complex.I • (γ₁ * γ₂))
-/
#guard_msgs in
#check Obelisk.Junction.kramers_pair_reverses_parity

/--
info: def Obelisk.Junction.g1 : Matrix (Fin 4) (Fin 4) ℂ :=
!![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]
-/
#guard_msgs in
#print Obelisk.Junction.g1

/--
info: def Obelisk.Junction.g2 : Matrix (Fin 4) (Fin 4) ℂ :=
!![0, -Complex.I, 0, 0; Complex.I, 0, 0, 0; 0, 0, 0, -Complex.I; 0, 0, Complex.I, 0]
-/
#guard_msgs in
#print Obelisk.Junction.g2

/--
info: def Obelisk.Junction.g3 : Matrix (Fin 4) (Fin 4) ℂ :=
!![0, 0, 1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, -1, 0, 0]
-/
#guard_msgs in
#print Obelisk.Junction.g3

/--
info: def Obelisk.Junction.g4 : Matrix (Fin 4) (Fin 4) ℂ :=
!![0, 0, -Complex.I, 0; 0, 0, 0, Complex.I; Complex.I, 0, 0, 0; 0, -Complex.I, 0, 0]
-/
#guard_msgs in
#print Obelisk.Junction.g4

/--
info: def Obelisk.Junction.PA : Matrix (Fin 4) (Fin 4) ℂ :=
Matrix.diagonal ![1, -1, 1, -1]
-/
#guard_msgs in
#print Obelisk.Junction.PA

/--
info: def Obelisk.Junction.PB : Matrix (Fin 4) (Fin 4) ℂ :=
Matrix.diagonal ![1, 1, -1, -1]
-/
#guard_msgs in
#print Obelisk.Junction.PB

/--
info: def Obelisk.Junction.P : Matrix (Fin 4) (Fin 4) ℂ :=
Matrix.diagonal ![1, -1, -1, 1]
-/
#guard_msgs in
#print Obelisk.Junction.P

/--
info: def Obelisk.Junction.M : Matrix (Fin 4) (Fin 4) ℂ :=
!![0, 0, 0, 1; 0, 0, Complex.I, 0; 0, -Complex.I, 0, 0; 1, 0, 0, 0]
-/
#guard_msgs in
#print Obelisk.Junction.M

/--
info: def Obelisk.Junction.Minv : Matrix (Fin 4) (Fin 4) ℂ :=
!![0, 0, 0, 1; 0, 0, Complex.I, 0; 0, -Complex.I, 0, 0; 1, 0, 0, 0]
-/
#guard_msgs in
#print Obelisk.Junction.Minv

/--
info: def Obelisk.Junction.tr : Matrix (Fin 4) (Fin 4) ℂ → Matrix (Fin 4) (Fin 4) ℂ :=
fun (A : Matrix (Fin 4) (Fin 4) ℂ) => Obelisk.Junction.M * A.map (⇑(starRingEnd ℂ) : ℂ → ℂ) * Obelisk.Junction.Minv
-/
#guard_msgs in
#print Obelisk.Junction.tr

/--
info: 'Obelisk.Junction.M_Minv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.M_Minv

/--
info: Obelisk.Junction.M_Minv : Obelisk.Junction.M * Obelisk.Junction.Minv = 1
-/
#guard_msgs in
#check Obelisk.Junction.M_Minv

/--
info: 'Obelisk.Junction.gamma_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.gamma_sq

/--
info: Obelisk.Junction.gamma_sq :
  Obelisk.Junction.g1 * Obelisk.Junction.g1 = 1 ∧
    Obelisk.Junction.g2 * Obelisk.Junction.g2 = 1 ∧
      Obelisk.Junction.g3 * Obelisk.Junction.g3 = 1 ∧ Obelisk.Junction.g4 * Obelisk.Junction.g4 = 1
-/
#guard_msgs in
#check Obelisk.Junction.gamma_sq

/--
info: 'Obelisk.Junction.gamma_anticomm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.gamma_anticomm

/--
info: Obelisk.Junction.gamma_anticomm :
  Obelisk.Junction.g1 * Obelisk.Junction.g2 = -(Obelisk.Junction.g2 * Obelisk.Junction.g1) ∧
    Obelisk.Junction.g1 * Obelisk.Junction.g3 = -(Obelisk.Junction.g3 * Obelisk.Junction.g1) ∧
      Obelisk.Junction.g1 * Obelisk.Junction.g4 = -(Obelisk.Junction.g4 * Obelisk.Junction.g1) ∧
        Obelisk.Junction.g2 * Obelisk.Junction.g3 = -(Obelisk.Junction.g3 * Obelisk.Junction.g2) ∧
          Obelisk.Junction.g2 * Obelisk.Junction.g4 = -(Obelisk.Junction.g4 * Obelisk.Junction.g2) ∧
            Obelisk.Junction.g3 * Obelisk.Junction.g4 = -(Obelisk.Junction.g4 * Obelisk.Junction.g3)
-/
#guard_msgs in
#check Obelisk.Junction.gamma_anticomm

/--
info: 'Obelisk.Junction.PA_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.PA_eq

/--
info: Obelisk.Junction.PA_eq : Obelisk.Junction.PA = -Complex.I • (Obelisk.Junction.g1 * Obelisk.Junction.g2)
-/
#guard_msgs in
#check Obelisk.Junction.PA_eq

/--
info: 'Obelisk.Junction.PB_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.PB_eq

/--
info: Obelisk.Junction.PB_eq : Obelisk.Junction.PB = -Complex.I • (Obelisk.Junction.g3 * Obelisk.Junction.g4)
-/
#guard_msgs in
#check Obelisk.Junction.PB_eq

/--
info: 'Obelisk.Junction.P_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.P_eq

/--
info: Obelisk.Junction.P_eq : Obelisk.Junction.P = Obelisk.Junction.PA * Obelisk.Junction.PB
-/
#guard_msgs in
#check Obelisk.Junction.P_eq

/--
info: 'Obelisk.Junction.T_gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.T_gamma

/--
info: Obelisk.Junction.T_gamma :
  Obelisk.Junction.tr Obelisk.Junction.g1 = Obelisk.Junction.g2 ∧
    Obelisk.Junction.tr Obelisk.Junction.g2 = -Obelisk.Junction.g1 ∧
      Obelisk.Junction.tr Obelisk.Junction.g3 = Obelisk.Junction.g4 ∧
        Obelisk.Junction.tr Obelisk.Junction.g4 = -Obelisk.Junction.g3
-/
#guard_msgs in
#check Obelisk.Junction.T_gamma

/--
info: 'Obelisk.Junction.T_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.T_sq

/--
info: Obelisk.Junction.T_sq : Obelisk.Junction.M * Obelisk.Junction.M.map (⇑(starRingEnd ℂ) : ℂ → ℂ) = Obelisk.Junction.P
-/
#guard_msgs in
#check Obelisk.Junction.T_sq

/--
info: 'Obelisk.Junction.T_PA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.T_PA

/--
info: Obelisk.Junction.T_PA : Obelisk.Junction.tr Obelisk.Junction.PA = -Obelisk.Junction.PA
-/
#guard_msgs in
#check Obelisk.Junction.T_PA

/--
info: 'Obelisk.Junction.T_PB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.T_PB

/--
info: Obelisk.Junction.T_PB : Obelisk.Junction.tr Obelisk.Junction.PB = -Obelisk.Junction.PB
-/
#guard_msgs in
#check Obelisk.Junction.T_PB

/--
info: 'Obelisk.Junction.T_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.T_P

/--
info: Obelisk.Junction.T_P : Obelisk.Junction.tr Obelisk.Junction.P = Obelisk.Junction.P
-/
#guard_msgs in
#check Obelisk.Junction.T_P

/--
info: def Obelisk.Junction.U : Matrix (Fin 4) (Fin 4) ℂ :=
Complex.I • (Obelisk.Junction.g1 * Obelisk.Junction.g3) *
  (2⁻¹ • (1 + Obelisk.Junction.P) - Complex.I • 2⁻¹ • (1 - Obelisk.Junction.P))
-/
#guard_msgs in
#print Obelisk.Junction.U

/--
info: 'Obelisk.Junction.U_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.U_eq

/--
info: Obelisk.Junction.U_eq : Obelisk.Junction.U = !![0, 0, 0, -Complex.I; 0, 0, 1, 0; 0, -1, 0, 0; Complex.I, 0, 0, 0]
-/
#guard_msgs in
#check Obelisk.Junction.U_eq

/--
info: 'Obelisk.Junction.U_unitary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.U_unitary

/--
info: Obelisk.Junction.U_unitary : Obelisk.Junction.U.conjTranspose * Obelisk.Junction.U = 1
-/
#guard_msgs in
#check Obelisk.Junction.U_unitary

/--
info: 'Obelisk.Junction.U_comm_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.U_comm_P

/--
info: Obelisk.Junction.U_comm_P : Obelisk.Junction.U * Obelisk.Junction.P = Obelisk.Junction.P * Obelisk.Junction.U
-/
#guard_msgs in
#check Obelisk.Junction.U_comm_P

/--
info: 'Obelisk.Junction.U_anticomm_PA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.U_anticomm_PA

/--
info: Obelisk.Junction.U_anticomm_PA : Obelisk.Junction.U * Obelisk.Junction.PA = -(Obelisk.Junction.PA * Obelisk.Junction.U)
-/
#guard_msgs in
#check Obelisk.Junction.U_anticomm_PA

/--
info: 'Obelisk.Junction.U_anticomm_PB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.U_anticomm_PB

/--
info: Obelisk.Junction.U_anticomm_PB : Obelisk.Junction.U * Obelisk.Junction.PB = -(Obelisk.Junction.PB * Obelisk.Junction.U)
-/
#guard_msgs in
#check Obelisk.Junction.U_anticomm_PB

/--
info: 'Obelisk.Junction.T_U' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.T_U

/--
info: Obelisk.Junction.T_U : Obelisk.Junction.tr Obelisk.Junction.U = Obelisk.Junction.U
-/
#guard_msgs in
#check Obelisk.Junction.T_U

/--
info: 'Obelisk.Junction.U_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.U_sq

/--
info: Obelisk.Junction.U_sq : Obelisk.Junction.U * Obelisk.Junction.U = Obelisk.Junction.P
-/
#guard_msgs in
#check Obelisk.Junction.U_sq

/--
info: 'Obelisk.Junction.P_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.P_sq

/--
info: Obelisk.Junction.P_sq : Obelisk.Junction.P * Obelisk.Junction.P = 1
-/
#guard_msgs in
#check Obelisk.Junction.P_sq

/--
info: 'Obelisk.Junction.U_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.U_pow

/--
info: Obelisk.Junction.U_pow (n : ℕ) : Obelisk.Junction.U ^ n = Obelisk.Junction.P ^ (n / 2) * Obelisk.Junction.U ^ (n % 2)
-/
#guard_msgs in
#check Obelisk.Junction.U_pow

/--
info: 'Obelisk.Junction.transfer_sq_forced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.transfer_sq_forced

/--
info: Obelisk.Junction.transfer_sq_forced (V : Matrix (Fin 4) (Fin 4) ℂ)
  (hP : V * Obelisk.Junction.P = Obelisk.Junction.P * V) (hA : V * Obelisk.Junction.PA = -(Obelisk.Junction.PA * V))
  (hT : Obelisk.Junction.M * V.map (⇑(starRingEnd ℂ) : ℂ → ℂ) = V * Obelisk.Junction.M) (hV : V.conjTranspose * V = 1) :
  V * V = Obelisk.Junction.P
-/
#guard_msgs in
#check Obelisk.Junction.transfer_sq_forced
