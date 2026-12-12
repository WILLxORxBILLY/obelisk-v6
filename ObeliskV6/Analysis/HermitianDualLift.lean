import ObeliskV6.Analysis.HermitianHilbert

/-!
# The phase invisible to Hermitian forms and the alternating pair that carries it

A reading of `HermitianHilbert.HForm`. Allow complex two-port amplitude maps with determinant
of modulus one. This enlarges the determinant-one transports. Read a second observable by
transporting both factors of an alternating pair and comparing its amplitude to a reference.

The invisible transformations of the Hermitian action are exactly scalar phases. The map
`C U = det(U)⁻¹ U` respects products and is an involution on invertible matrices. It preserves
the Hermitian action and inverts the alternating amplitude. The pair is forced up to scale
by invariance under all determinant-one transports. Identifying this phase with an electric
field would require additional dynamics and a coherent phase comparison.
-/

namespace ObeliskV6.Analysis.HermitianDualLift

open ObeliskV6.Analysis.HermitianHilbert
open scoped Matrix
noncomputable section
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

/-- Division by the determinant. Lean's total inverse gives zero on singular
matrices. Only the invertible locus is used for the involution. -/
def C (U : Mat) : Mat := U.det⁻¹ • U

theorem det_C (U : Mat) : (C U).det = U.det⁻¹ := by
  rw [C, Matrix.det_smul, Fintype.card_fin, sq, mul_assoc]
  by_cases h : U.det = 0
  · simp [h]
  · rw [inv_mul_cancel₀ h, mul_one]

theorem involution (U : Mat) (h : U.det ≠ 0) : C (C U) = U := by
  rw [C, det_C, inv_inv, C, smul_smul, mul_inv_cancel₀ h, one_smul]

theorem multiplicative (U V : Mat) : C (U * V) = C U * C V := by
  rw [C, Matrix.det_mul, mul_inv, C, C, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem fixed_of_det_one (U : Mat) (h : U.det = 1) : C U = U := by
  simp [C, h]

/-- The two sandwich actions agree for every H, in particular for Hermitian H. -/
theorem same_action (U H : Mat) (h : ‖U.det‖ = 1) :
    C U * H * (C U)ᴴ = U * H * Uᴴ := by
  have hphase : U.det⁻¹ * star (U.det⁻¹) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', norm_inv, h]
    simp
  rw [C, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hphase, one_smul]

/-- Antisymmetric two-copy amplitude, represented by its coefficient matrix. -/
def pair : Mat := !![0, 1; -1, 0]

/-- Applying U to each copy acts by transpose on the second coefficient index. -/
theorem pair_action (U : Mat) : U * pair * Uᵀ = U.det • pair := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pair, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

theorem dual_pair_action (U : Mat) : C U * pair * (C U)ᵀ = U.det⁻¹ • pair := by
  rw [pair_action, det_C]


theorem act_C (U : Mat) (Q : HForm) (h : ‖U.det‖ = 1) :
    HForm.act (C U) Q = HForm.act U Q := by
  unfold HForm.act
  rw [same_action U Q.toMat h]

theorem act_det (U : Mat) (Q : HForm) (h : ‖U.det‖ = 1) :
    (HForm.act U Q).det = Q.det := by
  have he : U.det * star U.det = 1 := by
    rw [Complex.star_def, Complex.mul_conj', h]
    simp
  apply Complex.ofReal_injective
  rw [← HForm.toMat_det, HForm.toMat_act, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_conjTranspose, mul_right_comm, he, one_mul, HForm.toMat_det]

/-- A single nonzero alternating amplitude, up to scale, survives every determinant-one link. -/
theorem invariant_pair_iff (P : Mat) :
    (∀ U : Mat, U.det = 1 → U * P * Uᵀ = P) ↔ ∃ z : ℂ, P = z • pair := by
  constructor
  · intro h
    have h₁ := h !![1, 1; 0, 1] (by simp [Matrix.det_fin_two])
    have h₂ := h !![1, 0; 1, 1] (by simp [Matrix.det_fin_two])
    have a := congrArg (fun M : Mat => M 1 0) h₂
    have b := congrArg (fun M : Mat => M 0 1) h₁
    have c := congrArg (fun M : Mat => M 0 0) h₁
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at a b c
    have hc : P 1 0 = - P 0 1 := by linear_combination c - b
    refine ⟨P 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pair, a, b, hc]
  · rintro ⟨z, rfl⟩ U hU
    rw [Matrix.mul_smul, Matrix.smul_mul, pair_action, hU, one_smul]

/-- Exact kernel of the action on the full four-component record. -/
theorem kernel_iff (U : Mat) :
    (∀ Q : HForm, HForm.act U Q = Q) ↔ ∃ z : ℂ, ‖z‖ = 1 ∧ U = z • (1 : Mat) := by
  constructor
  · intro h
    have hq (Q : HForm) : U * Q.toMat * Uᴴ = Q.toMat := by
      rw [← HForm.toMat_act, h]
    have hu : U * Uᴴ = 1 := by
      have hi : HForm.toMat ⟨1,0,0,0⟩ = (1 : Mat) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [HForm.toMat]
      simpa only [hi, mul_one] using hq ⟨1,0,0,0⟩
    have comm (Q : HForm) : U * Q.toMat = Q.toMat * U := by
      have hc := congrArg (fun M : Mat => M * U) (hq Q)
      simpa only [Matrix.mul_assoc, mul_eq_one_comm.mp hu, Matrix.mul_one] using hc
    have a := congrArg (fun M : Mat => M 0 1) (comm HForm.J_form)
    have b := congrArg (fun M : Mat => M 1 0) (comm HForm.J_form)
    have c := congrArg (fun M : Mat => M 0 1) (comm HForm.X_form)
    simp [HForm.J_form, HForm.X_form, HForm.toMat, Matrix.mul_apply, Fin.sum_univ_two] at a b c
    have h₁ : U 0 1 = 0 := by linear_combination -a / 2
    have h₂ : U 1 0 = 0 := by linear_combination b / 2
    refine ⟨U 0 0, ?_, ?_⟩
    · have he := congrArg (fun M : Mat => M 0 0) hu
      simp [Matrix.mul_apply, Fin.sum_univ_two, h₁, Complex.mul_conj'] at he
      rcases he with he | he
      · exact he
      · have hr := congrArg Complex.re he
        simp only [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at hr
        linarith [norm_nonneg (U 0 0)]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [h₁, h₂, c]
  · rintro ⟨z,hz,rfl⟩ Q
    have he : z * star z = 1 := by
      rw [Complex.star_def, Complex.mul_conj', hz]
      simp
    unfold HForm.act
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, he, one_smul,
      HForm.ofMat_toMat]

end
end ObeliskV6.Analysis.HermitianDualLift
