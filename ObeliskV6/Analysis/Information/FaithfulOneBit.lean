import Mathlib
import ObeliskV6.Analysis.Information.OneBitClifford

/-!
# One bit on any faithful state of a sector forces the compression `PVP = 0`

Mathlib. Item 70 for general faithful states, in collision form. The next port is `V = 2Q − 1`
with Lüders map `N(ρ) = QρQ + (1 − Q)ρ(1 − Q)`. A state is given in Gram form `ρ = BᵀB` (every
positive semidefinite matrix is one).

* `collision_split_V`: **`tr N(ρ)² = ½ tr ρ² + ½ tr (VρVρ)`**, for any `ρ` and any projection `Q`.
* `gram_term`: for `ρ = BᵀB`, `tr (VρVρ) = tr ((BVBᵀ)²) ≥ 0`. So `tr N(ρ)² ≥ ½ tr ρ²`: at most one
  bit of collision entropy is gained, on every state.
* `one_bit_faithful`: let `ρ = BᵀB` live on the sector (`BP = B`) and be faithful on it
  (`P = BᵀC` for some `C`: the sector is spanned by `ρ`'s support). Then
  **`tr N(ρ)² = ½ tr ρ²` exactly when `PVP = 0`.**
With `OneBitClifford.anticomm_of_sectors` and `SeedClifford`, one bit on any faithful state of
each sector forces the Clifford relations, and the maximally mixed state is no longer needed. The
von Neumann form, where `ΔS = H(B) − I(R; B)` is exactly one bit, is still open; one direction
follows from `RenyiFactor` (`PVP = 0` makes every moment of `N(ρ)` that of `½I₂ ⊗ ρ`).
-/

namespace ObeliskV6.Analysis.Information.FaithfulOneBit

open Matrix ObeliskV6.Analysis.Information.OneBitClifford

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **`tr N(ρ)² = ½ tr ρ² + ½ tr (VρVρ)`** with `V = 2Q − 1`. -/
theorem collision_split_V {Q ρ : Matrix d d ℝ} (hQ : Q * Q = Q) :
    (luders Q ρ * luders Q ρ).trace =
      (1 / 2 : ℝ) * (ρ * ρ).trace +
        (1 / 2 : ℝ) * (((2 : ℝ) • Q - 1) * ρ * ((2 : ℝ) • Q - 1) * ρ).trace := by
  have hQ' : (1 - Q) * (1 - Q) = 1 - Q := by rw [sub_mul, mul_sub, mul_sub, hQ]; simp
  have c0 : Q * (1 - Q) = 0 := by rw [mul_sub, hQ, mul_one, sub_self]
  have c1 : (1 - Q) * Q = 0 := by rw [sub_mul, hQ, one_mul, sub_self]
  -- tr(QρQ QρQ) = tr(QρQρ), and cross terms vanish
  have a1 : (Q * ρ * Q * (Q * ρ * Q)).trace = (Q * ρ * Q * ρ).trace := by
    rw [show Q * ρ * Q * (Q * ρ * Q) = Q * (ρ * (Q * Q) * ρ * Q) by simp only [Matrix.mul_assoc],
      hQ, Matrix.trace_mul_comm, show ρ * Q * ρ * Q * Q = ρ * Q * ρ * (Q * Q) by
        simp only [Matrix.mul_assoc], hQ, show ρ * Q * ρ * Q = ρ * (Q * ρ * Q) by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  have a2 : ((1 - Q) * ρ * (1 - Q) * ((1 - Q) * ρ * (1 - Q))).trace =
      ((1 - Q) * ρ * (1 - Q) * ρ).trace := by
    rw [show (1 - Q) * ρ * (1 - Q) * ((1 - Q) * ρ * (1 - Q)) =
        (1 - Q) * (ρ * ((1 - Q) * (1 - Q)) * ρ * (1 - Q)) by simp only [Matrix.mul_assoc],
      hQ', Matrix.trace_mul_comm, show ρ * (1 - Q) * ρ * (1 - Q) * (1 - Q) =
        ρ * (1 - Q) * ρ * ((1 - Q) * (1 - Q)) by simp only [Matrix.mul_assoc], hQ',
      show ρ * (1 - Q) * ρ * (1 - Q) = ρ * ((1 - Q) * ρ * (1 - Q)) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
  have x1 : (Q * ρ * Q * ((1 - Q) * ρ * (1 - Q))).trace = 0 := by
    rw [show Q * ρ * Q * ((1 - Q) * ρ * (1 - Q)) = Q * ρ * (Q * (1 - Q)) * ρ * (1 - Q) by
      simp only [Matrix.mul_assoc], c0]; simp
  have x2 : ((1 - Q) * ρ * (1 - Q) * (Q * ρ * Q)).trace = 0 := by
    rw [show (1 - Q) * ρ * (1 - Q) * (Q * ρ * Q) = (1 - Q) * ρ * ((1 - Q) * Q) * ρ * Q by
      simp only [Matrix.mul_assoc], c1]; simp
  unfold luders
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_add, a1, a2, x1, x2]
  -- expand both sides in Q
  simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc, mul_smul_comm,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_add]
  have t1 : (ρ * Q * ρ).trace = (Q * ρ * ρ).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  have t2 : (ρ * ρ * Q).trace = (Q * ρ * ρ).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  have t3 : (Q * ρ * ρ).trace = (Q * (ρ * ρ)).trace := by rw [Matrix.mul_assoc]
  simp only [Matrix.mul_assoc] at t1 t2 t3 ⊢
  rw [t1, t2]
  ring

/-- **For `ρ = BᵀB`, `tr (VρVρ) = tr ((BVBᵀ)²)`.** -/
theorem gram_term (B V : Matrix d d ℝ) :
    (V * (Bᵀ * B) * V * (Bᵀ * B)).trace = ((B * V * Bᵀ) * (B * V * Bᵀ)).trace := by
  rw [show V * (Bᵀ * B) * V * (Bᵀ * B) = (V * Bᵀ * B * V * Bᵀ) * B by
    simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- **At most one bit on every state:** `tr N(ρ)² ≥ ½ tr ρ²` for `ρ = BᵀB` and symmetric `Q`. -/
theorem collision_ge {Q B : Matrix d d ℝ} (hQ : Q * Q = Q) (hQs : Qᵀ = Q) :
    (1 / 2 : ℝ) * ((Bᵀ * B) * (Bᵀ * B)).trace ≤ (luders Q (Bᵀ * B) * luders Q (Bᵀ * B)).trace := by
  rw [collision_split_V hQ, gram_term]
  have hs : (B * ((2 : ℝ) • Q - 1) * Bᵀ)ᵀ = B * ((2 : ℝ) • Q - 1) * Bᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_sub, Matrix.transpose_smul, hQs, Matrix.transpose_one, Matrix.mul_assoc]
  have := trace_sq_nonneg hs
  linarith

/-- **One bit on a faithful state exactly when `PVP = 0`.** -/
theorem one_bit_faithful {P Q B C : Matrix d d ℝ} (hQ : Q * Q = Q) (hQs : Qᵀ = Q)
    (hBP : B * P = B) (hfaith : P = Bᵀ * C) (hPs : Pᵀ = P) :
    (luders Q (Bᵀ * B) * luders Q (Bᵀ * B)).trace = (1 / 2 : ℝ) * ((Bᵀ * B) * (Bᵀ * B)).trace ↔
      P * ((2 : ℝ) • Q - 1) * P = 0 := by
  set V := (2 : ℝ) • Q - 1 with hV
  have hs : (B * V * Bᵀ)ᵀ = B * V * Bᵀ := by
    rw [hV, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_sub, Matrix.transpose_smul, hQs, Matrix.transpose_one, Matrix.mul_assoc]
  rw [collision_split_V hQ, gram_term, ← hV]
  constructor
  · intro h
    have h0 : ((B * V * Bᵀ) * (B * V * Bᵀ)).trace = 0 := by linarith
    have hz := (trace_sq_eq_zero hs).mp h0
    -- P V P = Cᵀ (B V Bᵀ) C = 0
    have hPt : P = Cᵀ * B := by rw [← hPs, hfaith, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc P * V * P = Cᵀ * (B * V * Bᵀ) * C := by
            rw [show P * V * P = P * V * Pᵀ by rw [hPs]]
            conv_lhs => rw [hPt]
            rw [hPs, hfaith]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hz]; simp
  · intro h
    -- B V Bᵀ = B P V P Bᵀ = 0
    have hBt : P * Bᵀ = Bᵀ := by
      rw [← hPs, ← Matrix.transpose_mul, hBP]
    have : B * V * Bᵀ = 0 := by
      rw [show B * V * Bᵀ = B * P * V * (P * Bᵀ) by rw [hBP, hBt],
        show B * P * V * (P * Bᵀ) = B * (P * V * P) * Bᵀ by simp only [Matrix.mul_assoc], h]
      simp
    rw [this]; simp

end ObeliskV6.Analysis.Information.FaithfulOneBit
