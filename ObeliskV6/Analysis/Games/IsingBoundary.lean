import Mathlib

/-!
# Games — a quadratic auxiliary boundary leaves a pairwise Ising law, and every pairing arises

Mathlib. Agents' answers `σ ∈ {±1}ⁿ` couple to a real auxiliary field `b ∈ ℝᵏ` (the boundary they
share) with weight `exp(−½ bᵀC⁻¹b + bᵀWσ + hᵀσ)`, `C⁻¹` symmetric.

**Integrating the boundary out.**
* `complete_square`: `E(b + CWσ, σ) = −½ bᵀC⁻¹b + ½ σᵀ(WᵀCW)σ + hᵀσ`.
* `integrate_out`: `∫ exp E(b, σ) db = exp(½ σᵀJσ + hᵀσ) · ∫ exp(−½ bᵀC⁻¹b) db`, `J = WᵀCW`: the
  marginal on the answers is the pairwise Ising law with couplings `J` and fields `h`, the factor
  not depending on `σ`. No interaction of order above two appears.

**Every pairing arises.** For a symmetric `J`:
* `diag_invisible`: on answers `±1`, `σᵀDσ = tr D` for a diagonal `D`, so a diagonal shift does not
  change the Ising law;
* `shift_posDef`: `J + λI` is positive definite for `λ = 1 + Σᵢⱼ |Jᵢⱼ|`;
* `every_pairing`: so with `C = J + λI` (invertible) and `W = I`, `WᵀCW = J + λI` has the
  off-diagonal part of `J`: every pairwise Ising law is the marginal of a positive quadratic
  boundary.

The relation of `ObeliskV6.Bridges.Games.SharedParity` is not of this kind: its only interaction has
order `n`, and `ObeliskV6.Analysis.Games.ParityFit.best_fit` shows every model of lower order,
pairwise Ising included, fits it no better than the uniform law.
-/

namespace ObeliskV6.Analysis.Games.IsingBoundary

open Matrix MeasureTheory

set_option linter.unusedSectionVars false

variable {k n : Type*} [Fintype k] [Fintype n] [DecidableEq k] [DecidableEq n]

/-- The boundary weight's exponent. -/
noncomputable def E (Ci : Matrix k k ℝ) (W : Matrix k n ℝ) (h : n → ℝ) (b : k → ℝ) (σ : n → ℝ) : ℝ :=
  -(1 / 2) * (b ⬝ᵥ (Ci *ᵥ b)) + b ⬝ᵥ (W *ᵥ σ) + h ⬝ᵥ σ

/-- **Completing the square.** -/
theorem complete_square (C Ci : Matrix k k ℝ) (hCi : Ciᵀ = Ci) (hinv : Ci * C = 1)
    (W : Matrix k n ℝ) (h : n → ℝ) (b : k → ℝ) (σ : n → ℝ) :
    E Ci W h (b + C *ᵥ (W *ᵥ σ)) σ =
      -(1 / 2) * (b ⬝ᵥ (Ci *ᵥ b)) + (1 / 2) * (σ ⬝ᵥ ((Wᵀ * C * W) *ᵥ σ)) + h ⬝ᵥ σ := by
  set m := C *ᵥ (W *ᵥ σ)
  have hCim : Ci *ᵥ m = W *ᵥ σ := by
    simp only [m, mulVec_mulVec, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  have hsym : m ⬝ᵥ (Ci *ᵥ b) = b ⬝ᵥ (W *ᵥ σ) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hCi, hCim, dotProduct_comm]
  have hJ : σ ⬝ᵥ ((Wᵀ * C * W) *ᵥ σ) = m ⬝ᵥ (W *ᵥ σ) := by
    simp only [m, ← mulVec_mulVec, Matrix.mul_assoc]
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  unfold E
  rw [hJ, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hCim, hsym,
    add_dotProduct]
  ring_nf

/-- **Integrating the boundary out leaves a pairwise Ising weight.** -/
theorem integrate_out (C Ci : Matrix k k ℝ) (hCi : Ciᵀ = Ci) (hinv : Ci * C = 1)
    (W : Matrix k n ℝ) (h : n → ℝ) (σ : n → ℝ) :
    ∫ b, Real.exp (E Ci W h b σ) =
      Real.exp ((1 / 2) * (σ ⬝ᵥ ((Wᵀ * C * W) *ᵥ σ)) + h ⬝ᵥ σ) *
        ∫ b, Real.exp (-(1 / 2) * (b ⬝ᵥ (Ci *ᵥ b))) := by
  rw [← integral_add_right_eq_self (fun b => Real.exp (E Ci W h b σ)) (C *ᵥ (W *ᵥ σ))]
  simp only [complete_square C Ci hCi hinv W h]
  rw [← integral_const_mul]
  congr 1
  funext b
  rw [← Real.exp_add]
  ring_nf

/-! ## Every pairing arises -/

/-- On answers `±1` a diagonal matrix contributes only its trace. -/
theorem diag_invisible (d : n → ℝ) (σ : n → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    σ ⬝ᵥ (diagonal d *ᵥ σ) = ∑ i, d i := by
  simp only [mulVec_diagonal, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hσ i with h | h <;> rw [h] <;> ring

theorem quad_bound (J : Matrix n n ℝ) (x : n → ℝ) :
    -(∑ i, ∑ j, |J i j|) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (J *ᵥ x) := by
  have hx : ∀ i j, |x i * x j| ≤ x ⬝ᵥ x := by
    intro i j
    have hi : x i ^ 2 ≤ x ⬝ᵥ x := by
      simp only [dotProduct]
      exact Finset.single_le_sum (f := fun i => x i * x i) (fun i _ => mul_self_nonneg _)
        (Finset.mem_univ i) |>.trans_eq' (by ring)
    have hj : x j ^ 2 ≤ x ⬝ᵥ x := by
      simp only [dotProduct]
      exact Finset.single_le_sum (f := fun i => x i * x i) (fun i _ => mul_self_nonneg _)
        (Finset.mem_univ j) |>.trans_eq' (by ring)
    rw [abs_mul]
    nlinarith [abs_nonneg (x i), abs_nonneg (x j), sq_abs (x i), sq_abs (x j),
      sq_nonneg (|x i| - |x j|)]
  have key : x ⬝ᵥ (J *ᵥ x) = ∑ i, ∑ j, x i * (J i j * x j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [key, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h2 : |x i * (J i j * x j)| ≤ |J i j| * (x ⬝ᵥ x) := by
    rw [show x i * (J i j * x j) = J i j * (x i * x j) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left (hx i j) (abs_nonneg _)
  have h3 := neg_abs_le (x i * (J i j * x j))
  linarith

/-- **A large enough diagonal shift makes any symmetric pairing positive definite.** -/
theorem shift_posDef (J : Matrix n n ℝ) (hJ : J.IsHermitian) :
    (J + (1 + ∑ i, ∑ j, |J i j|) • (1 : Matrix n n ℝ)).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · simp only [IsHermitian, conjTranspose_add, hJ.eq, conjTranspose_smul, conjTranspose_one,
      star_trivial]
  · simp only [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    have hq := quad_bound J x
    have hpos : 0 < x ⬝ᵥ x := by
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
        by_contra hc; push Not at hc; exact hx (funext hc)
      simp only [dotProduct]
      exact lt_of_lt_of_le (mul_self_pos.mpr hi)
        (Finset.single_le_sum (f := fun i => x i * x i) (fun i _ => mul_self_nonneg _)
          (Finset.mem_univ i))
    nlinarith

/-- **Every pairwise Ising law is the marginal of a positive quadratic boundary.** With
`C = J + λI` and `W = I`, `WᵀCW = J + λI`, which on answers `±1` is `J` plus a constant. -/
theorem every_pairing (J : Matrix n n ℝ) (hJ : J.IsHermitian) :
    ∃ C : Matrix n n ℝ, C.PosDef ∧ ∃ c : ℝ, ∀ σ : n → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) →
      σ ⬝ᵥ (((1 : Matrix n n ℝ)ᵀ * C * 1) *ᵥ σ) = σ ⬝ᵥ (J *ᵥ σ) + c := by
  refine ⟨_, shift_posDef J hJ, (1 + ∑ i, ∑ j, |J i j|) * Fintype.card n, fun σ hσ => ?_⟩
  have := diag_invisible (fun _ => (1 + ∑ i, ∑ j, |J i j|)) σ hσ
  rw [show (1 + ∑ i, ∑ j, |J i j|) • (1 : Matrix n n ℝ) =
      diagonal (fun _ => (1 + ∑ i, ∑ j, |J i j|)) by
    ext i j; by_cases h : i = j <;> simp [h, diagonal]]
  simp only [transpose_one, Matrix.one_mul, Matrix.mul_one, add_mulVec, dotProduct_add, this,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end ObeliskV6.Analysis.Games.IsingBoundary
