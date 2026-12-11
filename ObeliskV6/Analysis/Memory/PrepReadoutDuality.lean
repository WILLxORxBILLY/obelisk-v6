import Mathlib

/-!
# Exchanging preparations and readouts

Mathlib, over `ℝ`. Branch-gaps item 80, the duality. A classical model on `m` states has a
stationary law `π` (every entry positive), centred preparation coordinates `W` (`k × m`, one row per
preparation pair, the pair prepared as `π ± λ W_i`), binary responses `Q` (`m × ℓ`, entries in
`[−1, 1]`, centred: `π Q = 0`), and row-stochastic gates `T_g` with `π T_g = π`. Every gate here is
stochastic; nothing is assumed about divisibility.

With `Π = diag π`, the dual model is `W* = Qᵀ Π / λ`, `Q* = λ Π⁻¹ Wᵀ`, `T* = Π⁻¹ Tᵀ Π` (the time
reversal of the chain).

**Proved.**
* `dualT_stochastic`: `T*` is nonnegative, row-stochastic and has `π` stationary.
* `dualW_admissible`, `dualQ_admissible`: `W*` is centred and `π ± λ W*_c` is nonnegative; `Q*` has
  entries in `[−1, 1]` and is centred. So the dual is again an admissible model on the same `m` states,
  with the roles of preparation pairs and probes exchanged.
* `dual_word`: for every word, `W* T*_{g₁} ⋯ T*_{gₙ} Q* = (W T_{gₙ} ⋯ T_{g₁} Q)ᵀ`: the dual's table is
  the transpose of the original's on the reversed word.
* `dualT_dualT`, `dualW_dualQ`, `dualQ_dualW`: applying the construction twice gives back the model.
-/

namespace ObeliskV6.Analysis.Memory.PrepReadoutDuality

open Matrix

variable {m k l : Type*} [Fintype m] [DecidableEq m]

noncomputable section

variable (π : m → ℝ)

/-- `Π = diag π`. -/
def D : Matrix m m ℝ := diagonal π
/-- `Π⁻¹`. -/
def Di : Matrix m m ℝ := diagonal fun j => (π j)⁻¹

theorem Di_D (hπ : ∀ j, π j ≠ 0) : Di π * D π = 1 := by
  rw [Di, D, diagonal_mul_diagonal]
  simp [inv_mul_cancel₀ (hπ _)]

theorem D_Di (hπ : ∀ j, π j ≠ 0) : D π * Di π = 1 := by
  rw [Di, D, diagonal_mul_diagonal]
  simp [mul_inv_cancel₀ (hπ _)]

/-- The time reversal `T* = Π⁻¹ Tᵀ Π`. -/
def dualT (T : Matrix m m ℝ) : Matrix m m ℝ := Di π * Tᵀ * D π

/-- `W* = Qᵀ Π / λ`. -/
def dualW (lam : ℝ) (Q : Matrix m l ℝ) : Matrix l m ℝ := lam⁻¹ • (Qᵀ * D π)

/-- `Q* = λ Π⁻¹ Wᵀ`. -/
def dualQ (lam : ℝ) (W : Matrix k m ℝ) : Matrix m k ℝ := lam • (Di π * Wᵀ)

theorem dualT_apply (T : Matrix m m ℝ) (i j : m) : dualT π T i j = (π i)⁻¹ * T j i * π j := by
  simp [dualT, Di, D, mul_diagonal, diagonal_mul]

theorem dualW_apply (lam : ℝ) (Q : Matrix m l ℝ) (c : l) (j : m) :
    dualW π lam Q c j = lam⁻¹ * (Q j c * π j) := by
  simp [dualW, D, mul_diagonal]

theorem dualQ_apply (lam : ℝ) (W : Matrix k m ℝ) (j : m) (i : k) :
    dualQ π lam W j i = lam * ((π j)⁻¹ * W i j) := by
  simp [dualQ, Di, diagonal_mul]

/-- **The time reversal is a stationary stochastic gate.** -/
theorem dualT_stochastic (hπ : ∀ j, 0 < π j) (T : Matrix m m ℝ) (hT : ∀ i j, 0 ≤ T i j)
    (hT1 : ∀ i, ∑ j, T i j = 1) (hstat : ∀ j, ∑ i, π i * T i j = π j) :
    (∀ i j, 0 ≤ dualT π T i j) ∧ (∀ i, ∑ j, dualT π T i j = 1) ∧
      (∀ j, ∑ i, π i * dualT π T i j = π j) := by
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · rw [dualT_apply]; have := hπ i; have := hπ j; have := hT j i; positivity
  · simp only [dualT_apply]
    have : ∑ j, (π i)⁻¹ * T j i * π j = (π i)⁻¹ * ∑ j, π j * T j i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hstat, inv_mul_cancel₀ (hπ i).ne']
  · simp only [dualT_apply]
    have : ∑ i, π i * ((π i)⁻¹ * T j i * π j) = π j * ∑ i, T j i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by field_simp [(hπ i).ne']
    rw [this, hT1, mul_one]

/-- **The dual preparations are admissible:** centred, and `π ± λ W*` is nonnegative. -/
theorem dualW_admissible (hπ : ∀ j, 0 < π j) (lam : ℝ) (hlam : 0 < lam) (Q : Matrix m l ℝ)
    (hQ : ∀ j c, |Q j c| ≤ 1) (hQc : ∀ c, ∑ j, π j * Q j c = 0) :
    (∀ c, ∑ j, dualW π lam Q c j = 0) ∧
      (∀ c j, 0 ≤ π j + lam * dualW π lam Q c j ∧ 0 ≤ π j - lam * dualW π lam Q c j) := by
  refine ⟨fun c => ?_, fun c j => ?_⟩
  · simp only [dualW_apply, ← Finset.mul_sum]
    rw [show ∑ j, Q j c * π j = ∑ j, π j * Q j c from Finset.sum_congr rfl fun _ _ => mul_comm _ _,
      hQc, mul_zero]
  · rw [dualW_apply, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
    have h := abs_le.1 (hQ j c); have := hπ j
    constructor <;> nlinarith

/-- **The dual responses are admissible:** entries in `[−1, 1]`, and centred. -/
theorem dualQ_admissible (hπ : ∀ j, 0 < π j) (lam : ℝ) (hlam : 0 < lam) (W : Matrix k m ℝ)
    [Fintype k] (hW : ∀ i j, 0 ≤ π j + lam * W i j ∧ 0 ≤ π j - lam * W i j)
    (hWc : ∀ i, ∑ j, W i j = 0) :
    (∀ j i, |dualQ π lam W j i| ≤ 1) ∧ (∀ i, ∑ j, π j * dualQ π lam W j i = 0) := by
  refine ⟨fun j i => ?_, fun i => ?_⟩
  · rw [dualQ_apply, abs_le]
    have hp := hπ j
    have e : lam * ((π j)⁻¹ * W i j) = (lam * W i j) / π j := by field_simp
    rw [e]
    obtain ⟨h1, h2⟩ := hW i j
    constructor
    · rw [le_div_iff₀ hp]; linarith
    · rw [div_le_iff₀ hp]; linarith
  · have : ∀ j, π j * dualQ π lam W j i = lam * W i j := fun j => by
      rw [dualQ_apply]; field_simp [(hπ j).ne']
    simp only [this, ← Finset.mul_sum, hWc, mul_zero]

/-- The product of the time reversals is the time reversal of the reversed product. -/
theorem prod_dualT (hπ : ∀ j, π j ≠ 0) (Ts : List (Matrix m m ℝ)) :
    (Ts.map (dualT π)).prod = Di π * (Ts.reverse.prod)ᵀ * D π := by
  induction Ts with
  | nil => simp [Di_D π hπ]
  | cons T Ts ih =>
    rw [List.map_cons, List.prod_cons, ih, List.reverse_cons, List.prod_append, List.prod_singleton,
      transpose_mul, dualT]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (D π) (Di π), D_Di π hπ, Matrix.one_mul]

/-- **The dual table is the transpose on the reversed word.** -/
theorem dual_word (hπ : ∀ j, π j ≠ 0) (lam : ℝ) (hlam : lam ≠ 0) [Fintype k] [Fintype l]
    (W : Matrix k m ℝ) (Q : Matrix m l ℝ) (Ts : List (Matrix m m ℝ)) :
    dualW π lam Q * (Ts.map (dualT π)).prod * dualQ π lam W = (W * Ts.reverse.prod * Q)ᵀ := by
  rw [prod_dualT π hπ, dualW, dualQ, transpose_mul, transpose_mul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (D π) (Di π), D_Di π hπ, Matrix.one_mul,
    ← Matrix.mul_assoc (D π) (Di π), D_Di π hπ, Matrix.one_mul, mul_inv_cancel₀ hlam, one_smul]

omit [Fintype m] in
theorem D_transpose : (D π)ᵀ = D π := diagonal_transpose _
omit [Fintype m] in
theorem Di_transpose : (Di π)ᵀ = Di π := diagonal_transpose _

/-- **Twice is the identity** on gates. -/
theorem dualT_dualT (hπ : ∀ j, π j ≠ 0) (T : Matrix m m ℝ) : dualT π (dualT π T) = T := by
  simp only [dualT, transpose_mul, transpose_transpose, D_transpose, Di_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Di π) (D π), Di_D π hπ, Matrix.one_mul, Matrix.mul_one]

/-- Twice is the identity on preparations. -/
theorem dualW_dualQ (hπ : ∀ j, π j ≠ 0) (lam : ℝ) (hlam : lam ≠ 0) [Fintype k] (W : Matrix k m ℝ) :
    dualW π lam (dualQ π lam W) = W := by
  simp only [dualW, dualQ, transpose_smul, transpose_mul, transpose_transpose, Di_transpose,
    Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hlam, one_smul, Matrix.mul_assoc, Di_D π hπ,
    Matrix.mul_one]

/-- Twice is the identity on responses. -/
theorem dualQ_dualW (hπ : ∀ j, π j ≠ 0) (lam : ℝ) (hlam : lam ≠ 0) [Fintype l] (Q : Matrix m l ℝ) :
    dualQ π lam (dualW π lam Q) = Q := by
  simp only [dualW, dualQ, transpose_smul, transpose_mul, transpose_transpose, D_transpose,
    Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hlam, one_smul, ← Matrix.mul_assoc, Di_D π hπ,
    Matrix.one_mul]

end

end ObeliskV6.Analysis.Memory.PrepReadoutDuality
