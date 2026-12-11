import Mathlib
import ObeliskV6.Analysis.Information.UnreadEntropy

/-!
# One threshold on the square cycle's score certifies one bit at both opposite pairs at once

Mathlib. Branch-gaps item 94 at `n = 4`, the square cycle (`Forms.SignedCycle.square_sos`,
Tsirelson's case). Ports are real symmetric involutions `U₀, …, U₃` (indexed from `0`; the
opposite pairs are `(0, 2)` and `(1, 3)`); a state is `ρ = BᵀB` with
`tr ρ = 1`, and `⟨X⟩ = tr(BXBᵀ)`. The signed score is
`S = ½⟨A₀₁ + A₁₂ + A₂₃ − A₀₃⟩` with `Aᵢⱼ = UᵢUⱼ + UⱼUᵢ`; its quantum maximum is `2√2 = 4 cos(π/4)`,
and `D = 2√2 − S` is the score deficit. The correlation of an opposite pair is `r₀₂ = ½⟨A₀₂⟩`
(`r₁₃` likewise; `|r| ≤ 1` is taken as a hypothesis).

* `anticomm_cs`: `⟨XY + YX⟩ ≤ 2 √(⟨X²⟩⟨Y²⟩)` for symmetric `X`, `Y` (Cauchy–Schwarz for the
  Frobenius pairing of `BX` and `BY`).
* `score_le`: grouping `S = ½⟨{U₁, U₀ + U₂}⟩ + ½⟨{U₃, U₂ − U₀}⟩` gives
  `S ≤ √(2 + 2r₀₂) + √(2 − 2r₀₂)` (`score_le_02`); grouping at `U₂` and `U₀` gives the same in `r₁₃`
  (`score_le_13`).
* `sqrt_pair_le`: `√(1 + r) + √(1 − r) ≤ 2 − r²/4` for `|r| ≤ 1`.
* `pair_certified`: **`r₀₂² ≤ 2√2 · D` and `r₁₃² ≤ 2√2 · D`**, from one deficit, with no union
  factor. `bit_certified`: with `UnreadEntropy.vn_deficit_le`, the unread readout of each opposite pair (eigenvalues
  `(1 ± r)/2`) falls short of one bit of von Neumann entropy by at most `2√2 · D = nD/(2 cos(π/n))`.

General even `n` (through the bound `n cos(π/n)`, which `Forms.SignedCycle` cites) and the Gibbs
noise rates are still open.
-/

namespace ObeliskV6.Analysis.Information.CycleBit

open Matrix Real

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- `⟨X⟩ = tr(B X Bᵀ)`. -/
def ev (B X : Matrix d d ℝ) : ℝ := (B * X * Bᵀ).trace

theorem ev_add (B X Y : Matrix d d ℝ) : ev B (X + Y) = ev B X + ev B Y := by
  simp [ev, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]

theorem ev_sub (B X Y : Matrix d d ℝ) : ev B (X - Y) = ev B X - ev B Y := by
  simp [ev, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]

theorem ev_smul (B X : Matrix d d ℝ) (c : ℝ) : ev B (c • X) = c * ev B X := by
  simp [ev, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul]

/-- `tr(BXYBᵀ)` is the Frobenius pairing of `BX` and `BY`, for symmetric `Y`. -/
theorem ev_mul_eq {B X Y : Matrix d d ℝ} (hY : Yᵀ = Y) :
    ev B (X * Y) = ∑ p : d × d, (B * X) p.1 p.2 * (B * Y) p.1 p.2 := by
  unfold ev
  rw [show B * (X * Y) * Bᵀ = (B * X) * (B * Y)ᵀ by
    rw [Matrix.transpose_mul, hY]; simp only [Matrix.mul_assoc]]
  rw [Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]

/-- **`⟨XY + YX⟩ ≤ 2 √(⟨X²⟩⟨Y²⟩)`** for symmetric `X`, `Y`. -/
theorem anticomm_cs {B X Y : Matrix d d ℝ} (hX : Xᵀ = X) (hY : Yᵀ = Y) :
    ev B (X * Y + Y * X) ≤ 2 * sqrt (ev B (X * X) * ev B (Y * Y)) := by
  rw [ev_add, ev_mul_eq hY, ev_mul_eq hX, ev_mul_eq hX, ev_mul_eq hY]
  set u : d × d → ℝ := fun p => (B * X) p.1 p.2
  set v : d × d → ℝ := fun p => (B * Y) p.1 p.2
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have comm : ∑ p, v p * u p = ∑ p, u p * v p := Finset.sum_congr rfl fun p _ => mul_comm _ _
  rw [comm]
  have hu : 0 ≤ ∑ p, u p * u p := Finset.sum_nonneg fun p _ => mul_self_nonneg _
  have hv : 0 ≤ ∑ p, v p * v p := Finset.sum_nonneg fun p _ => mul_self_nonneg _
  have key : ∑ p, u p * v p ≤ sqrt ((∑ p, u p * u p) * ∑ p, v p * v p) := by
    apply Real.le_sqrt_of_sq_le
    simpa [sq] using cs
  linarith

/-- `√(1 + r) + √(1 − r) ≤ 2 − r²/4` for `|r| ≤ 1`. -/
theorem sqrt_pair_le {r : ℝ} (h0 : -1 ≤ r) (h1 : r ≤ 1) :
    sqrt (1 + r) + sqrt (1 - r) ≤ 2 - r ^ 2 / 4 := by
  have ha := sq_sqrt (show 0 ≤ 1 + r by linarith)
  have hb := sq_sqrt (show 0 ≤ 1 - r by linarith)
  have ha0 := sqrt_nonneg (1 + r)
  have hb0 := sqrt_nonneg (1 - r)
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  -- (a b)² = 1 − r² ≤ (1 − r²/2)²
  have hab : sqrt (1 + r) * sqrt (1 - r) ≤ 1 - r ^ 2 / 2 := by
    have : (sqrt (1 + r) * sqrt (1 - r)) ^ 2 = 1 - r ^ 2 := by rw [mul_pow, ha, hb]; ring
    nlinarith [sq_nonneg (sqrt (1 + r) * sqrt (1 - r) - (1 - r ^ 2 / 2)),
      mul_nonneg ha0 hb0]
  nlinarith [sq_nonneg (sqrt (1 + r) + sqrt (1 - r) - (2 - r ^ 2 / 4))]

variable {B : Matrix d d ℝ} {U : Fin 4 → Matrix d d ℝ}

/-- `Aᵢⱼ`. -/
def A (U : Fin 4 → Matrix d d ℝ) (i j : Fin 4) : Matrix d d ℝ := U i * U j + U j * U i

/-- The signed score `S = ½⟨A₀₁ + A₁₂ + A₂₃ − A₀₃⟩` (ports indexed `0, …, 3`). -/
noncomputable def score (B : Matrix d d ℝ) (U : Fin 4 → Matrix d d ℝ) : ℝ :=
  (1 / 2 : ℝ) * ev B (A U 0 1 + A U 1 2 + A U 2 3 - A U 0 3)

/-- The correlation of a pair, `½⟨Aᵢⱼ⟩`. -/
noncomputable def corr (B : Matrix d d ℝ) (U : Fin 4 → Matrix d d ℝ) (i j : Fin 4) : ℝ := (1 / 2 : ℝ) * ev B (A U i j)

theorem ev_one (htr : ev B 1 = 1) : ev B 1 = 1 := htr

/-- `⟨(Uᵢ ± Uⱼ)²⟩ = 2 ± 2 rᵢⱼ`. -/
theorem sum_sq (hU : ∀ i, U i * U i = 1) (htr : ev B 1 = 1) (i j : Fin 4) (σ : ℝ) (hσ : σ * σ = 1) :
    ev B ((U i + σ • U j) * (U i + σ • U j)) = 2 + 2 * σ * corr B U i j := by
  have e : (U i + σ • U j) * (U i + σ • U j) = (1 + σ * σ) • (1 : Matrix d d ℝ) + σ • A U i j := by
    simp only [A, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hU, smul_smul]
    module
  rw [e, hσ, ev_add, ev_smul, ev_smul, htr, corr]; ring

/-- **The score is at most `√(2 + 2r₀₂) + √(2 − 2r₀₂)`.** -/
theorem score_le_02 (hU : ∀ i, U i * U i = 1) (hs : ∀ i, (U i)ᵀ = U i) (htr : ev B 1 = 1) :
    score B U ≤ sqrt (2 + 2 * corr B U 0 2) + sqrt (2 - 2 * corr B U 0 2) := by
  have hX : (U 0 + (1 : ℝ) • U 2)ᵀ = U 0 + (1 : ℝ) • U 2 := by simp [hs]
  have hX' : (U 2 + (-1 : ℝ) • U 0)ᵀ = U 2 + (-1 : ℝ) • U 0 := by simp [hs]
  have c1 := anticomm_cs (B := B) (hs 1) hX
  have c2 := anticomm_cs (B := B) (hs 3) hX'
  rw [sum_sq hU htr 0 2 1 (by norm_num), hU, htr] at c1
  rw [sum_sq hU htr 2 0 (-1) (by norm_num), hU, htr] at c2
  have corr_sym : corr B U 2 0 = corr B U 0 2 := by
    simp only [corr, A, add_comm]
  rw [corr_sym] at c2
  have split : score B U = (1 / 2 : ℝ) * ev B (U 1 * (U 0 + (1 : ℝ) • U 2) + (U 0 + (1 : ℝ) • U 2) * U 1) +
      (1 / 2 : ℝ) * ev B (U 3 * (U 2 + (-1 : ℝ) • U 0) + (U 2 + (-1 : ℝ) • U 0) * U 3) := by
    rw [← mul_add, ← ev_add]; unfold score A; congr 2; simp only [one_smul, neg_smul, one_smul]
    noncomm_ring
  rw [split]
  have e1 : 2 * sqrt (1 * (2 + 2 * 1 * corr B U 0 2)) = 2 * sqrt (2 + 2 * corr B U 0 2) := by
    congr 2; ring
  have e2 : 2 * sqrt (1 * (2 + 2 * -1 * corr B U 0 2)) = 2 * sqrt (2 - 2 * corr B U 0 2) := by
    congr 2; ring
  rw [e1] at c1; rw [e2] at c2
  linarith

/-- **The score is at most `√(2 + 2r₁₃) + √(2 − 2r₁₃)`** (grouping at `U₀` and `U₂`). -/
theorem score_le_13 (hU : ∀ i, U i * U i = 1) (hs : ∀ i, (U i)ᵀ = U i) (htr : ev B 1 = 1) :
    score B U ≤ sqrt (2 + 2 * corr B U 1 3) + sqrt (2 - 2 * corr B U 1 3) := by
  have hX : (U 1 + (1 : ℝ) • U 3)ᵀ = U 1 + (1 : ℝ) • U 3 := by simp [hs]
  have hX' : (U 1 + (-1 : ℝ) • U 3)ᵀ = U 1 + (-1 : ℝ) • U 3 := by simp [hs]
  have c1 := anticomm_cs (B := B) (hs 2) hX
  have c2 := anticomm_cs (B := B) (hs 0) hX'
  rw [sum_sq hU htr 1 3 1 (by norm_num), hU, htr] at c1
  rw [sum_sq hU htr 1 3 (-1) (by norm_num), hU, htr] at c2
  have split : score B U =
      (1 / 2 : ℝ) * ev B (U 2 * (U 1 + (1 : ℝ) • U 3) + (U 1 + (1 : ℝ) • U 3) * U 2) +
      (1 / 2 : ℝ) * ev B (U 0 * (U 1 + (-1 : ℝ) • U 3) + (U 1 + (-1 : ℝ) • U 3) * U 0) := by
    rw [← mul_add, ← ev_add]; unfold score A; congr 2; simp only [one_smul, neg_smul, one_smul]
    noncomm_ring
  rw [split]
  have e1 : 2 * sqrt (1 * (2 + 2 * 1 * corr B U 1 3)) = 2 * sqrt (2 + 2 * corr B U 1 3) := by
    congr 2; ring
  have e2 : 2 * sqrt (1 * (2 + 2 * -1 * corr B U 1 3)) = 2 * sqrt (2 - 2 * corr B U 1 3) := by
    congr 2; ring
  rw [e1] at c1; rw [e2] at c2
  linarith

/-- From `S ≤ √(2 + 2r) + √(2 − 2r)`: `r² ≤ 2√2 (2√2 − S)`. -/
theorem sq_le_of_score {S r : ℝ} (h0 : -1 ≤ r) (h1 : r ≤ 1)
    (hS : S ≤ sqrt (2 + 2 * r) + sqrt (2 - 2 * r)) :
    r ^ 2 ≤ 2 * sqrt 2 * (2 * sqrt 2 - S) := by
  have e : ∀ x : ℝ, 0 ≤ x → sqrt (2 * x) = sqrt 2 * sqrt x := fun x hx =>
    sqrt_mul (by norm_num) x
  have h2 : sqrt (2 + 2 * r) + sqrt (2 - 2 * r) = sqrt 2 * (sqrt (1 + r) + sqrt (1 - r)) := by
    rw [show 2 + 2 * r = 2 * (1 + r) by ring, show 2 - 2 * r = 2 * (1 - r) by ring,
      e _ (by linarith), e _ (by linarith)]; ring
  have hp := sqrt_pair_le h0 h1
  have hs2 : sqrt 2 * sqrt 2 = 2 := mul_self_sqrt (by norm_num)
  have hs0 : 0 < sqrt 2 := by positivity
  rw [h2] at hS
  have : S ≤ sqrt 2 * (2 - r ^ 2 / 4) := le_trans hS (mul_le_mul_of_nonneg_left hp hs0.le)
  nlinarith

/-- **One deficit certifies both opposite pairs:** `r₀₂² ≤ 2√2 D` and `r₁₃² ≤ 2√2 D`, with
`D = 2√2 − S`. -/
theorem pair_certified (hU : ∀ i, U i * U i = 1) (hs : ∀ i, (U i)ᵀ = U i) (htr : ev B 1 = 1)
    (h02 : -1 ≤ corr B U 0 2 ∧ corr B U 0 2 ≤ 1) (h13 : -1 ≤ corr B U 1 3 ∧ corr B U 1 3 ≤ 1) :
    corr B U 0 2 ^ 2 ≤ 2 * sqrt 2 * (2 * sqrt 2 - score B U) ∧
      corr B U 1 3 ^ 2 ≤ 2 * sqrt 2 * (2 * sqrt 2 - score B U) :=
  ⟨sq_le_of_score h02.1 h02.2 (score_le_02 hU hs htr),
    sq_le_of_score h13.1 h13.2 (score_le_13 hU hs htr)⟩

/-- **The unread readout of each opposite pair is within `2√2 D` of one bit.** -/
theorem bit_certified (hU : ∀ i, U i * U i = 1) (hs : ∀ i, (U i)ᵀ = U i) (htr : ev B 1 = 1)
    (h02 : |corr B U 0 2| ≤ 1) (h13 : |corr B U 1 3| ≤ 1) :
    1 - binEntropy ((1 + corr B U 0 2) / 2) / log 2 ≤ 2 * sqrt 2 * (2 * sqrt 2 - score B U) ∧
      1 - binEntropy ((1 + corr B U 1 3) / 2) / log 2 ≤ 2 * sqrt 2 * (2 * sqrt 2 - score B U) := by
  obtain ⟨p, q⟩ := pair_certified hU hs htr (abs_le.mp h02) (abs_le.mp h13)
  exact ⟨(UnreadEntropy.vn_deficit_le h02).trans p, (UnreadEntropy.vn_deficit_le h13).trans q⟩

end ObeliskV6.Analysis.Information.CycleBit
