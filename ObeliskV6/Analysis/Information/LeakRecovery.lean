import Mathlib

/-!
# Recovery when the boundary response leaks: the closed forms of the error

Mathlib. Branch-gaps item 66, the closed forms only. When the compressed response
`A = P(Q₊ − Q₋)P` of the next port on a sector has spectrum in `[m, M]`, the conversation's recovery
law gives the best recovery error, in half diamond norm, as `ε = (1 − cos L)/2` with
`L = (arccos m − arccos M)/2`. That law is **not proved here**: neither its optimality over all
channels nor its attainment by polar decoding. This module proves what it says in terms of the
spread `Δ = (M − m)/2` and the parallelogram defect `D = 4Δ`.

* `centred_angle`: for a centred range `m = −Δ`, `M = Δ`, `L = arcsin Δ` and `cos L = √(1 − Δ²)`.
* `centred_error`: so `ε = (1 − √(1 − Δ²))/2`, and `centred_bounds`:
  `Δ²/4 ≤ ε ≤ Δ²/2` for `0 ≤ Δ ≤ 1`. In the defect, `ε = (1 − √(1 − D²/16))/2`.
* `deterministic_angle`: with one extreme response deterministic (`M = 1`, `m = 1 − 2Δ`),
  `cos L = √(1 − Δ)`, so `ε = (1 − √(1 − Δ))/2`.
-/

namespace ObeliskV6.Analysis.Information.LeakRecovery

open Real

/-- The angle `L = (arccos m − arccos M)/2`. -/
noncomputable def angle (m M : ℝ) : ℝ := (arccos m - arccos M) / 2

/-- **Centred range: `L = arcsin Δ`, `cos L = √(1 − Δ²)`.** -/
theorem centred_angle {Δ : ℝ} (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1) :
    angle (-Δ) Δ = arcsin Δ ∧ cos (angle (-Δ) Δ) = sqrt (1 - Δ ^ 2) := by
  have e : angle (-Δ) Δ = arcsin Δ := by
    unfold angle
    rw [arccos_neg, arccos_eq_pi_div_two_sub_arcsin]; ring
  exact ⟨e, by rw [e, cos_arcsin]⟩

/-- **The centred error.** -/
theorem centred_error {Δ : ℝ} (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1) :
    (1 - cos (angle (-Δ) Δ)) / 2 = (1 - sqrt (1 - Δ ^ 2)) / 2 := by
  rw [(centred_angle h0 h1).2]

/-- **`Δ²/4 ≤ ε ≤ Δ²/2`.** -/
theorem centred_bounds {Δ : ℝ} (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1) :
    Δ ^ 2 / 4 ≤ (1 - sqrt (1 - Δ ^ 2)) / 2 ∧ (1 - sqrt (1 - Δ ^ 2)) / 2 ≤ Δ ^ 2 / 2 := by
  have hx : 0 ≤ 1 - Δ ^ 2 := by nlinarith
  have hs := sq_sqrt hx
  have hs0 := sqrt_nonneg (1 - Δ ^ 2)
  have hs1 : sqrt (1 - Δ ^ 2) ≤ 1 := by
    rw [sqrt_le_one]; nlinarith
  constructor <;> nlinarith

/-- **In the parallelogram defect `D = 4Δ`.** -/
theorem defect_error (D : ℝ) :
    (1 - sqrt (1 - (D / 4) ^ 2)) / 2 = (1 - sqrt (1 - D ^ 2 / 16)) / 2 := by
  congr 3; ring

/-- **One extreme response deterministic: `cos L = √(1 − Δ)`.** -/
theorem deterministic_angle {Δ : ℝ} (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1) :
    cos (angle (1 - 2 * Δ) 1) = sqrt (1 - Δ) := by
  unfold angle
  rw [arccos_one, sub_zero]
  have hm : -1 ≤ 1 - 2 * Δ := by linarith
  have hM : 1 - 2 * Δ ≤ 1 := by linarith
  have hc : cos (arccos (1 - 2 * Δ) / 2) ^ 2 = 1 - Δ := by
    rw [cos_sq, show 2 * (arccos (1 - 2 * Δ) / 2) = arccos (1 - 2 * Δ) by ring,
      cos_arccos hm hM]; ring
  have hpos : 0 ≤ cos (arccos (1 - 2 * Δ) / 2) := by
    apply cos_nonneg_of_mem_Icc
    constructor
    · linarith [arccos_nonneg (1 - 2 * Δ), pi_pos]
    · linarith [arccos_le_pi (1 - 2 * Δ)]
  rw [← hc, sqrt_sq hpos]

end ObeliskV6.Analysis.Information.LeakRecovery
