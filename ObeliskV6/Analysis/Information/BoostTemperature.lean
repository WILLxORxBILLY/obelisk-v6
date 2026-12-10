import Mathlib
import ObeliskV6.Analysis.Information.CrossRatioInfo
import ObeliskV6.Analysis.Information.HilbertDisk

/-!
# The modular Hamiltonian against a boost: the state is a boost, and its temperature is free

Mathlib. On the forms `Q = tI + xX + zZ` (`HilbertDisk`, `Forms.BinaryForm`), `det Q = t² − x² − z²`.

**The boost.** Conjugating by `g_η = diag(e^{η/2}, e^{−η/2})` (the flow of the exterior element
`Z/2`) sends the diagonal entries `t ± z` to `(t ± z)e^{±η}` and fixes `x`:
`boost_t`, `boost_z`: `t' = t cosh η + z sinh η`, `z' = t sinh η + z cosh η`, and
`boost_det`: `det` is preserved. It is the Lorentz boost of rapidity `η` in the `(t, z)` plane.

**The state is the boost.** For the state `ρ = ½(I + rZ)` (`0 ≤ r < 1`, diagonal along the boost
axis), with `ℓ = log((1 + r)/(1 − r))` its log-odds:
`state_is_boost`: `(1 + r)/2 = e^ℓ/(e^ℓ + 1)` and `(1 − r)/2 = 1/(e^ℓ + 1)`, i.e.
`ρ = g_ℓ / tr g_ℓ`: **the state is the boost of rapidity `ℓ`, normalised.** Equivalently
`ρ = e^{−βH}/Z` with `H = −Z/2` the boost generator and `β = ℓ`, and the modular Hamiltonian is
`K = −log ρ = c·I + ℓ·H` (`modular_is_boost`: the two diagonal entries of `K` differ by `−ℓ`).

**The temperature is free.** The inverse temperature of the boost is `β = ℓ(r)`, which is the
Hilbert distance from the centre, `log((2 − h_max)/h_max)` (`beta_is_distance`,
`HilbertDisk.hilbert_state_omega`). It is fixed by the state (by `h_max`), not by the boost: every
`β ≥ 0` occurs (`beta_onto`). In Unruh's setting `β = 2π` is fixed by the vacuum of a field
restricted to a wedge (Bisognano–Wichmann), a property of that state, not of the boost. The flat
reduced states of the area law have `r = 0`, so `β = 0`: infinite temperature, constant `K`. What
is missing for `δQ = T dS`: a state that fixes `β` (the analogue of the vacuum), and a heat `Q`
carried by the boost.
-/

namespace ObeliskV6.Analysis.Information.BoostTemperature

open Real

noncomputable section

/-- The boosted coordinates: `t ± z ↦ (t ± z) e^{±η}`. -/
def boostPlus (t z η : ℝ) : ℝ := (t + z) * exp η
def boostMinus (t z η : ℝ) : ℝ := (t - z) * exp (-η)

theorem boost_t (t z η : ℝ) :
    (boostPlus t z η + boostMinus t z η) / 2 = t * cosh η + z * sinh η := by
  unfold boostPlus boostMinus; rw [cosh_eq, sinh_eq]; ring

theorem boost_z (t z η : ℝ) :
    (boostPlus t z η - boostMinus t z η) / 2 = t * sinh η + z * cosh η := by
  unfold boostPlus boostMinus; rw [cosh_eq, sinh_eq]; ring

/-- **The boost preserves the determinant** (`x` is unchanged). -/
theorem boost_det (t z x η : ℝ) :
    boostPlus t z η * boostMinus t z η - x ^ 2 = t ^ 2 - x ^ 2 - z ^ 2 := by
  unfold boostPlus boostMinus
  rw [show (t + z) * exp η * ((t - z) * exp (-η)) = (t + z) * (t - z) * (exp η * exp (-η)) by ring,
    ← exp_add, add_neg_cancel, exp_zero]
  ring

/-- **The state is the normalised boost of rapidity `ℓ = log-odds`.** -/
theorem state_is_boost {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    (1 + r) / 2 = exp (CrossRatioInfo.logOdds r) / (exp (CrossRatioInfo.logOdds r) + 1) ∧
      (1 - r) / 2 = 1 / (exp (CrossRatioInfo.logOdds r) + 1) := by
  have hp : 0 < 1 + r := by linarith
  have hq : 0 < 1 - r := by linarith
  have he : exp (CrossRatioInfo.logOdds r) = (1 + r) / (1 - r) := by
    unfold CrossRatioInfo.logOdds; exact exp_log (div_pos hp hq)
  rw [he]
  constructor <;> field_simp <;> ring

/-- **The modular Hamiltonian is the boost generator times `ℓ`:** `K₁₁ − K₂₂ = −ℓ`. -/
theorem modular_is_boost {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    -log ((1 + r) / 2) - -log ((1 - r) / 2) = -CrossRatioInfo.logOdds r := by
  have hp : 0 < (1 + r) / 2 := by linarith
  have hq : 0 < (1 - r) / 2 := by linarith
  unfold CrossRatioInfo.logOdds
  rw [show (1 + r) / (1 - r) = ((1 + r) / 2) / ((1 - r) / 2) by field_simp,
    log_div hp.ne' hq.ne']
  ring

/-- **The inverse temperature is the Hilbert distance from the centre.** -/
theorem beta_is_distance {x z r : ℝ} (hr : r ^ 2 = x ^ 2 + z ^ 2) (h0 : 0 ≤ r) (h1 : r < 1) :
    CrossRatioInfo.logOdds r = HilbertDisk.hilbert (HilbertDisk.state x z) HilbertDisk.omega :=
  (HilbertDisk.hilbert_state_omega hr h0 h1).2.symm

/-- **The temperature is free:** every `β ≥ 0` is the inverse temperature of some state. -/
theorem beta_onto {β : ℝ} (hβ : 0 ≤ β) :
    ∃ r, 0 ≤ r ∧ r < 1 ∧ CrossRatioInfo.logOdds r = β := by
  refine ⟨tanh (β / 2), ?_, ?_, ?_⟩
  · rw [tanh_eq_sinh_div_cosh]
    exact div_nonneg (sinh_nonneg_iff.mpr (by linarith)) (cosh_pos _).le
  · exact tanh_lt_one _
  · unfold CrossRatioInfo.logOdds
    rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq]
    have hc : 0 < exp (β / 2) + exp (-(β / 2)) := by positivity
    have e1 : 1 + (exp (β / 2) - exp (-(β / 2))) / 2 / ((exp (β / 2) + exp (-(β / 2))) / 2) =
        2 * exp (β / 2) / (exp (β / 2) + exp (-(β / 2))) := by field_simp; ring
    have e2 : 1 - (exp (β / 2) - exp (-(β / 2))) / 2 / ((exp (β / 2) + exp (-(β / 2))) / 2) =
        2 * exp (-(β / 2)) / (exp (β / 2) + exp (-(β / 2))) := by field_simp; ring
    rw [e1, e2, div_div_div_cancel_right₀ hc.ne', mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0),
      ← exp_sub]
    rw [log_exp]; ring

end

end ObeliskV6.Analysis.Information.BoostTemperature
