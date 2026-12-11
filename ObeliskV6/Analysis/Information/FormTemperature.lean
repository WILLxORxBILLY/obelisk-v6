import Mathlib
import ObeliskV6.Analysis.Information.HilbertDisk
import ObeliskV6.Analysis.Information.BoostTemperature
import ObeliskV6.Analysis.Information.FiniteWedge

/-!
# Distance from the centre, the parameter of the boost element and inverse temperature are one
# quantity

Mathlib. A reading through the modules it imports: the Hilbert distance on the forms
(`HilbertDisk`), the boost of the form plane (`BoostTemperature`) and the one-cell cut
(`FiniteWedge`). A state of the closed disc is `ρ = ½(I + xX + zZ)` with Bloch length `r`,
`r² = x² + z²`, `0 ≤ r ≤ 1`; `ω = ½ I` is the centre, fixed by both dualities.

**One quantity.** `one_quantity`: for `0 ≤ r < 1`, with `ℓ = log((1 + r)/(1 − r))`,
* the Hilbert distance of `ρ` from `ω` is `ℓ`;
* along its own axis `ρ` is proportional to the boost element `g_ℓ = diag(e^{ℓ/2}, e^{−ℓ/2})`:
  `(1 ± r)/2 = e^{±ℓ/2}/(e^{ℓ/2} + e^{−ℓ/2})`, i.e. `(1 + r)/2 = e^ℓ/(e^ℓ + 1)` and
  `(1 − r)/2 = 1/(e^ℓ + 1)`. The boost that carries `ω` to `ρ` is `g_{ℓ/2}`: its rapidity is
  `ℓ/2 = artanh r` (`BoostTemperature.rapidity_half`), half the common quantity;
* the modular Hamiltonian `K = −log ρ` has `K₁₁ − K₂₂ = −ℓ` along that axis, so `ρ = e^{−βH}/Z`
  with `H` the boost generator and inverse temperature `β = ℓ`.
Distance from the centre, the parameter of `g_ℓ ∝ ρ` and the inverse temperature are the same
number. Three conventions make them so: the Hilbert metric is taken without the factor `½` (with it,
the hyperbolic distance is `artanh r = ℓ/2`); the boost parameter is that of `g_ℓ ∝ ρ`, not the
rapidity `ℓ/2` carrying `ω` to `ρ`; and `β` is measured against `H = −Z/2` (against `Z`, `β = ℓ/2`).
The equality is a matching of these standard conventions, not an extra fact. Along any direction
the same holds (`BoostTemperature.state_any_direction`, `modular_any_direction`).

**Where the thermal state comes from.** `ρ` here is any interior qubit state (`0 ≤ r < 1`): in the
applications it is one cell's reduced state of a non-stabiliser pair, the `ψ_p` family of
`FiniteWedge`. It is not the Lagrangian vacuum on the cells: a pure stabiliser state has a flat
entanglement spectrum *on its support* (`CutBits`, `Bridges.Information.AreaLaw.cell_purity`),
splitting into two cases — the 6 entangled subgroups give maximally mixed single-cell reductions
(`r = 0`, `β = 0`), while the 9 product subgroups (such as `|00⟩`) give pure single-cell
reductions (`r = 1`, sitting on the boundary `det = 0`, outside `0 ≤ r < 1`, with `β → +∞`).

**Finite exactly inside.**
* `to_boundary`: as `r → 1` from below, the common quantity tends to `+∞`.
* `boundary_unreachable`: no multiple of a boundary form (`det = 0`, nonzero) dominates an interior
  form, so `D_max` from inside to the boundary is never finite: no boundary state is at finite
  distance from `ω`, and none has a finite inverse temperature.
* `every_beta`: every `β ≥ 0` is the common quantity of an interior state, `r = tanh(β/2)`.

**The value `2π`.** `at_two_pi`: the common quantity is `2π` exactly at `r = tanh π`, and there the
Hilbert distance from `ω` is `2π`. Equivalently (`FiniteWedge.bw_iff`) the Schmidt weight of the
one-cell cut is `e^{2π}/(1 + e^{2π})`. That the one-cell cut of the vacuum sits there is the
Bisognano–Wichmann theorem of a field theory, not a statement about finitely many cells: it is not
assumed here, and `OPEN.md` target (i) records the two field-theoretic steps it needs.

**Prior work.** The ingredients are in Berthier and Provenzi's colour-perception papers (Proc. R.
Soc. A 2022, arXiv:2504.12304; SIAM J. Imaging Sci. 2022, arXiv:2504.10491): the Klein distance
`artanh`, and the Lüders map as a normalised Lorentz boost. Those papers contain nothing thermal or
modular, and the identification of the inverse temperature with the distance from `ω` and of the
modular Hamiltonian with the boost generator was not found in print.
-/

namespace ObeliskV6.Analysis.Information.FormTemperature

open Real HilbertDisk

noncomputable section

/-- **Distance from the centre, the parameter of `g_ℓ ∝ ρ` and inverse temperature are one
quantity** (the boost carrying `ω` to `ρ` has rapidity `ℓ/2`). -/
theorem one_quantity {x z r : ℝ} (hr : r ^ 2 = x ^ 2 + z ^ 2) (h0 : 0 ≤ r) (h1 : r < 1) :
    let ℓ := CrossRatioInfo.logOdds r
    hilbert (state x z) omega = ℓ ∧
      (1 + r) / 2 = exp ℓ / (exp ℓ + 1) ∧ (1 - r) / 2 = 1 / (exp ℓ + 1) ∧
      -log ((1 + r) / 2) - -log ((1 - r) / 2) = -ℓ := by
  intro ℓ
  obtain ⟨b1, b2⟩ := BoostTemperature.state_is_boost h0 h1
  exact ⟨(hilbert_state_omega hr h0 h1).2, b1, b2, BoostTemperature.modular_is_boost h0 h1⟩

/-- **The common quantity tends to infinity at the boundary.** -/
theorem to_boundary :
    Filter.Tendsto CrossRatioInfo.logOdds (nhdsWithin 1 (Set.Iio 1)) Filter.atTop :=
  hilbert_tendsto_boundary

/-- **No boundary state is at finite distance from inside.** -/
theorem boundary_unreachable {A B : F} (hA : A.Interior) (hd : B.det = 0) (l : ℝ) :
    ¬ ∀ u v, A.val u v ≤ l * B.val u v :=
  no_dmax_to_boundary hA hd l

/-- **Every `β ≥ 0` is attained inside, at `r = tanh(β/2)`.** -/
theorem every_beta {β : ℝ} (hβ : 0 ≤ β) :
    ∃ r, 0 ≤ r ∧ r < 1 ∧ CrossRatioInfo.logOdds r = β ∧
      hilbert (state r 0) omega = β := by
  obtain ⟨r, h0, h1, h⟩ := BoostTemperature.beta_onto hβ
  refine ⟨r, h0, h1, h, ?_⟩
  rw [(hilbert_state_omega (x := r) (z := 0) (by ring) h0 h1).2, h]

/-- **The common quantity is `2π` exactly at `r = tanh π`.** -/
theorem at_two_pi {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    CrossRatioInfo.logOdds r = 2 * π ↔ r = tanh π := by
  have hp : 0 < 1 + r := by linarith
  have hq : 0 < 1 - r := by linarith
  have key : CrossRatioInfo.logOdds (tanh π) = 2 * π := by
    unfold CrossRatioInfo.logOdds
    rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq]
    have hc : 0 < exp π + exp (-π) := by positivity
    have e1 : 1 + (exp π - exp (-π)) / 2 / ((exp π + exp (-π)) / 2) =
        2 * exp π / (exp π + exp (-π)) := by field_simp; ring
    have e2 : 1 - (exp π - exp (-π)) / 2 / ((exp π + exp (-π)) / 2) =
        2 * exp (-π) / (exp π + exp (-π)) := by field_simp; ring
    rw [e1, e2, div_div_div_cancel_right₀ hc.ne', mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0),
      ← exp_sub, log_exp]
    ring
  constructor
  · intro h
    have inj : ∀ a b : ℝ, -1 < a → a < 1 → -1 < b → b < 1 →
        CrossRatioInfo.logOdds a = CrossRatioInfo.logOdds b → a = b := by
      intro a b ha1 ha2 hb1 hb2 hab
      unfold CrossRatioInfo.logOdds at hab
      have := log_injOn_pos (Set.mem_Ioi.mpr (div_pos (by linarith) (by linarith)))
        (Set.mem_Ioi.mpr (div_pos (by linarith) (by linarith))) hab
      field_simp at this
      linarith
    exact inj r (tanh π) (by linarith) h1 (neg_one_lt_tanh π) (tanh_lt_one π) (h.trans key.symm)
  · rintro rfl; exact key

/-- **At `r = tanh π` the distance from the centre is `2π`.** -/
theorem distance_two_pi {x z : ℝ} (hr : tanh π ^ 2 = x ^ 2 + z ^ 2) (h0 : 0 ≤ tanh π) :
    hilbert (state x z) omega = 2 * π := by
  rw [(hilbert_state_omega hr h0 (tanh_lt_one π)).2]
  exact (at_two_pi h0 (tanh_lt_one π)).2 rfl

end

end ObeliskV6.Analysis.Information.FormTemperature
