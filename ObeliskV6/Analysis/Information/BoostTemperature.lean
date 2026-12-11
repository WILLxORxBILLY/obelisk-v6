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

**The state and the boost.** For the state `ρ = ½(I + rZ)` (`0 ≤ r < 1`), with
`ℓ = log((1 + r)/(1 − r))` its log-odds:
`state_is_boost`: `(1 + r)/2 = e^ℓ/(e^ℓ + 1)` and `(1 − r)/2 = 1/(e^ℓ + 1)`, i.e.
`ρ = g_ℓ / tr g_ℓ`: **`ρ` is proportional to the boost element `g_ℓ`.** That is not the boost
of rapidity `ℓ` applied to the centre: `g_η ω g_η = g_{2η}/2`, so the boost carrying `ω` to `ρ`
has rapidity `ℓ/2 = artanh r` (`rapidity_half`). Equivalently `ρ = e^{−βH}/Z` with `H = −Z/2`
and `β = ℓ`, and the modular Hamiltonian is `K = −log ρ = c·I + ℓ·H` (`modular_is_boost`: the two
diagonal entries of `K` differ by `−ℓ`).

**Any direction.** For a unit direction `N = n_x X + n_z Z` (`N_sq`: `N² = I`), the boost of
rapidity `η` along `N` is `g = cosh(η/2) I + sinh(η/2) N`, and `boost_centre`: it carries `ω` to
`½(cosh η I + sinh η N)`, which normalises to `½(I + tanh η N)` (`state_any_direction`). So the
state of Bloch length `r` along `N` is `ω` boosted by rapidity `artanh r = ℓ/2`.
`modular_any_direction`: its modular Hamiltonian in the eigenbasis `(I ± N)/2` is
`c·I − (ℓ/2)·N`, i.e. `β = ℓ` against `H = −N/2`.

**Where the thermal state comes from.** `ρ` here is any interior qubit state (`0 ≤ r < 1`): in the
applications it is one cell's reduced state of a non-stabiliser pair, the `ψ_p` family of
`FiniteWedge`. It is not the Lagrangian vacuum on the cells: a pure stabiliser state has a flat
entanglement spectrum *on its support* (`CutBits`, `Bridges.Information.AreaLaw.cell_purity`), which
splits into two distinct cases — the 6 entangled subgroups give maximally mixed single-cell
reductions (`r = 0`, `β = 0`), while the 9 product subgroups (such as `|00⟩`) give pure single-cell
reductions (`r = 1`, sitting on the boundary `h = 0` with `β(r) → +∞`, outside `0 ≤ r < 1`).

**The temperature is free.** The inverse temperature of the boost is `β = ℓ(r)`, which is the
Hilbert distance from the centre, `log((2 − h_max)/h_max)` (`beta_is_distance`,
`HilbertDisk.hilbert_state_omega`). It is fixed by the state (by `h_max`), not by the boost: every
`β ≥ 0` occurs (`beta_onto`). In Unruh's setting `β = 2π` is fixed by the vacuum of a field
restricted to a wedge (Bisognano–Wichmann), a property of that state, not of the boost. The
maximally mixed single-cell reductions of entangled stabiliser states have `r = 0`, so `β = 0`
(infinite temperature, constant `K`), whereas product stabiliser states have `r = 1` (pure
boundary). What is missing for `δQ = T dS`: a state that fixes `β` (the analogue of the vacuum),
and a heat `Q` carried by the boost.

**Prior work.** The ingredients are in Berthier and Provenzi's colour-perception papers (Proc. R.
Soc. A 2022, arXiv:2504.12304; SIAM J. Imaging Sci. 2022, arXiv:2504.10491): the Klein distance
`artanh`, and the Lüders map as a normalised Lorentz boost. Those papers contain nothing thermal or
modular, and the identification of the inverse temperature with the distance from `ω` and of the
modular Hamiltonian with the boost generator was not found in print.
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

/-- **`ρ` is proportional to the boost element `g_ℓ`, `ℓ` the log-odds.** (The boost carrying `ω`
to `ρ` has rapidity `ℓ/2`: `rapidity_half`.) -/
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

/-! ## The rapidity carrying the centre, and any direction -/

/-- **The boost carrying `ω` to `ρ` has rapidity `ℓ/2 = artanh r`:** `r = tanh(ℓ/2)`. -/
theorem rapidity_half {r : ℝ} (h0 : -1 < r) (h1 : r < 1) :
    r = tanh (CrossRatioInfo.logOdds r / 2) := by
  have hp : 0 < 1 + r := by linarith
  have hq : 0 < 1 - r := by linarith
  have e : exp (CrossRatioInfo.logOdds r / 2) ^ 2 = (1 + r) / (1 - r) := by
    rw [← exp_nat_mul]; push_cast
    rw [show (2 : ℝ) * (CrossRatioInfo.logOdds r / 2) = CrossRatioInfo.logOdds r by ring]
    unfold CrossRatioInfo.logOdds; exact exp_log (div_pos hp hq)
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, exp_neg]
  set u := exp (CrossRatioInfo.logOdds r / 2)
  have hu : 0 < u := exp_pos _
  field_simp
  have : u ^ 2 * (1 - r) = 1 + r := by rw [e]; field_simp
  nlinarith

/-- `N = n_x X + n_z Z`. -/
def Nmat (nx nz : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![nz, nx; nx, -nz]

/-- **A unit direction squares to `I`.** -/
theorem N_sq {nx nz : ℝ} (hn : nx ^ 2 + nz ^ 2 = 1) : Nmat nx nz * Nmat nx nz = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Nmat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith

/-- The boost of rapidity `η` along `N`: `cosh(η/2) I + sinh(η/2) N`. -/
def gN (nx nz η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  cosh (η / 2) • 1 + sinh (η / 2) • Nmat nx nz

/-- **The boost of rapidity `η` along `N` carries `ω` to `½(cosh η I + sinh η N)`.** -/
theorem boost_centre {nx nz : ℝ} (hn : nx ^ 2 + nz ^ 2 = 1) (η : ℝ) :
    gN nx nz η * ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * gN nx nz η =
      (1 / 2 : ℝ) • (cosh η • 1 + sinh η • Nmat nx nz) := by
  have hN := N_sq hn
  have c2 : cosh η = cosh (η / 2) ^ 2 + sinh (η / 2) ^ 2 := by
    rw [← cosh_two_mul]; ring_nf
  have s2 : sinh η = 2 * sinh (η / 2) * cosh (η / 2) := by
    rw [← sinh_two_mul]; ring_nf
  rw [c2, s2]
  unfold gN
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.add_mul,
    Matrix.mul_add, hN, smul_add, smul_smul]
  module

/-- **Normalised, it is the state of Bloch length `tanh η` along `N`.** -/
theorem state_any_direction (nx nz η : ℝ) :
    (1 / (2 * cosh η)) • (cosh η • (1 : Matrix (Fin 2) (Fin 2) ℝ) + sinh η • Nmat nx nz) =
      (1 / 2 : ℝ) • (1 + tanh η • Nmat nx nz) := by
  have hc : cosh η ≠ 0 := (cosh_pos η).ne'
  rw [tanh_eq_sinh_div_cosh, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
  congr 1
  · rw [show 1 / (2 * cosh η) * cosh η = 1 / 2 by field_simp]
  · congr 1; field_simp

/-- **The modular Hamiltonian along any unit direction:** for `nx² + nz² = 1`, the operators
`P± = (I ± N)/2` are orthogonal spectral projections (`P₊² = P₊`, `P₋² = P₋`, `P₊ P₋ = 0`,
`P₊ + P₋ = I`) diagonalising `ρ = ½(I + r N)`, and `K = −log p₊ P₊ − log p₋ P₋ = c I − (ℓ/2) N`. -/
theorem modular_any_direction {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) {nx nz : ℝ}
    (hn : nx ^ 2 + nz ^ 2 = 1) :
    let Pp : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 + Nmat nx nz)
    let Pm : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 - Nmat nx nz)
    Pp * Pp = Pp ∧ Pm * Pm = Pm ∧ Pp * Pm = 0 ∧
      ((1 + r) / 2) • Pp + ((1 - r) / 2) • Pm = (1 / 2 : ℝ) • (1 + r • Nmat nx nz) ∧
      (-log ((1 + r) / 2)) • Pp + (-log ((1 - r) / 2)) • Pm =
        (-(log ((1 + r) / 2) + log ((1 - r) / 2)) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
          (CrossRatioInfo.logOdds r / 2) • Nmat nx nz := by
  have hN := N_sq hn
  have hm := modular_is_boost h0 h1
  have hl : CrossRatioInfo.logOdds r = log ((1 + r) / 2) - log ((1 - r) / 2) := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_one,
      Matrix.one_mul, hN, smul_add, smul_smul]; module
  · simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.one_mul, hN, smul_sub, smul_smul]; module
  · simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.one_mul, hN, smul_sub, smul_add, smul_smul]; module
  · simp only [smul_add, smul_sub, smul_smul]; module
  · rw [hl]; module

end

end ObeliskV6.Analysis.Information.BoostTemperature
