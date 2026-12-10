import Mathlib
import ObeliskV6.Analysis.Information.BoostTemperature

/-!
# The finite wedge: which vacuum the derivation's symmetries leave, and what fixes `2π`

Mathlib. A reading: it takes the two-cell states `ψ_p = √p |00⟩ + √(1 − p) |11⟩` (`0 ≤ p ≤ 1`),
the Schmidt form of every pure state of two qubits along the boost axis `Z` of each cell.

**What the symmetries keep.**
* `boost_fixes`: for every `a ≠ 0` the opposite boosts `diag(a, a⁻¹) ⊗ diag(a⁻¹, a)` fix `ψ_p`,
  for every `p`. This is the finite shadow of a vacuum invariant under the boost of a wedge.
* `swap_fixes`: the swap of the two cells fixes `ψ_p`, for every `p`.
* `exchange_iff_half`: `K = (X + Z) ⊗ (X + Z)` (twice the exchange of the two dualities on both
  cells) sends `ψ_p` to a multiple of itself exactly when `p = ½`.
So the boost and the swap leave the Schmidt odds free, and the exchange of dualities fixes them at
`1`: the vacuum the derivation's symmetries select is the maximally entangled state, with the
flat cell of `Bridges.Information.VacuumWords`.

**The modular flow of a cell is a boost.**
* `reduced_eq`: the reduced state of one cell is `diag(p, 1 − p)`.
* `odds_eq`: with `r = 2p − 1` its log-odds is `ℓ = log(p / (1 − p))`; by
  `BoostTemperature.state_is_boost` and `modular_is_boost` the cell is proportional to the boost
  element `g_ℓ` (it is `ω` carried by the boost of rapidity `ℓ/2`) and its modular Hamiltonian is `ℓ` times the boost generator `H = −Z/2` plus a
  constant. The modular flow `ρ^{is}` is the boost flow, with parameter `ℓ s`.
* `half_flat`: at `p = ½`, `ℓ = 0`: the selected vacuum has constant modular Hamiltonian, trivial
  modular flow, inverse temperature `0` against every generator.

**The normalisation is fixed; the number `2π` is a property of the state.**
* `reflection_is_imaginary_boost`: the boost of rapidity `iπ` multiplies `t ± z` by
  `e^{±iπ} = −1`: it is the reflection `(t, z) ↦ (−t, −z)` that exchanges the wedge with the
  opposite one. This fixes the normalisation of the generator: `H` is the one whose flow
  multiplies `t ± z` by `e^{±η}` (`BoostTemperature.boost_t`), the normalisation in which
  Bisognano–Wichmann state `Δ^{is} = boost(−2πs)`. Nothing is left to choose there.
* `bw_iff`: the modular parameter is `2π` (`ℓ = 2π`, `ρ_A = e^{−2πH}/Z`) exactly when
  `p = e^{2π}/(1 + e^{2π})`, Bloch length `r = tanh π`.
* `bw_strict`: that `p` is strictly between `½` and `1`. So the Bisognano–Wichmann cell is
  neither the vacuum the symmetries select (`p = ½`, flat) nor a product (`p = 1`), and it is not
  a stabiliser state: every stabiliser state across a one-cell cut has a flat cell or a pure one
  (`Bridges.Information.AreaLaw.cell_purity`, `StabiliserReduction`).

**What is missing.** The value `ℓ = 2π` is one real number per one-cell cut: the Schmidt odds of
the vacuum, `e^{2π}`, equivalently its Hilbert distance `2π` from the centre. In a field theory it
is forced by the Lorentz-invariant vacuum together with the spectrum condition (translations
with positive energy) and analyticity in the boost parameter up to `iπ`; a finite state on cells
carries no translations and no spectrum condition, so nothing in it forces `ℓ`. The smallest
extra datum that fixes `2π` is a positive generator of translations along the boost axis whose
ground state, restricted to one side, is the cell's state; without it `2π` is a convention.

**Where the thermal state comes from.** The thermal cell is one member of the Schmidt family
`ψ_p`, at `p = e^{2π}/(1 + e^{2π})`. It is not the Lagrangian vacuum: every stabiliser state has a
flat or pure cell, and the vacuum the symmetries select is flat (`p = ½`, `β = 0`).
-/

namespace ObeliskV6.Analysis.Information.FiniteWedge

open Real

noncomputable section

/-- `ψ_p = √p |00⟩ + √(1 − p) |11⟩` (index `2 i₁ + i₂`). -/
def psi (p : ℝ) : Fin 4 → ℝ := ![sqrt p, 0, 0, sqrt (1 - p)]

/-- The diagonal of `diag(a, a⁻¹) ⊗ diag(a⁻¹, a)`. -/
def oppBoost (a : ℝ) : Fin 4 → ℝ := ![a * a⁻¹, a * a, a⁻¹ * a⁻¹, a⁻¹ * a]

/-- **Opposite boosts fix `ψ_p`, for every `p`.** -/
theorem boost_fixes {a : ℝ} (ha : a ≠ 0) (p : ℝ) : ∀ i, oppBoost a i * psi p i = psi p i := by
  intro i; fin_cases i <;> simp [oppBoost, psi, ha]

/-- The swap of the two cells on the index `2 i₁ + i₂`. -/
def swapIdx : Fin 4 → Fin 4 := ![0, 2, 1, 3]

/-- **The swap of the cells fixes `ψ_p`, for every `p`.** -/
theorem swap_fixes (p : ℝ) : ∀ i, psi p (swapIdx i) = psi p i := by
  intro i; fin_cases i <;> rfl

/-- `K ψ` for `K = (X + Z) ⊗ (X + Z)`. -/
def exch (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![v 0 + v 1 + v 2 + v 3, v 0 - v 1 + v 2 - v 3, v 0 + v 1 - v 2 - v 3, v 0 - v 1 - v 2 + v 3]

/-- **The exchange of the dualities keeps `ψ_p` exactly at `p = ½`.** -/
theorem exchange_iff_half {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (∃ c : ℝ, exch (psi p) = c • psi p) ↔ p = 1 / 2 := by
  constructor
  · rintro ⟨c, hc⟩
    have e : sqrt p - sqrt (1 - p) = c * 0 := by
      have := congrFun hc 1
      simpa [exch, psi] using this
    have hs : sqrt p = sqrt (1 - p) := by linarith
    have h2 : sqrt p ^ 2 = sqrt (1 - p) ^ 2 := by rw [hs]
    rw [sq_sqrt h0, sq_sqrt (by linarith)] at h2
    linarith
  · intro hp
    subst hp
    have hs : psi (1 / 2) = ![sqrt (1 / 2), 0, 0, sqrt (1 / 2)] := by
      unfold psi; norm_num
    refine ⟨2, ?_⟩
    rw [hs]
    funext i; fin_cases i <;> simp [exch] <;> ring

/-- The reduced state of the first cell: `ρ_A(i, j) = Σ_k ψ(2i + k) ψ(2j + k)`. -/
def reduced (v : Fin 4 → ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![v 0 * v 0 + v 1 * v 1, v 0 * v 2 + v 1 * v 3], ![v 2 * v 0 + v 3 * v 1, v 2 * v 2 + v 3 * v 3]]

/-- **One cell is `diag(p, 1 − p)`.** -/
theorem reduced_eq {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    reduced (psi p) = ![![p, 0], ![0, 1 - p]] := by
  have a := mul_self_sqrt h0
  have b := mul_self_sqrt (show 0 ≤ 1 - p by linarith)
  funext i j; fin_cases i <;> fin_cases j <;> simp [reduced, psi, a, b]

/-- **The cell's log-odds is `log(p / (1 − p))`**, with Bloch length `r = 2p − 1`. -/
theorem odds_eq (p : ℝ) : CrossRatioInfo.logOdds (2 * p - 1) = log (p / (1 - p)) := by
  unfold CrossRatioInfo.logOdds
  by_cases hp : 1 - p = 0
  · have : p = 1 := by linarith
    subst this; norm_num
  · congr 1
    rw [show 1 + (2 * p - 1) = 2 * p by ring, show 1 - (2 * p - 1) = 2 * (1 - p) by ring]
    field_simp

/-- **The selected vacuum is flat:** at `p = ½` the modular parameter is `0`. -/
theorem half_flat : CrossRatioInfo.logOdds (2 * (1 / 2 : ℝ) - 1) = 0 := by
  rw [odds_eq]; norm_num

/-- **The boost of rapidity `iπ` is the reflection of the wedge:** `e^{±iπ} = −1`. -/
theorem reflection_is_imaginary_boost (t z : ℂ) :
    (t + z) * Complex.exp (π * Complex.I) = -(t + z) ∧
      (t - z) * Complex.exp (-(π * Complex.I)) = -(t - z) := by
  rw [Complex.exp_pi_mul_I, Complex.exp_neg, Complex.exp_pi_mul_I]
  constructor <;> ring

/-- The Bisognano–Wichmann weight `e^{2π}/(1 + e^{2π})`. -/
def pBW : ℝ := exp (2 * π) / (1 + exp (2 * π))

/-- **The modular parameter is `2π` exactly at `p = e^{2π}/(1 + e^{2π})`.** -/
theorem bw_iff {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    CrossRatioInfo.logOdds (2 * p - 1) = 2 * π ↔ p = pBW := by
  rw [odds_eq]
  have hq : 0 < 1 - p := by linarith
  have hE : 0 < exp (2 * π) := exp_pos _
  constructor
  · intro h
    have h' : p / (1 - p) = exp (2 * π) := by
      rw [← h, exp_log (div_pos h0 hq)]
    unfold pBW
    field_simp at h' ⊢
    linarith
  · intro h
    have h' : p / (1 - p) = exp (2 * π) := by
      rw [h]; unfold pBW
      field_simp
      ring
    rw [h', log_exp]

/-- **The Bisognano–Wichmann cell is neither flat nor pure:** `½ < p < 1`. -/
theorem bw_strict : 1 / 2 < pBW ∧ pBW < 1 := by
  have hE : 1 < exp (2 * π) := one_lt_exp_iff.mpr (by positivity)
  unfold pBW
  constructor
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_one (by linarith)]; linarith

end

end ObeliskV6.Analysis.Information.FiniteWedge
