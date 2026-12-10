import Mathlib
import ObeliskV6.Analysis.Information.Shannon

/-!
# The first law across a cut: `δS = δ⟨K⟩`, exactly up to a relative entropy

Mathlib. Natural logarithm. A reduced law `p` (positive on its support, here on all of `ι`) has the
modular Hamiltonian `K = −log p`, and `⟨K⟩_σ = Σ σ K` for any law `σ`.

Proved:
* `first_law_exact`: for every law `σ` of the same total on the same support,
  `S(σ) − S(p) − (⟨K⟩_σ − ⟨K⟩_p) = −D(σ ‖ p)`: the entropy changes by exactly the change in the
  modular energy, less a relative entropy (which is `≥ 0`, `Shannon.relEnt_nonneg`), so
  `ΔS ≤ Δ⟨K⟩` (`first_law_le`).
* `first_law`: **to first order the two agree**: for a perturbation `q` with `Σ q = 0`,
  `d/dε S(p + εq)|₀ = Σ q K = d/dε ⟨K⟩_{p+εq}`.
* `flat_stationary`: for a flat law (`p = 1/N` on its support, as the reduced states of the area law
  are, `engine/information/check.py`), `K = log N` is constant, so `δ⟨K⟩ = 0` and `δS = 0`: the
  entropy is stationary under every support-preserving perturbation.

In Jacobson's derivation the same identity `δS = δ⟨K⟩` holds with `K` the boost generator of a local
Rindler wedge, `2π/κ` times the energy flux, so `δS = (2π/κ) δE`, which is `δQ = T dS` with the
Unruh temperature. What is missing here for `δQ = T dS`: a `K` that is a physical generator (a
boost or a clock) rather than `−log p`, and so a temperature; for flat states `K` is constant and
carries no flux.
-/

namespace ObeliskV6.Analysis.Information.FirstLaw

open Real ObeliskV6.Analysis.Information.Shannon

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The modular Hamiltonian `K = −log p`. -/
def modH (p : ι → ℝ) : ι → ℝ := fun i => -Real.log (p i)

/-- `⟨K⟩_σ`. -/
def energy (p σ : ι → ℝ) : ℝ := ∑ i, σ i * modH p i

theorem ent_eq_energy (p : ι → ℝ) : ent p = energy p p := by
  unfold ent energy modH
  exact Finset.sum_congr rfl fun i _ => by rw [negMulLog]; ring

/-- **The exact first law:** `ΔS − Δ⟨K⟩ = −D(σ ‖ p)`. -/
theorem first_law_exact {p σ : ι → ℝ} (hp : ∀ i, 0 < p i) (hσ : ∀ i, 0 ≤ σ i) :
    ent σ - ent p - (energy p σ - energy p p) = -relEnt σ p := by
  rw [relEnt_eq_sub hσ (fun i _ => hp i), ← ent_eq_energy]
  unfold energy modH
  have : ∑ i, σ i * -Real.log (p i) = -∑ i, σ i * Real.log (p i) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]; ring

theorem first_law_le {p σ : ι → ℝ} (hp : ∀ i, 0 < p i) (hσ : ∀ i, 0 ≤ σ i)
    (htot : ∑ i, σ i = ∑ i, p i) : ent σ - ent p ≤ energy p σ - energy p p := by
  have h := first_law_exact hp hσ
  have := relEnt_nonneg hσ (fun i => (hp i).le) (fun i _ => hp i) htot
  linarith

/-- **To first order, `δS = δ⟨K⟩`.** -/
theorem first_law {p q : ι → ℝ} (hp : ∀ i, 0 < p i) (hq : ∑ i, q i = 0) :
    HasDerivAt (fun ε => ent (fun i => p i + ε * q i)) (∑ i, q i * modH p i) 0 ∧
      HasDerivAt (fun ε => energy p (fun i => p i + ε * q i)) (∑ i, q i * modH p i) 0 := by
  constructor
  · unfold ent
    have hterm : ∀ i, HasDerivAt (fun ε => negMulLog (p i + ε * q i))
        (q i * (-Real.log (p i) - 1)) 0 := by
      intro i
      have h1 : HasDerivAt (fun ε : ℝ => p i + ε * q i) (q i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (q i)).const_add (p i)
      have h2 : HasDerivAt negMulLog (-Real.log (p i) - 1) (p i + 0 * q i) := by
        simpa using Real.hasDerivAt_negMulLog (hp i).ne'
      have := h2.comp (0 : ℝ) h1
      exact this.congr_deriv (by ring)
    have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)
    refine hs.congr_deriv ?_
    simp only [modH, mul_sub, Finset.sum_sub_distrib, mul_one, hq, sub_zero]
  · unfold energy
    have : (fun ε => ∑ i, (p i + ε * q i) * modH p i) =
        fun ε => ∑ i, p i * modH p i + ε * ∑ i, q i * modH p i := by
      funext ε; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (∑ i, q i * modH p i)).const_add
      (∑ i, p i * modH p i)

/-- **A flat law is stationary:** `K` is constant, so `δ⟨K⟩ = 0 = δS`. -/
theorem flat_stationary {N : ℝ} (_hN : 0 < N) {q : ι → ℝ} (hq : ∑ i, q i = 0) :
    ∑ i, q i * modH (fun _ => 1 / N) i = 0 := by
  unfold modH
  rw [← Finset.sum_mul, hq, zero_mul]

end

end ObeliskV6.Analysis.Information.FirstLaw
