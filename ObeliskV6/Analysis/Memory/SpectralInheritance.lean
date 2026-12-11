import Mathlib

/-!
# An exactly reproduced response exponent is an eigenvalue of the transition matrix

Mathlib, over `ℂ`. After BM-002 (section 5.1), branch-gaps item 77. A classical model with `k` states
repeats one transition matrix `T` (time-homogeneous: the `n`-step matrix is `Tⁿ`, a semigroup); its
response after `n` steps is `p Tⁿ w` for a fixed preparation row `p` and response column `w` (complex
combinations of the probes allowed). If that response is exactly `λ zⁿ` for every `n`, with `λ ≠ 0`,
then `z` is an eigenvalue of `T`. No stochasticity, irreducibility, diagonalisability or `z ≠ 0` is
needed, and states the response never reaches still count.

**Proved.**
* `charpoly_root`: `χ_T(z) = 0`. By Cayley–Hamilton `Σ cᵢ Tⁱ = 0`, so
  `0 = Σ cᵢ p Tⁱ w = λ Σ cᵢ zⁱ = λ χ_T(z)`.
* `eigen`: some nonzero `v` has `T v = z v`.
* `eigen_real`: the same for a real transition matrix (a stochastic table), read in `ℂ`.

So a damped rotation `z = r e^{iφ}` read exactly from a `k`-state model is an eigenvalue of a
`k × k` stochastic matrix, which is where the stochastic sector bounds (`SpiralCited`) apply.
-/

namespace ObeliskV6.Analysis.Memory.SpectralInheritance

open Matrix Polynomial

/-- **The characteristic polynomial vanishes at the response exponent.** -/
theorem charpoly_root {k : Type*} [Fintype k] [DecidableEq k] (T : Matrix k k ℂ) (p w : k → ℂ)
    (lam z : ℂ) (hl : lam ≠ 0) (h : ∀ n : ℕ, p ⬝ᵥ ((T ^ n) *ᵥ w) = lam * z ^ n) :
    T.charpoly.eval z = 0 := by
  have h0 : aeval T T.charpoly = 0 := Matrix.aeval_self_charpoly T
  rw [aeval_eq_sum_range] at h0
  have h1 := congrArg (fun M : Matrix k k ℂ => p ⬝ᵥ (M *ᵥ w)) h0
  simp only [Matrix.sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, h, smul_eq_mul,
    zero_mulVec, dotProduct_zero] at h1
  rw [eval_eq_sum_range]
  have : lam * ∑ i ∈ Finset.range (T.charpoly.natDegree + 1), T.charpoly.coeff i * z ^ i = 0 := by
    rw [Finset.mul_sum]; rw [← h1]; refine Finset.sum_congr rfl fun i _ => by ring
  exact (mul_eq_zero.1 this).resolve_left hl

/-- **The exponent is an eigenvalue.** -/
theorem eigen {k : Type*} [Fintype k] [DecidableEq k] (T : Matrix k k ℂ) (p w : k → ℂ)
    (lam z : ℂ) (hl : lam ≠ 0) (h : ∀ n : ℕ, p ⬝ᵥ ((T ^ n) *ᵥ w) = lam * z ^ n) :
    ∃ v : k → ℂ, v ≠ 0 ∧ T *ᵥ v = z • v := by
  have hc := charpoly_root T p w lam z hl h
  rw [Matrix.eval_charpoly] at hc
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hc
  refine ⟨v, hv, ?_⟩
  rw [sub_mulVec, sub_eq_zero] at hMv
  rw [← hMv]; simp [Matrix.scalar_apply, smul_mulVec]

/-- **The same for a real transition matrix**, read in `ℂ`. -/
theorem eigen_real {k : Type*} [Fintype k] [DecidableEq k] (T : Matrix k k ℝ) (p w : k → ℂ)
    (lam z : ℂ) (hl : lam ≠ 0)
    (h : ∀ n : ℕ, p ⬝ᵥ (((T.map (algebraMap ℝ ℂ)) ^ n) *ᵥ w) = lam * z ^ n) :
    ∃ v : k → ℂ, v ≠ 0 ∧ T.map (algebraMap ℝ ℂ) *ᵥ v = z • v :=
  eigen _ p w lam z hl h

end ObeliskV6.Analysis.Memory.SpectralInheritance
