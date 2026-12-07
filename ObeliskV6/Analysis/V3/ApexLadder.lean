import Mathlib.Analysis.MellinTransform
import ObeliskV6.Analysis.V3.Canon.LogChart

/-! **Carried into v6** from obelisk-v3 `lean/Mathlib/ObeliskMathlib/ApexLadder.lean` on the branch of open PR #21 (`claude/project-thread-f3dk7s`, commit `f3831ec`; not merged into v3 main). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. -/

/-!
# The apex ladder: periodicity, the Mellin dilation step, and the real log chart

Not canon. Machine-checks the exact steps of `theory/dynamics/apex-phase-ladder.md` that need
Mathlib. The Poisson summation step and the strip bound (§3 there) stay hand proofs.

## What is proved

1. `ladder_periodic`. For any weight `w`, any `c ≠ 0` and any `κ`, the ladder sum
   `W(κ) = ∑' n : ℤ, w (c ^ n * κ)` satisfies `W (c * κ) = W κ`. No summability is assumed:
   `tsum` is reindexed by `n ↦ n + 1`. So `W` depends on `log κ` only modulo `ℓ = −log c`.
2. `port_mellin_dilation`. Moving a port one generation (`t ↦ c t`) multiplies its Mellin
   transform by `c ^ (−s)`. This is Mathlib's `mellin_comp_mul_left`, stated for the ladder.
3. `ladder_mellin_generation`. The Mellin transform of generation `n` is `(c ^ n) ^ (−s)` times
   that of generation `0`, for every natural `n`.
4. `real_chart_contract`, `real_sigma_contract`. The log chart of `Obelisk/LogChart.lean` with
   `ℓ = Real.log`: `T_c` is the translation by `(log c, −log c)` and the scale class
   `log r − log D` is `T_c`-invariant.
-/

namespace ObeliskV3M.ApexLadder

open ObeliskV3

/-- The ladder sum is invariant under one generation: `W (c * κ) = W κ`. -/
theorem ladder_periodic {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (w : ℝ → M) {c : ℝ} (hc : c ≠ 0) (κ : ℝ) :
    ∑' n : ℤ, w (c ^ n * (c * κ)) = ∑' n : ℤ, w (c ^ n * κ) := by
  have h : ∀ n : ℤ, c ^ n * (c * κ) = c ^ (n + 1) * κ := by
    intro n; rw [zpow_add_one₀ hc]; ring
  simp_rw [h]
  exact (Equiv.addRight (1 : ℤ)).tsum_eq (fun n => w (c ^ n * κ))

/-- `k` generations at once: `W (c ^ k * κ) = W κ` for every natural `k`. -/
theorem ladder_periodic_pow {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (w : ℝ → M) {c : ℝ} (hc : c ≠ 0) (κ : ℝ) (k : ℕ) :
    ∑' n : ℤ, w (c ^ n * (c ^ k * κ)) = ∑' n : ℤ, w (c ^ n * κ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ladder_periodic w hc, ih]

/-- Moving a port one generation multiplies its Mellin transform by `c ^ (−s)`. -/
theorem port_mellin_dilation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℝ → E) (s : ℂ) {c : ℝ} (hc : 0 < c) :
    mellin (fun t => f (c * t)) s = (c : ℂ) ^ (-s) • mellin f s :=
  mellin_comp_mul_left f s hc

/-- Generation `n` of a port: its Mellin transform is `(c ^ n) ^ (−s)` times generation `0`. -/
theorem ladder_mellin_generation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℝ → E) (s : ℂ) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    mellin (fun t => f (c ^ n * t)) s = ((c ^ n : ℝ) : ℂ) ^ (-s) • mellin f s :=
  mellin_comp_mul_left f s (pow_pos hc n)

/-- `Real.log` turns products of positive numbers into sums. -/
theorem real_log_hom : ∀ x y : ℝ, 0 < x → 0 < y → Real.log (x * y) = Real.log x + Real.log y :=
  fun _ _ hx hy => Real.log_mul hx.ne' hy.ne'

/-- The real log chart: `T_c` is the translation by `(log c, −log c)`. -/
theorem real_chart_contract {Θ : Type} (c : ℝ) (p : Pt ℝ Θ) (c0 : 0 < c) (r0 : 0 < p.r)
    (d0 : 0 < D p.h) :
    chart Real.log (contract c p) =
      ((chart Real.log p).1 + Real.log c, (chart Real.log p).2 - Real.log c) :=
  chart_contract Real.log real_log_hom c p c0 r0 d0

/-- The real scale class `log r − log D` is unchanged by `T_c`. -/
theorem real_sigma_contract {Θ : Type} (c : ℝ) (p : Pt ℝ Θ) (c0 : 0 < c) (r0 : 0 < p.r)
    (d0 : 0 < D p.h) :
    sigma Real.log (contract c p) = sigma Real.log p :=
  sigma_contract Real.log real_log_hom c p c0 r0 d0

end ObeliskV3M.ApexLadder
