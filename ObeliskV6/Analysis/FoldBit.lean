import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The fold bit: what the half-turn average about the axis costs a site, in the qubit chart

Mathlib. Does not import `Obelisk`; the two setpoint depths `x`, `y` enter as real numbers.

**This is a reading, not an invariant.** The invariants give two setpoint depths and an order.
They give no Hilbert space, no state and no entropy. This file *selects* a chart, the qubit
chart, and works in it. Nothing here says the chart is the right one, or the only one.

**The chart (the choice this file makes).** A site with setpoint depths `0 < x ≤ y ≤ 1` is the
real 2×2 matrix `site x y = (I + x Z + √(y² − x²) X) / 2`, with `Z = diag(1, −1)` and `X` the
swap of the two basis vectors. The radial depth `x` is the `Z` component. The vertical depth `y`
is the length of the Bloch vector. The fold is `fold ρ = (ρ + Z ρ Z) / 2`: the average over the
half-turn about the `Z` axis.

**Proved.**
1. `loss_nonneg`: `loss x y = h₂((1+x)/2) − h₂((1+y)/2) ≥ 0` for `0 ≤ x ≤ y ≤ 1`, with `h₂` =
   Mathlib's `Real.binEntropy` (natural logarithm, so the unit is nats; one bit = `log 2`).
   `loss_pos`: `> 0` when `x < y`.
2. `loss_eq_zero_iff`: on `0 ≤ x ≤ y ≤ 1`, `loss x y = 0 ↔ x = y` (the boundary).
3. `loss_lt_log_two`: `loss x y < log 2` (less than one bit) when `0 < x ≤ y ≤ 1`.
   `loss_zero_one`: `loss 0 1 = log 2` (exactly one bit).
4. `loss_separates`, `loss_cell_mass`: `loss x y = f x − f y`, so its mixed second difference over
   any rectangle `[x₁, x₂] × [y₁, y₂]` is `0`: no mass on any cell.
5. `fold_eq`, `fold_offdiag`, `fold_diag`, `fold_idem`: for every real 2×2 matrix the fold keeps
   the diagonal, sets both off-diagonal entries to `0`, and `fold (fold ρ) = fold ρ`.
   In the chart: `site_trace` (trace `1`), `site_charpoly` (for `0 ≤ x ≤ y`,
   `det (t I − site x y) = (t − (1+y)/2)(t − (1−y)/2)`, so the eigenvalues are `(1 ± y)/2`),
   and `fold_site` (`fold (site x y) = site x x`: both setpoints kept as `Z` data, the site
   moved to `(x, x)`, eigenvalues `(1 ± x)/2`).

**Not proved here.** That `h₂((1+y)/2)` is the von Neumann entropy of `site x y`: Lean has the
eigenvalues (item 5) and `h₂` (item 1) but no von Neumann entropy is defined or used. So `loss`
is *defined* as a difference of `h₂` values; reading it as "entropy gained by the fold" is the
standard identity below, not a theorem of this file.

**Tags.**
* ESTABLISHED LITERATURE: von Neumann entropy of a qubit with Bloch length `r` is `h₂((1+r)/2)`;
  pinching (dephasing) in an eigenbasis does not lower entropy (Nielsen–Chuang, Thm. 11.9).
  Not formalized here.
* FORMAL CANDIDATE BRIDGE: the chart `site x y` itself, i.e. reading the radial depth as the `Z`
  component and the vertical depth as the Bloch length. Chosen, not derived from the invariants.
  The fold sends `(x, y)` to `(x, x)`, onto the boundary `x = y` of `Obelisk.SwapFields`.
* ANALOGY: calling `loss` "the fold bit". It is at most one bit (item 3) and exactly one bit only
  at `(0, 1)`, which lies outside `0 < x`.

**Numeric check (not a theorem; Python, `log₂`).**
`(x, y) = (1/4, 1/2)`: `h₂(5/8) − h₂(3/4) = 0.954434 − 0.811278 = 0.143156` bits.
`(x, y) = (11/16, 13/16)`: `h₂(27/32) − h₂(29/32) = 0.625262 − 0.448864 = 0.176398` bits.
-/
namespace ObeliskV6.Analysis.FoldBit

open Real Matrix

/-! ## The loss -/

/-- The fold loss in nats: `h₂((1+x)/2) − h₂((1+y)/2)`. -/
noncomputable def loss (x y : ℝ) : ℝ := binEntropy ((1 + x) / 2) - binEntropy ((1 + y) / 2)

theorem half_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (1 + x) / 2 ∈ Set.Icc (2⁻¹ : ℝ) 1 := by
  constructor <;> linarith

/-- 1. The fold never lowers entropy on `0 ≤ x ≤ y ≤ 1`. -/
theorem loss_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : 0 ≤ loss x y := by
  have := binEntropy_strictAntiOn.antitoneOn (half_mem hx (hxy.trans hy))
    (half_mem (hx.trans hxy) hy) (by linarith)
  unfold loss; linarith

theorem loss_pos {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) : 0 < loss x y := by
  have := binEntropy_strictAntiOn (half_mem hx (hxy.le.trans hy))
    (half_mem (hx.trans hxy.le) hy) (by linarith)
  unfold loss; linarith

/-- 2. The loss is zero exactly on the boundary `x = y`. -/
theorem loss_eq_zero_iff {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    loss x y = 0 ↔ x = y := by
  constructor
  · intro h
    have : (1 + x) / 2 = (1 + y) / 2 :=
      binEntropy_strictAntiOn.injOn (half_mem hx (hxy.trans hy)) (half_mem (hx.trans hxy) hy)
        (by unfold loss at h; linarith)
    linarith
  · rintro rfl; simp [loss]

/-- 3. Less than one bit when `0 < x`. -/
theorem loss_lt_log_two {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    loss x y < log 2 := by
  have h1 : binEntropy ((1 + x) / 2) < log 2 :=
    binEntropy_lt_log_two.mpr (by intro h; norm_num at h; linarith)
  have h2 : 0 ≤ binEntropy ((1 + y) / 2) := binEntropy_nonneg (by linarith) (by linarith)
  unfold loss; linarith

/-- 3. Exactly one bit at `(0, 1)`. -/
theorem loss_zero_one : loss 0 1 = log 2 := by
  rw [loss, show ((1 : ℝ) + 0) / 2 = 2⁻¹ by norm_num, show ((1 : ℝ) + 1) / 2 = 1 by norm_num,
    binEntropy_two_inv, binEntropy_one, sub_zero]

/-- 4. The loss is a difference of one function at the two setpoints. -/
theorem loss_separates : ∃ f : ℝ → ℝ, ∀ x y, loss x y = f x - f y :=
  ⟨fun t => binEntropy ((1 + t) / 2), fun _ _ => rfl⟩

/-- 4. Zero cell mass: the mixed second difference of `loss` vanishes on every rectangle. -/
theorem loss_cell_mass (x₁ x₂ y₁ y₂ : ℝ) :
    loss x₂ y₂ - loss x₁ y₂ - loss x₂ y₁ + loss x₁ y₁ = 0 := by
  unfold loss; ring

/-! ## The fold on real 2×2 matrices -/

/-- `Z = diag(1, −1)`. -/
def Z : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- `X`, the swap of the two basis vectors. -/
def X : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- The fold: the average over the half-turn about the `Z` axis. -/
noncomputable def fold (ρ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (ρ + Z * ρ * Z)

/-- 5. The fold keeps the diagonal and clears the off-diagonal entries. -/
theorem fold_eq (ρ : Matrix (Fin 2) (Fin 2) ℝ) : fold ρ = !![ρ 0 0, 0; 0, ρ 1 1] := by
  rw [fold, Z, Matrix.eta_fin_two ρ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem fold_offdiag (ρ : Matrix (Fin 2) (Fin 2) ℝ) : fold ρ 0 1 = 0 ∧ fold ρ 1 0 = 0 := by
  rw [fold_eq]; simp

theorem fold_diag (ρ : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) : fold ρ i i = ρ i i := by
  rw [fold_eq]; fin_cases i <;> simp

theorem fold_idem (ρ : Matrix (Fin 2) (Fin 2) ℝ) : fold (fold ρ) = fold ρ := by
  rw [fold_eq (fold ρ), fold_diag, fold_diag, fold_eq]

/-! ## The chart -/

/-- The site with setpoint depths `x`, `y` in the qubit chart: `(I + x Z + √(y² − x²) X) / 2`. -/
noncomputable def site (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (1 + x • Z + √(y ^ 2 - x ^ 2) • X)

theorem site_eq (x y : ℝ) :
    site x y = !![(1 + x) / 2, √(y ^ 2 - x ^ 2) / 2; √(y ^ 2 - x ^ 2) / 2, (1 - x) / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [site, Z, X] <;> ring

theorem site_trace (x y : ℝ) : trace (site x y) = 1 := by
  rw [site_eq, trace_fin_two]; simp; ring

/-- 5. The eigenvalues of `site x y` are `(1 ± y)/2`: its characteristic polynomial. -/
theorem site_charpoly {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (t : ℝ) :
    det (t • (1 : Matrix (Fin 2) (Fin 2) ℝ) - site x y) = (t - (1 + y) / 2) * (t - (1 - y) / 2) := by
  have hs : √(y ^ 2 - x ^ 2) ^ 2 = y ^ 2 - x ^ 2 := Real.sq_sqrt (by nlinarith)
  rw [site_eq, det_fin_two]
  simp
  linear_combination (-1 / 4 : ℝ) * hs

/-- 5. The fold sends the site `(x, y)` to the site `(x, x)`. -/
theorem fold_site (x y : ℝ) : fold (site x y) = site x x := by
  rw [fold_eq, site_eq, site_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end ObeliskV6.Analysis.FoldBit
