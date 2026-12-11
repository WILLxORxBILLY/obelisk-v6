import Mathlib
import Obelisk.Primitives
import ObeliskV6.Bridges.FormBoundary
import ObeliskV6.Bridges.Information.AreaLaw
import ObeliskV6.Analysis.Information.FormTemperature

/-!
# The two-cell stabiliser temperature split: product vacua on the boundary, entangled vacua at `β = 0`

Mathlib (`ObeliskV6.Analysis.Information`). Joins `Obelisk.Primitives`,
`Bridges.FormBoundary`, `Bridges.Information.AreaLaw` (`cell_purity`), and
`Analysis.Information.FormTemperature` (`one_quantity`, `to_boundary`, `boundary_unreachable`) to
classify the single-cell reduced state `ρ₁ = ½(I + x X + z Z)` (`r² = x² + z²`, `0 ≤ r ≤ 1`, read at
`h = 0` on the meridian slice) across all `15` two-cell Lagrangian subgroups:

1. `qubit_purity_eq`: a single-cell Bloch state `ρ₁ = ½(I + x X + z Z)` (`r² = x² + z²`) has matrix
   purity `tr(ρ₁²) = (1 + r²) / 2` (`16 · tr(ρ₁²) = 8 (1 + r²)`), so:
   - purity `1` (`purity16 = 16`) holds **if and only if `r = 1`** (`purity_one_iff_boundary`),
   - purity `1/2` (`purity16 = 8`) holds **if and only if `r = 0`** (`purity_half_iff_centre`).
2. `two_cell_lagrangian_counts`: the `15` two-cell Lagrangians split into `9` product Lagrangians
   (`purity16 = 16`, `0` crossing words) and `6` entangled Lagrangians (`purity16 = 8`, `2`
   independent crossing words).
3. `product_cell_on_boundary_no_beta`: at `r = 1` (`h = 0`), the point `⟨1, θ, 0⟩` lies on the
   boundary `Γ₀` (`Obelisk.OnLateralInterface`), its remainder form `HilbertDisk.state x z` has
   `det = 0`, and `FormTemperature.boundary_unreachable` proves no interior form is dominated by
   any scalar multiple of it (`ℓ → +∞` as `r → 1⁻`, `FormTemperature.to_boundary`).
4. `entangled_cell_at_centre_beta_zero`: at `r = 0` (`h = 0`), the point `⟨0, θ, 0⟩` lies in the
   interior field (`Obelisk.InInterior`), `ρ₁ = ω = ½ I`, and `FormTemperature.one_quantity` gives
   Hilbert distance `0` and inverse temperature `β = 0`.

**The stated choice:** reading the reduced single-cell state `ρ₁` on the `h = 0` state disc of
`HilbertDisk.state x z` / `FormBoundary.Reads ⟨r, θ, 0⟩ x z`.
-/

namespace ObeliskV6.Analysis.Information.StabiliserTemperatureSplit

open Real Matrix
open ObeliskV6.Bridges.ManyCells
open ObeliskV6.Bridges.Information.AreaLaw
open ObeliskV6.Analysis.Information.HilbertDisk
open ObeliskV6.Analysis.Information.FormTemperature

noncomputable section

/-- Single-cell real Bloch density matrix `½(I + x Z + z X)`. -/
def blochDensity (x z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 + x) / 2, z / 2; z / 2, (1 - x) / 2]

/-- Matrix purity `tr(ρ₁²) = (1 + r²) / 2` when `r² = x² + z²`. -/
theorem qubit_purity_eq {x z r : ℝ} (hr : r ^ 2 = x ^ 2 + z ^ 2) :
    (blochDensity x z * blochDensity x z).trace = (1 + r ^ 2) / 2 := by
  simp only [blochDensity, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linarith

/-- For `0 ≤ r ≤ 1`, purity `1` (`16 · tr(ρ₁²) = 16`) holds iff `r = 1`. -/
theorem purity_one_iff_boundary {r : ℝ} (hr0 : 0 ≤ r) :
    (1 + r ^ 2) / 2 = 1 ↔ r = 1 := by
  constructor
  · intro h
    have hsq : r ^ 2 = 1 := by linarith
    nlinarith
  · intro h; subst h; norm_num

/-- Purity `1/2` (`16 · tr(ρ₁²) = 8`) holds iff `r = 0` (and `x = 0 ∧ z = 0` when `r² = x² + z²`). -/
theorem purity_half_iff_centre {x z r : ℝ} (hr : r ^ 2 = x ^ 2 + z ^ 2) (hr0 : 0 ≤ r) :
    ((1 + r ^ 2) / 2 = 1 / 2 ↔ r = 0) ∧ (r = 0 → x = 0 ∧ z = 0) := by
  refine ⟨⟨fun h => ?_, fun h => by subst h; norm_num⟩, fun h0 => ?_⟩
  · have hsq : r ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hsq
  · subst h0
    have hxz : x ^ 2 + z ^ 2 = 0 := by linarith
    exact ⟨by nlinarith [sq_nonneg x, sq_nonneg z], by nlinarith [sq_nonneg x, sq_nonneg z]⟩

/-- The `15` two-cell Lagrangians partition into `9` product Lagrangians (`purity16 = 16`) and
`6` entangled Lagrangians (`purity16 = 8`), for all four sign choices. -/
theorem two_cell_lagrangian_counts :
    lagrangians.length = 15 ∧
    (lagrangians.filter isProduct).length = 9 ∧
    (lagrangians.filter (fun L => !isProduct L)).length = 6 ∧
    (∀ L ∈ lagrangians, ∀ e e' : Bool,
      purity16 L e e' = if isProduct L then 16 else 8) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro L hL e e'
  have hall := cell_purity
  rw [List.all_eq_true] at hall
  have h1 := hall L hL
  rw [List.all_eq_true] at h1
  have h2 := h1 e (by cases e <;> decide)
  rw [List.all_eq_true] at h2
  have h3 := h2 e' (by cases e' <;> decide)
  exact beq_iff_eq.mp h3

/-- **Product-cell regime (`r = 1`):** at `h = 0`, `⟨1, θ, 0⟩` lies on the boundary
`Obelisk.OnLateralInterface`, `HilbertDisk.state x z` (`x² + z² = 1`) has determinant `0`, and no
multiple of it dominates `HilbertDisk.omega` (no finite inverse temperature exists). -/
theorem product_cell_on_boundary_no_beta {Θ : Type} (θ : Θ) {x z : ℝ} (h1 : x ^ 2 + z ^ 2 = 1) :
    Obelisk.OnLateralInterface (⟨(1 : ℝ), θ, (0 : ℝ)⟩ : Obelisk.Pt ℝ Θ) ∧
    (state x z).det = 0 ∧
    ∀ l : ℝ, ¬ ∀ u v : ℝ, omega.val u v ≤ l * (state x z).val u v := by
  refine ⟨⟨by norm_num, by norm_num, by ring⟩, ?_, fun l => ?_⟩
  · unfold F.det state
    dsimp only
    linarith
  · apply boundary_unreachable omega_interior
    unfold F.det state
    dsimp only
    linarith

/-- **Entangled-cell regime (`r = 0`):** at `h = 0`, `⟨0, θ, 0⟩` lies in `Obelisk.InInterior`,
`state 0 0 = omega`, and `FormTemperature.one_quantity` evaluates both Hilbert distance and inverse
temperature to `0`. -/
theorem entangled_cell_at_centre_beta_zero {Θ : Type} (θ : Θ) :
    Obelisk.InInterior (⟨(0 : ℝ), θ, (0 : ℝ)⟩ : Obelisk.Pt ℝ Θ) ∧
    hilbert (state 0 0) omega = 0 ∧
    CrossRatioInfo.logOdds 0 = 0 := by
  have hq := one_quantity (x := 0) (z := 0) (r := 0) (by ring) le_rfl (by norm_num)
  dsimp only at hq
  have hlog : CrossRatioInfo.logOdds 0 = 0 := by simp [CrossRatioInfo.logOdds]
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, ?_, hlog⟩
  rw [hq.1, hlog]

end

end ObeliskV6.Analysis.Information.StabiliserTemperatureSplit
