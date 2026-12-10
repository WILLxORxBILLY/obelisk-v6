import Obelisk.Primitives

/-!
# The implied boundary: the cylinder `r = 1`

Lean core only. Uses plus, minus and order; no distance, angle or measure.

Nothing in `Obelisk/Primitives.lean` names a cylinder. The two-setpoint rule alone bounds every
cell:

* `radialSetpoint_inCone_iff`:   the radial setpoint lands in the closed region `C`   ⇔ `0 ≤ h ≤ 1`
* `verticalSetpoint_inCone_iff`: the vertical setpoint lands in the closed region `C` ⇔ `0 ≤ r ≤ 1`
* `cell_r_le_one`, `no_cell_beyond`: every cell has `r ≤ 1`; no point with `1 < r` is a cell
* `cylinder_is_cells`: every point with `r = 1` and `0 ≤ h < 1` is a cell

So the cells reach `r = 1` at every height and stop there.
-/
namespace Obelisk.ImpliedBoundary
open Obelisk Lean.Grind

variable {α Θ : Type} [CommRing α] [LE α] [LT α]
variable [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

theorem radialSetpoint_inCone_iff (p : Pt α Θ) :
    InCone (radialSetpoint p) ↔ 0 ≤ p.h ∧ p.h ≤ 1 := by
  simp only [InCone, radialSetpoint]; grind

theorem verticalSetpoint_inCone_iff (p : Pt α Θ) :
    InCone (verticalSetpoint p) ↔ 0 ≤ p.r ∧ p.r ≤ 1 := by
  simp only [InCone, verticalSetpoint]; grind

/-- Every cell has `r ≤ 1`. -/
theorem cell_r_le_one (p : Pt α Θ) (hp : IsCell p) : p.r ≤ 1 := by
  simp only [IsCell, IsExteriorSite, TwoSetpointAdmissible, InCone, radialSetpoint,
    verticalSetpoint] at hp
  grind

/-- No point with `1 < r` is a cell. -/
theorem no_cell_beyond (p : Pt α Θ) (hr : 1 < p.r) : ¬ IsCell p := by
  intro hp
  have := cell_r_le_one p hp
  grind

/-- A point with `r = 1` is a cell exactly when `0 ≤ h < 1`. -/
theorem cylinder_is_cells (θ : Θ) (h : α) : IsCell (⟨1, θ, h⟩ : Pt α Θ) ↔ 0 ≤ h ∧ h < 1 := by
  simp only [IsCell, IsExteriorSite, TwoSetpointAdmissible, InCone, radialSetpoint,
    verticalSetpoint]
  grind

end Obelisk.ImpliedBoundary
