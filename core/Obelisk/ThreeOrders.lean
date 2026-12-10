import Obelisk.Primitives

/-!
# The two fields and the boundary as three orders of two setpoints

Lean core only. Uses plus, minus and order; no distance, angle or measure.

Read a point only through its two setpoints, as `Obelisk/Primitives.lean` defines them:
`x p` is the radius of the radial setpoint and `y p` is the radius of the vertical setpoint.
Then:

* `cell_iff`:      exterior cell (`IsCell`)            ⇔ `0 < x ≤ y ≤ 1`
* `interface_iff`: boundary (`OnLateralInterface`)     ⇔ `0 < x = y ≤ 1`
* `interior_iff`:  interior (`InInterior`)             ⇔ `0 ≤ y < x ≤ 1`

No new invariant and no edit to the locked file.
-/
namespace Obelisk.ThreeOrders
open Obelisk Lean.Grind

variable {α Θ : Type} [CommRing α]

/-- Radius of the radial setpoint: where the horizontal arm lands on the boundary. -/
def x (p : Pt α Θ) : α := (radialSetpoint p).r
/-- Radius of the vertical setpoint: where the vertical arm lands on the boundary. -/
def y (p : Pt α Θ) : α := (verticalSetpoint p).r

theorem x_eq (p : Pt α Θ) : x p = 1 - p.h := rfl
theorem y_eq (p : Pt α Θ) : y p = p.r := rfl

variable [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- A point is an exterior cell exactly when `0 < x ≤ y ≤ 1`. -/
theorem cell_iff (p : Pt α Θ) : IsCell p ↔ 0 < x p ∧ x p ≤ y p ∧ y p ≤ 1 := by
  simp only [IsCell, IsExteriorSite, TwoSetpointAdmissible, InCone, radialSetpoint,
    verticalSetpoint, x, y]
  grind

/-- A point is on the boundary exactly when `0 < x = y ≤ 1`. -/
theorem interface_iff (p : Pt α Θ) :
    OnLateralInterface p ↔ 0 < x p ∧ x p = y p ∧ x p ≤ 1 := by
  simp only [OnLateralInterface, radialSetpoint, verticalSetpoint, x, y]
  grind

/-- A point is in the interior exactly when `0 ≤ y < x ≤ 1`. -/
theorem interior_iff (p : Pt α Θ) : InInterior p ↔ 0 ≤ y p ∧ y p < x p ∧ x p ≤ 1 := by
  simp only [InInterior, radialSetpoint, verticalSetpoint, x, y]
  grind

end Obelisk.ThreeOrders
