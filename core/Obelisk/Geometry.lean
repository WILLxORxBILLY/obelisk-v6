import Obelisk.Primitives

/-!
# Geometry derived from the invariants

Lean core only. Uses plus, minus, times and order; no distance, angle or measure.

Consequences of `Obelisk/Primitives.lean`: the swap `Φ` of the two setpoints, the departure
`d = r + h - 1`, equal arms, the cell domain `0 ≤ h < 1`, `1 - h ≤ r ≤ 1`, and the exchange of
the strict exterior and strict interior by `Φ`.

Source: obelisk-v5 `Obelisk/Geometry.lean` (main, cfbdb4f). Statements and proofs unchanged,
except: the statements about squared distance are now in `Obelisk/Readings/Distance.lean`;
`strict_exterior_order` and `apex_in_cone` keep only their order parts here; three comment lines
are reworded.
-/
namespace Obelisk

open Lean.Grind

section DerivedDefinitions
variable {α : Type} {Θ : Type} [CommRing α] [LE α] [LT α]

/-- Explicit coordinate bounds derived from two-setpoint admissibility (`0 ≤ h < 1`, `1 - h ≤ r ≤ 1`). -/
def InCellDomain (p : Pt α Θ) : Prop := 0 ≤ p.h ∧ p.h < 1 ∧ 1 - p.h ≤ p.r ∧ p.r ≤ 1

/-- Exterior cells off the boundary (`1 - h < r ≤ 1`, positive departure). -/
def InStrictExterior (p : Pt α Θ) : Prop := 0 ≤ p.h ∧ p.h < 1 ∧ 1 - p.h < p.r ∧ p.r ≤ 1

/-- Meridional reflection `Φ(r, θ, h) = (1 - h, θ, 1 - r)` across `r + h = 1`. -/
def swap (p : Pt α Θ) : Pt α Θ := ⟨1 - p.h, p.θ, 1 - p.r⟩

/-- Common signed coordinate displacement `d = r + h - 1` along either arm. -/
def departure (p : Pt α Θ) : α := p.r + p.h - 1

/-- Radial displacement `r - r(P_r)` from the radial setpoint. -/
def radialArm (p : Pt α Θ) : α := p.r - (radialSetpoint p).r

/-- Vertical displacement `h - h(P_v)` from the vertical setpoint. -/
def verticalArm (p : Pt α Θ) : α := p.h - (verticalSetpoint p).h

end DerivedDefinitions

section Algebra
variable {α : Type} {Θ : Type} [CommRing α]

/-- Radial arm length equals signed departure `r + h - 1`. -/
theorem radialArm_eq_departure (p : Pt α Θ) : radialArm p = departure p := by
  simp only [radialArm, radialSetpoint, departure]; grind

/-- Vertical arm length equals signed departure `r + h - 1`. -/
theorem verticalArm_eq_departure (p : Pt α Θ) : verticalArm p = departure p := by
  simp only [verticalArm, verticalSetpoint, departure]; grind

/-- Every site has equal horizontal and vertical displacement to the boundary line `r = 1 - h`. -/
theorem arms_equal (p : Pt α Θ) : radialArm p = verticalArm p := by
  rw [radialArm_eq_departure, verticalArm_eq_departure]

/-- Departure vanishes iff the point lies on the boundary line `r = 1 - h`. -/
theorem departure_eq_zero_iff (p : Pt α Θ) : departure p = 0 ↔ p.r = 1 - p.h := by
  simp only [departure]; grind

/-- Meridional reflection `Φ` is an involution (`Φ(Φ(P)) = P`). -/
theorem swap_involutive (p : Pt α Θ) : swap (swap p) = p := by
  cases p; simp only [swap, Pt.mk.injEq]; grind

/-- Meridional reflection `Φ` negates signed departure `d`. -/
theorem swap_departure (p : Pt α Θ) : departure (swap p) = -departure p := by
  simp only [swap, departure]; grind

/-- `(P, P_r, Φ(P), P_v)` forms an axis-aligned meridional square of side `d`, with `Φ` exchanging setpoints. -/
theorem meridian_square (p : Pt α Θ) :
    radialSetpoint (swap p) = verticalSetpoint p ∧
    verticalSetpoint (swap p) = radialSetpoint p ∧
    (swap p).r = (radialSetpoint p).r ∧
    (swap p).h = (verticalSetpoint p).h ∧
    (radialSetpoint p).r - (swap p).r = 0 ∧
    (radialSetpoint p).h - (swap p).h = departure p ∧
    (verticalSetpoint p).r - (swap p).r = departure p ∧
    (verticalSetpoint p).h - (swap p).h = 0 := by
  simp only [swap, radialSetpoint, verticalSetpoint, departure, Pt.mk.injEq]; grind

end Algebra

section Order
variable {α : Type} {Θ : Type}
  [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- Vertical setpoint lands in the closed region `C` iff `0 ≤ r ≤ 1` (deriving the implied cylinder `r ≤ 1`). -/
theorem verticalSetpoint_valid_iff (p : Pt α Θ) :
    InCone (verticalSetpoint p) ↔ (0 ≤ p.r ∧ p.r ≤ 1) := by
  simp only [InCone, verticalSetpoint]; grind

/-- Two-setpoint admissibility holds iff `0 ≤ h < 1` and `1 - h ≤ r ≤ 1`. -/
theorem isCell_iff_inCellDomain (p : Pt α Θ) : IsCell p ↔ InCellDomain p := by
  simp only [IsCell, IsExteriorSite, TwoSetpointAdmissible, InCone, radialSetpoint,
    verticalSetpoint, InCellDomain]
  grind

/-- Every cell's arm length `d` satisfies `0 ≤ d ≤ h`. -/
theorem departure_bounds (p : Pt α Θ) (hp : IsCell p) :
    0 ≤ departure p ∧ departure p ≤ p.h := by
  rw [isCell_iff_inCellDomain] at hp
  simp only [InCellDomain, departure] at *; grind

/-- Every cell lies either on the boundary `Γ₀` (`d = 0`) or in the strict exterior (`d > 0`). -/
theorem inCellDomain_iff_split (p : Pt α Θ) :
    InCellDomain p ↔ (OnLateralInterface p ∨ InStrictExterior p) := by
  simp only [InCellDomain, OnLateralInterface, InStrictExterior]; grind

/-- `Φ` fixes `Γ₀` pointwise and bijectively exchanges strict-exterior cells with off-axis interior points. -/
theorem swap_exchanges_strict_domains (p : Pt α Θ) :
    (OnLateralInterface p → swap p = p) ∧
    (InStrictExterior p ↔ InStrictInterior (swap p)) ∧
    (InStrictInterior p ↔ InStrictExterior (swap p)) := by
  constructor
  · intro hp; cases p; simp only [OnLateralInterface, swap, Pt.mk.injEq] at *; grind
  · simp only [InStrictExterior, InStrictInterior, swap]; grind

/-- For every cell off the boundary, `0 < 1 - h < r`. -/
theorem strict_exterior_order (p : Pt α Θ) (hp : InStrictExterior p) :
    0 < 1 - p.h ∧ 1 - p.h < p.r := by
  simp only [InStrictExterior] at hp
  exact ⟨by grind, by grind⟩

/-- Strict-exterior cells exist (`(3/4, 1/2)` has positive departure `1/4`). -/
theorem strictExterior_nonempty : ∃ p : Pt Rat Unit, InStrictExterior p :=
  ⟨sampleCell, by simp only [InStrictExterior, sampleCell]; grind⟩

/-- Every cell is off the axis: `r ≥ 1 - h > 0`. There is no uniform gap: cells come arbitrarily
close to the point `A`. -/
theorem cell_off_axis (p : Pt α Θ) (hp : IsCell p) :
    0 < 1 - p.h ∧ 1 - p.h ≤ p.r ∧ 0 < p.r := by
  rw [isCell_iff_inCellDomain] at hp
  simp only [InCellDomain] at hp
  exact ⟨by grind, hp.2.2.1, by grind⟩

end Order

section ApexAndDomains
variable {α : Type} {Θ : Type}
  [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- The point `A` lies in the closed region `C`. -/
theorem apex_in_cone (θ : Θ) : InCone (apex θ : Pt α Θ) := by
  simp only [InCone, apex]; grind

/-- The interior field domain lies in the closed region `C`, contains the off-axis interior, and shares no
point with the exterior sites. The two field domains are distinct. -/
theorem interior_domain (p : Pt α Θ) :
    (InStrictInterior p → InInterior p) ∧ (InInterior p → InCone p) ∧
    (InInterior p → ¬ IsExteriorSite p) := by
  simp only [InStrictInterior, InInterior, InCone, IsExteriorSite]; grind

/-- The axis below the point `A` lies in the interior domain. -/
theorem axis_in_interior (θ : Θ) (h : α) (h0 : 0 ≤ h) (h1 : h < 1) :
    InInterior (⟨0, θ, h⟩ : Pt α Θ) := by
  simp only [InInterior]; grind

/-- The point `A` belongs to neither field domain. -/
theorem apex_in_neither_domain (θ : Θ) :
    ¬ InInterior (apex θ : Pt α Θ) ∧ ¬ IsExteriorSite (apex θ : Pt α Θ) := by
  simp only [InInterior, IsExteriorSite, apex]; grind

end ApexAndDomains

section PathLength
variable {α : Type} {Θ : Type} [CommRing α]

/-- Moving down by `a` and inward by `b` lowers the departure by `a + b`: with the boundary written in its own unit, both
kinds of step cost the same. -/
theorem departure_after_moves (p : Pt α Θ) (a b : α) :
    departure (⟨p.r - b, p.θ, p.h - a⟩ : Pt α Θ) = departure p - (a + b) := by
  simp only [departure]; grind

/-- So a path of down and inward moves reaches the boundary exactly when its total length equals
the departure, whatever the mix. This is why a cell's arrival step is its endpoint separation. -/
theorem reaches_surface_iff (p : Pt α Θ) (a b : α) :
    departure (⟨p.r - b, p.θ, p.h - a⟩ : Pt α Θ) = 0 ↔ a + b = departure p := by
  rw [departure_after_moves]; grind

end PathLength

end Obelisk
