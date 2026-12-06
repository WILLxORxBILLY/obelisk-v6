import Obelisk.Primitives

/-!
# Core Cone Geometry

Immediate algebraic and order consequences of the four primitives (`Obelisk.Primitives`),
using Lean core ordered-ring arithmetic alone (`0 sorry`, zero external dependencies).
-/
namespace Obelisk

open Lean.Grind

section DerivedDefinitions
variable {α : Type} {Θ : Type} [CommRing α] [LE α] [LT α]

/-- Explicit coordinate bounds derived from two-setpoint admissibility (`0 ≤ h < 1`, `1 - h ≤ r ≤ 1`). -/
def InCellDomain (p : Pt α Θ) : Prop := 0 ≤ p.h ∧ p.h < 1 ∧ 1 - p.h ≤ p.r ∧ p.r ≤ 1

/-- Off-interface exterior cells (`1 - h < r ≤ 1`, positive departure). -/
def InStrictExterior (p : Pt α Θ) : Prop := 0 ≤ p.h ∧ p.h < 1 ∧ 1 - p.h < p.r ∧ p.r ≤ 1

/-- Meridional reflection `Φ(r, θ, h) = (1 - h, θ, 1 - r)` across `r + h = 1`. -/
def swap (p : Pt α Θ) : Pt α Θ := ⟨1 - p.h, p.θ, 1 - p.r⟩

/-- Common signed coordinate displacement `d = r + h - 1` along either arm. -/
def departure (p : Pt α Θ) : α := p.r + p.h - 1

/-- Radial displacement `r - r(P_r)` from the radial setpoint. -/
def radialArm (p : Pt α Θ) : α := p.r - (radialSetpoint p).r

/-- Vertical displacement `h - h(P_v)` from the vertical setpoint. -/
def verticalArm (p : Pt α Θ) : α := p.h - (verticalSetpoint p).h

/-- Squared 3D Euclidean distance `ρ² = r² + (1 - h)²` to the apex `(r = 0, h = 1)`. -/
def sqDistApex (p : Pt α Θ) : α := p.r ^ 2 + (1 - p.h) ^ 2

end DerivedDefinitions

section Algebra
variable {α : Type} {Θ : Type} [CommRing α]

/-- Radial arm length equals signed departure `r + h - 1`. -/
theorem radialArm_eq_departure (p : Pt α Θ) : radialArm p = departure p := by
  simp only [radialArm, radialSetpoint, departure]; grind

/-- Vertical arm length equals signed departure `r + h - 1`. -/
theorem verticalArm_eq_departure (p : Pt α Θ) : verticalArm p = departure p := by
  simp only [verticalArm, verticalSetpoint, departure]; grind

/-- Every site has equal horizontal and vertical displacement to the 45° line. -/
theorem arms_equal (p : Pt α Θ) : radialArm p = verticalArm p := by
  rw [radialArm_eq_departure, verticalArm_eq_departure]

/-- Horizontal and vertical arm vectors have zero meridional Euclidean dot product. -/
theorem arms_orthogonal (p : Pt α Θ) :
    (p.r - (radialSetpoint p).r) * (p.r - (verticalSetpoint p).r) +
      (p.h - (radialSetpoint p).h) * (p.h - (verticalSetpoint p).h) = 0 := by
  simp only [radialSetpoint, verticalSetpoint]; grind

/-- Departure vanishes iff the point lies on the 45° line `r = 1 - h`. -/
theorem departure_eq_zero_iff (p : Pt α Θ) : departure p = 0 ↔ p.r = 1 - p.h := by
  simp only [departure]; grind

/-- Meridional reflection `Φ` is an involution (`Φ(Φ(P)) = P`). -/
theorem swap_involutive (p : Pt α Θ) : swap (swap p) = p := by
  cases p; simp only [swap, Pt.mk.injEq]; grind

/-- Meridional reflection `Φ` negates signed departure `d`. -/
theorem swap_departure (p : Pt α Θ) : departure (swap p) = -departure p := by
  simp only [swap, departure]; grind

/-- Meridional reflection `Φ` is an exact 2D Euclidean isometry in each constant-`θ` half-plane. -/
theorem swap_meridional_isometry (p q : Pt α Θ) :
    ((swap p).r - (swap q).r) ^ 2 + ((swap p).h - (swap q).h) ^ 2 =
      (p.r - q.r) ^ 2 + (p.h - q.h) ^ 2 := by
  simp only [swap]; grind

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

/-- The partner diagonal `P - Φ(P)` is perpendicular to the setpoint chord `P_v - P_r`. -/
theorem axle_perp_interface (p : Pt α Θ) :
    (p.r - (swap p).r) * ((verticalSetpoint p).r - (radialSetpoint p).r) +
      (p.h - (swap p).h) * ((verticalSetpoint p).h - (radialSetpoint p).h) = 0 := by
  simp only [swap, radialSetpoint, verticalSetpoint]; grind

/-- `P` and its interior partner `Φ(P)` lie at equal squared 3D Euclidean distance from the apex. -/
theorem sqDistApex_swap (p : Pt α Θ) : sqDistApex (swap p) = sqDistApex p := by
  simp only [sqDistApex, swap]; grind

/-- Squared 3D apex distances at the setpoints equal `2(1 - h)²` at `P_r` and `2r²` at `P_v`. -/
theorem sqDistApex_setpoints (p : Pt α Θ) :
    sqDistApex (radialSetpoint p) = 2 * (1 - p.h) ^ 2 ∧
    sqDistApex (verticalSetpoint p) = 2 * p.r ^ 2 := by
  simp only [sqDistApex, radialSetpoint, verticalSetpoint]; grind

/-- Difference of squared 3D apex distances across a cell's two setpoints equals `2 d (r + 1 - h)`. -/
theorem sqDistApex_setpoint_diff (p : Pt α Θ) :
    sqDistApex (verticalSetpoint p) - sqDistApex (radialSetpoint p) =
      2 * departure p * (p.r + 1 - p.h) := by
  simp only [sqDistApex, radialSetpoint, verticalSetpoint, departure]; grind

end Algebra

section Order
variable {α : Type} {Θ : Type}
  [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- Vertical setpoint lands on the unit cone iff `0 ≤ r ≤ 1` (deriving the outer wall `r ≤ 1`). -/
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

/-- Every cell lies either on the lateral interface `Γ₀` (`d = 0`) or in the strict exterior (`d > 0`). -/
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

/-- For every off-interface cell, `0 < 1 - h < r` (volume ratio `(1 - h)/r ∈ (0, 1)`) and `ρ²(P_r) < ρ²(P_v)`. -/
theorem strict_exterior_apex_order (p : Pt α Θ) (hp : InStrictExterior p) :
    0 < 1 - p.h ∧ 1 - p.h < p.r ∧
    sqDistApex (radialSetpoint p) < sqDistApex (verticalSetpoint p) := by
  have hdiff := sqDistApex_setpoint_diff p
  simp only [InStrictExterior, departure] at *
  refine ⟨by grind, by grind, ?_⟩
  have hd : 0 < p.r + p.h - 1 := by grind
  have hsum : 0 < p.r + 1 - p.h := by grind
  have hprod : 0 < 2 * (p.r + p.h - 1) * (p.r + 1 - p.h) := by
    have h2 : (0 : α) < 2 := by grind
    exact OrderedRing.mul_pos (OrderedRing.mul_pos h2 hd) hsum
  grind

/-- Strict-exterior cells exist (`(3/4, 1/2)` has positive departure `1/4`). -/
theorem strictExterior_nonempty : ∃ p : Pt Rat Unit, InStrictExterior p :=
  ⟨sampleCell, by simp only [InStrictExterior, sampleCell]; grind⟩

/-- Every cell is off the axis: `r ≥ 1 - h > 0`. There is no uniform gap: cells come arbitrarily
close to the apex. -/
theorem cell_off_axis (p : Pt α Θ) (hp : IsCell p) :
    0 < 1 - p.h ∧ 1 - p.h ≤ p.r ∧ 0 < p.r := by
  rw [isCell_iff_inCellDomain] at hp
  simp only [InCellDomain] at hp
  exact ⟨by grind, hp.2.2.1, by grind⟩

end Order

section ApexDistance
variable {α : Type} {Θ : Type} [CommRing α]

/-- `sqDistApex` is the squared meridional distance to the point `apex`. -/
theorem sqDistApex_eq_dist_to_apex (p : Pt α Θ) :
    sqDistApex p = (p.r - (apex p.θ : Pt α Θ).r) ^ 2 + ((apex p.θ : Pt α Θ).h - p.h) ^ 2 := by
  simp only [sqDistApex, apex]; grind

end ApexDistance

section ApexAndDomains
variable {α : Type} {Θ : Type}
  [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- The apex is at distance zero from itself and lies in the closed cone. -/
theorem apex_in_cone (θ : Θ) : InCone (apex θ : Pt α Θ) ∧ sqDistApex (apex θ : Pt α Θ) = 0 := by
  simp only [InCone, sqDistApex, apex]; grind

/-- The interior field domain lies in the cone, contains the off-axis interior, and shares no
point with the exterior sites. The two field domains are distinct. -/
theorem interior_domain (p : Pt α Θ) :
    (InStrictInterior p → InInterior p) ∧ (InInterior p → InCone p) ∧
    (InInterior p → ¬ IsExteriorSite p) := by
  simp only [InStrictInterior, InInterior, InCone, IsExteriorSite]; grind

/-- The axis below the apex lies in the interior domain. -/
theorem axis_in_interior (θ : Θ) (h : α) (h0 : 0 ≤ h) (h1 : h < 1) :
    InInterior (⟨0, θ, h⟩ : Pt α Θ) := by
  simp only [InInterior]; grind

/-- The apex belongs to neither field domain. -/
theorem apex_in_neither_domain (θ : Θ) :
    ¬ InInterior (apex θ : Pt α Θ) ∧ ¬ IsExteriorSite (apex θ : Pt α Θ) := by
  simp only [InInterior, IsExteriorSite, apex]; grind

end ApexAndDomains

section PathLength
variable {α : Type} {Θ : Type} [CommRing α]

/-- Moving down by `a` and inward by `b` lowers the departure by `a + b`: on the 45° cone both
kinds of step cost the same. -/
theorem departure_after_moves (p : Pt α Θ) (a b : α) :
    departure (⟨p.r - b, p.θ, p.h - a⟩ : Pt α Θ) = departure p - (a + b) := by
  simp only [departure]; grind

/-- So a path of down and inward moves reaches the surface exactly when its total length equals
the departure, whatever the mix. This is why a cell's arrival step is its endpoint separation. -/
theorem reaches_surface_iff (p : Pt α Θ) (a b : α) :
    departure (⟨p.r - b, p.θ, p.h - a⟩ : Pt α Θ) = 0 ↔ a + b = departure p := by
  rw [departure_after_moves]; grind

end PathLength

end Obelisk
