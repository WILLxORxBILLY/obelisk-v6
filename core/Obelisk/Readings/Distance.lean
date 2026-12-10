import Obelisk.Contraction
import Obelisk.SlopeFamily

/-!
# Reading: Euclidean distance in a meridian

Lean core only. **This file adds one thing the invariants do not give:** the squared distance
`(r - r')² + (h - h')²` between two points of a meridian, with radius and height in the same
units. `Obelisk/Primitives.lean` uses plus, minus and order and names no distance. Every
statement about distance that obelisk-v5 had in `Geometry.lean`, `DomainBoundary.lean`,
`Contraction.lean` and the kept part of `SlopeFamily.lean` is here, unchanged.

* `sqDistApex`, `sqDistApex_eq_dist_to_apex`, `apex_sqDist_zero`: squared distance to `A`.
* `arms_orthogonal`, `axle_perp_interface`: two perpendicularity statements (zero dot product).
* `swap_meridional_isometry`, `sqDistApex_swap`: the swap `Φ` preserves this distance.
* `sqDistApex_setpoints`, `sqDistApex_setpoint_diff`, `strict_exterior_apex_order`: distances of
  the two setpoints to `A`.
* `apex_limit_of_both_domains`: both domains come within any distance of `A`.
* `contract_scales_sq_dist`, `contract_scales_sq_dist_to_apex`: contraction toward `A` scales it.
* `setpoint_ratio`: at slope `m`, the setpoint distances to `A` are `(1 + m²)` times the squared
  depths.
-/
namespace Obelisk

open Lean.Grind

section Definition
variable {α : Type} {Θ : Type} [CommRing α]

/-- Squared 3D Euclidean distance `ρ² = r² + (1 - h)²` to the point `A` `(r = 0, h = 1)`. -/
def sqDistApex (p : Pt α Θ) : α := p.r ^ 2 + (1 - p.h) ^ 2

/-- Horizontal and vertical arm vectors have zero meridional Euclidean dot product. -/
theorem arms_orthogonal (p : Pt α Θ) :
    (p.r - (radialSetpoint p).r) * (p.r - (verticalSetpoint p).r) +
      (p.h - (radialSetpoint p).h) * (p.h - (verticalSetpoint p).h) = 0 := by
  simp only [radialSetpoint, verticalSetpoint]; grind

/-- Meridional reflection `Φ` is an exact 2D Euclidean isometry in each constant-`θ` half-plane. -/
theorem swap_meridional_isometry (p q : Pt α Θ) :
    ((swap p).r - (swap q).r) ^ 2 + ((swap p).h - (swap q).h) ^ 2 =
      (p.r - q.r) ^ 2 + (p.h - q.h) ^ 2 := by
  simp only [swap]; grind

/-- The diagonal `P - Φ(P)` is perpendicular to the setpoint chord `P_v - P_r`. -/
theorem axle_perp_interface (p : Pt α Θ) :
    (p.r - (swap p).r) * ((verticalSetpoint p).r - (radialSetpoint p).r) +
      (p.h - (swap p).h) * ((verticalSetpoint p).h - (radialSetpoint p).h) = 0 := by
  simp only [swap, radialSetpoint, verticalSetpoint]; grind

/-- `P` and `Φ(P)` lie at equal squared 3D Euclidean distance from `A`. -/
theorem sqDistApex_swap (p : Pt α Θ) : sqDistApex (swap p) = sqDistApex p := by
  simp only [sqDistApex, swap]; grind

/-- Squared 3D distances to `A` at the setpoints equal `2(1 - h)²` at `P_r` and `2r²` at `P_v`. -/
theorem sqDistApex_setpoints (p : Pt α Θ) :
    sqDistApex (radialSetpoint p) = 2 * (1 - p.h) ^ 2 ∧
    sqDistApex (verticalSetpoint p) = 2 * p.r ^ 2 := by
  simp only [sqDistApex, radialSetpoint, verticalSetpoint]; grind

/-- Difference of squared 3D distances to `A` across a cell's two setpoints equals `2 d (r + 1 - h)`. -/
theorem sqDistApex_setpoint_diff (p : Pt α Θ) :
    sqDistApex (verticalSetpoint p) - sqDistApex (radialSetpoint p) =
      2 * departure p * (p.r + 1 - p.h) := by
  simp only [sqDistApex, radialSetpoint, verticalSetpoint, departure]; grind

/-- `sqDistApex` is the squared meridional distance to the point `apex`. -/
theorem sqDistApex_eq_dist_to_apex (p : Pt α Θ) :
    sqDistApex p = (p.r - (apex p.θ : Pt α Θ).r) ^ 2 + ((apex p.θ : Pt α Θ).h - p.h) ^ 2 := by
  simp only [sqDistApex, apex]; grind

/-- The point `A` is at distance zero from itself. -/
theorem apex_sqDist_zero (θ : Θ) : sqDistApex (apex θ : Pt α Θ) = 0 := by
  simp only [sqDistApex, apex]; grind

/-- reference 3.5: `T_c` multiplies squared Euclidean distance in a half-plane of constant
`θ` by `c²`. It is the scaling by `c`. -/
theorem contract_scales_sq_dist (c : α) (p q : Pt α Θ) :
    ((contract c p).r - (contract c q).r) ^ 2 + ((contract c p).h - (contract c q).h) ^ 2 =
      c ^ 2 * ((p.r - q.r) ^ 2 + (p.h - q.h) ^ 2) := by
  simp only [contract]; grind

/-- reference 3.5: the scaling is about the point `A`. The squared distance to the point
`A` is multiplied by `c²`. -/
theorem contract_scales_sq_dist_to_apex (c : α) (p : Pt α Θ) :
    (contract c p).r ^ 2 + (1 - (contract c p).h) ^ 2 = c ^ 2 * (p.r ^ 2 + (1 - p.h) ^ 2) := by
  simp only [contract]; grind

end Definition

section Order
variable {α : Type} {Θ : Type}
  [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- For every cell off the boundary, `0 < 1 - h < r` (volume ratio `(1 - h)/r ∈ (0, 1)`) and `ρ²(P_r) < ρ²(P_v)`. -/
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

/-- Every rational meridional ball of positive radius about the point `A` contains
a distinct interior point and a strict exterior cell at the specified azimuth. Squared distance to `A` is the
actual 3D distance squared, including on the axis. -/
theorem apex_limit_of_both_domains (θ : Θ) (ε : Rat) (pos : 0 < ε) :
    ∃ p q : Pt Rat Θ, p.θ = θ ∧ q.θ = θ ∧ InInterior p ∧ IsCell q ∧ InStrictExterior q ∧
      0 < sqDistApex p ∧ sqDistApex p < ε^2 ∧ 0 < sqDistApex q ∧ sqDistApex q < ε^2 := by
  let t := min (ε/3) (1/2 : Rat)
  have epsThird : 0 < ε/3 := (Rat.lt_div_iff (by decide +kernel)).2 (by grind)
  have halfPos : (0 : Rat)<1/2 := by decide +kernel
  have twiceHalf : (2 : Rat)*(1/2)=1 := by decide +kernel
  have ht : 0<t := by unfold t; grind
  have half : t≤1/2 := Std.min_le_right
  have double : 2*t ≤ 1 := by grind
  have ht1 : t≤1 := by grind
  have le : t≤ε/3 := Std.min_le_left
  have div := Rat.div_mul_cancel (a := ε) (b := 3) (by decide +kernel)
  have small : 3*t≤ε := by grind
  have e1 := Rat.mul_le_mul_of_nonneg_right small (show 0≤3*t by grind)
  have e2 := Rat.mul_le_mul_of_nonneg_left small (show 0≤ε by grind)
  have t2 := Lean.Grind.OrderedRing.sq_pos (a := t) (by grind)
  let q : Pt Rat Θ := ⟨2*t,θ,1-t⟩
  have exterior : InStrictExterior q := by simp only [InStrictExterior,q]; grind
  have admissible : IsCell q := (isCell_iff_inCellDomain q).2 (by simp only [InCellDomain,q]; grind)
  refine ⟨⟨0,θ,1-t⟩, q, rfl, rfl, interior_points_near_apex θ t ht ht1, admissible, exterior, ?_⟩
  simp only [sqDistApex,q]
  grind

end Order

end Obelisk

namespace Obelisk.Slope
open Lean.Grind
variable {α Θ : Type} [CommRing α]

/-- The ratio x/y of the setpoint depths is the ratio of their
distances to `A`: each squared distance is (1+m²) times the squared depth. -/
theorem setpoint_ratio (m k : α) (inv : m*k=1) (p : Pt α Θ) :
    sqDistApex (radial m p) = (1+m^2)*(1-p.h)^2 ∧
    sqDistApex (vertical k p) = (1+m^2)*(k*p.r)^2 := by
  simp only [sqDistApex, radial, vertical]; grind

end Obelisk.Slope
