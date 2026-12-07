
/-! **Carried into v6** from obelisk-v3 `lean/Canon/Obelisk/Geometry.lean` (Lean 4.34, Mathlib v4.34.0). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels such as `R-026` are v3's. -/

/-
Obelisk Stage 3, Slice 1: `canon/geometry.md` sections 3 to 6.4, order and algebra only.

Lean 4.34.0 core, no dependencies.

How the canonical objects are represented:

* Coordinates. `r` and `h` range over an arbitrary linearly ordered commutative ring `α`.
  The real numbers are one such ring, so every theorem here specializes to them. The real
  numbers themselves are not constructed in Lean core and are not used.
* Angle. `θ` ranges over an arbitrary type `Θ`. The setpoints never change `θ`, so nothing
  here depends on what an angle is. The convention `θ ∈ [0, 2π)` and the centerline
  degeneracy (geometry 2.5) are not formalized in this file.
* Distances. Lengths along one coordinate direction are coordinate differences, and squared
  Euclidean lengths in a half-plane of constant `θ` are sums of squares. No square root is
  used.

Not covered here: the limits in geometry 6.2, and anything about continuity or volume.
-/

namespace ObeliskV3

open Lean.Grind

/-- A coordinate triple `(r, θ, h)` (geometry 1.2). -/
structure Pt (α : Type) (Θ : Type) where
  r : α
  θ : Θ
  h : α

/-! ### Definitions -/

section Definitions

variable {α : Type} {Θ : Type} [CommRing α] [LE α] [LT α]

/-- Apex-depth coordinate `D(h) = 1 - h` (geometry 2.1). -/
def D (h : α) : α := 1 - h

/-- The canonical solid cone `C` (geometry 2.2). -/
def InCone (p : Pt α Θ) : Prop := 0 ≤ p.h ∧ p.h ≤ 1 ∧ 0 ≤ p.r ∧ p.r ≤ 1 - p.h

/-- The conical surface: the points of `C` with `r = 1 - h` (geometry 2.2). -/
def OnConicalSurface (p : Pt α Θ) : Prop := InCone p ∧ p.r = 1 - p.h

/-- An exterior site (geometry 3.1): `0 ≤ h < 1` and `r ≥ 1 - h`. -/
def IsExteriorSite (p : Pt α Θ) : Prop := 0 ≤ p.h ∧ p.h < 1 ∧ 1 - p.h ≤ p.r

/-- The radial setpoint `P_r = (1 - h, θ, h)` (geometry 4.1). -/
def radialSetpoint (p : Pt α Θ) : Pt α Θ := ⟨1 - p.h, p.θ, p.h⟩

/-- The vertical setpoint `P_v = (r, θ, 1 - r)` (geometry 4.1). -/
def verticalSetpoint (p : Pt α Θ) : Pt α Θ := ⟨p.r, p.θ, 1 - p.r⟩

/-- Both setpoints are valid, that is, both are points of `C` (geometry 4.1, 4.2). -/
def TwoSetpointAdmissible (p : Pt α Θ) : Prop :=
  InCone (radialSetpoint p) ∧ InCone (verticalSetpoint p)

/-- A cell: an exterior site that satisfies two-setpoint admissibility (geometry 4.4). -/
def IsCell (p : Pt α Θ) : Prop := IsExteriorSite p ∧ TwoSetpointAdmissible p

/-- The explicit form of the cell domain (geometry 4.4): `0 ≤ h < 1`, `1 - h ≤ r ≤ 1`. -/
def InCellDomain (p : Pt α Θ) : Prop := 0 ≤ p.h ∧ p.h < 1 ∧ 1 - p.h ≤ p.r ∧ p.r ≤ 1

/-- Departure `d = r + h - 1` (geometry 4.6). -/
def departure (p : Pt α Θ) : α := p.r + p.h - 1

/-- Signed length of the radial arm: the radial coordinate of `P` minus that of `P_r`. -/
def radialArm (p : Pt α Θ) : α := p.r - (radialSetpoint p).r

/-- Signed length of the vertical arm: the height of `P` minus that of `P_v`. -/
def verticalArm (p : Pt α Θ) : α := p.h - (verticalSetpoint p).h

end Definitions

/-! ### Identities that use no order -/

section Algebra

variable {α : Type} {Θ : Type} [CommRing α]

/-- geometry 4.1: the radial setpoint keeps `θ` and `h`. -/
theorem radialSetpoint_keeps_θ_h (p : Pt α Θ) :
    (radialSetpoint p).θ = p.θ ∧ (radialSetpoint p).h = p.h := ⟨rfl, rfl⟩

/-- geometry 4.1: the vertical setpoint keeps `r` and `θ`. -/
theorem verticalSetpoint_keeps_r_θ (p : Pt α Θ) :
    (verticalSetpoint p).r = p.r ∧ (verticalSetpoint p).θ = p.θ := ⟨rfl, rfl⟩

/-- geometry 4.5: the radial arm has length `r + h - 1`. -/
theorem radialArm_eq_departure (p : Pt α Θ) : radialArm p = departure p := by
  simp only [radialArm, radialSetpoint, departure]; grind

/-- geometry 4.5: the vertical arm has length `r + h - 1`. -/
theorem verticalArm_eq_departure (p : Pt α Θ) : verticalArm p = departure p := by
  simp only [verticalArm, verticalSetpoint, departure]; grind

/-- geometry 4.5: the two arms have the same length. -/
theorem arms_equal (p : Pt α Θ) : radialArm p = verticalArm p := by
  rw [radialArm_eq_departure, verticalArm_eq_departure]

/-- geometry 4.5: in the half-plane of constant `θ`, the displacement from `P_r` to `P` is
`(d, 0)` and the displacement from `P_v` to `P` is `(0, d)`. -/
theorem arm_displacements (p : Pt α Θ) :
    p.r - (radialSetpoint p).r = departure p ∧ p.h - (radialSetpoint p).h = 0 ∧
    p.r - (verticalSetpoint p).r = 0 ∧ p.h - (verticalSetpoint p).h = departure p := by
  simp only [radialSetpoint, verticalSetpoint, departure]; grind

/-- geometry 4.5: the two arm displacements have zero dot product, so the arms are
perpendicular whenever their common length is not zero. -/
theorem arms_orthogonal (p : Pt α Θ) :
    (p.r - (radialSetpoint p).r) * (p.r - (verticalSetpoint p).r) +
      (p.h - (radialSetpoint p).h) * (p.h - (verticalSetpoint p).h) = 0 := by
  simp only [radialSetpoint, verticalSetpoint]; grind

/-- geometry 4.5: both arms have squared Euclidean length `d²`. -/
theorem arms_sq_length (p : Pt α Θ) :
    (p.r - (radialSetpoint p).r) ^ 2 + (p.h - (radialSetpoint p).h) ^ 2 = departure p ^ 2 ∧
    (p.r - (verticalSetpoint p).r) ^ 2 + (p.h - (verticalSetpoint p).h) ^ 2 = departure p ^ 2 := by
  simp only [radialSetpoint, verticalSetpoint, departure]; grind

/-- geometry 4.6: `d = r - (1 - h) = r - D(h)`. -/
theorem departure_eq_r_sub_D (p : Pt α Θ) :
    departure p = p.r - (1 - p.h) ∧ departure p = p.r - D p.h := by
  simp only [departure, D]; grind

/-- geometry 6.3: `d = h` is the largest departure at that height, reached exactly at
`r = 1`. -/
theorem departure_eq_height_iff (p : Pt α Θ) : departure p = p.h ↔ p.r = 1 := by
  simp only [departure]; grind

/-- geometry 6.4: `d = 0` exactly when `r = 1 - h`. -/
theorem departure_eq_zero_iff (p : Pt α Θ) : departure p = 0 ↔ p.r = 1 - p.h := by
  simp only [departure]; grind

end Algebra

/-! ### Statements that use the order -/

section Order

variable {α : Type} {Θ : Type}
  [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- geometry 3.2: every exterior site has `D > 0` and `r > 0`, so it is off the centerline. -/
theorem exteriorSite_off_centerline (p : Pt α Θ) (hp : IsExteriorSite p) :
    0 < D p.h ∧ 0 < p.r := by
  simp only [IsExteriorSite, D] at *; grind

/-- geometry 3.3: a point with `r < 1 - h` is not an exterior site. -/
theorem interior_not_exteriorSite (p : Pt α Θ) (hr : p.r < 1 - p.h) : ¬ IsExteriorSite p := by
  simp only [IsExteriorSite]; grind

/-- geometry 4.3, step 1: the radial setpoint of an exterior site is on the conical surface,
so it is always valid. -/
theorem radialSetpoint_valid (p : Pt α Θ) (hp : IsExteriorSite p) :
    OnConicalSurface (radialSetpoint p) := by
  simp only [IsExteriorSite, OnConicalSurface, InCone, radialSetpoint] at *; grind

/-- geometry 4.3, step 2: the vertical setpoint belongs to `C` exactly when `0 ≤ r ≤ 1`. -/
theorem verticalSetpoint_valid_iff (p : Pt α Θ) :
    InCone (verticalSetpoint p) ↔ (0 ≤ p.r ∧ p.r ≤ 1) := by
  simp only [InCone, verticalSetpoint]; grind

/-- geometry 4.3, step 2: when the vertical setpoint is valid it is on the conical surface. -/
theorem verticalSetpoint_on_surface (p : Pt α Θ) (hv : InCone (verticalSetpoint p)) :
    OnConicalSurface (verticalSetpoint p) := by
  simp only [OnConicalSurface, InCone, verticalSetpoint] at *; grind

/-- geometry 4.3: for an exterior site, both setpoints belong to `C` if and only if
`1 - h ≤ r ≤ 1`. -/
theorem radial_admissibility_bound (p : Pt α Θ) (hp : IsExteriorSite p) :
    TwoSetpointAdmissible p ↔ (1 - p.h ≤ p.r ∧ p.r ≤ 1) := by
  simp only [IsExteriorSite, TwoSetpointAdmissible, InCone, radialSetpoint,
    verticalSetpoint] at *
  grind

/-- geometry 4.3: hence `0 < r ≤ 1` for an admissible exterior site. -/
theorem admissible_radius_range (p : Pt α Θ) (hp : IsExteriorSite p)
    (ha : TwoSetpointAdmissible p) : 0 < p.r ∧ p.r ≤ 1 := by
  simp only [IsExteriorSite, TwoSetpointAdmissible, InCone, radialSetpoint,
    verticalSetpoint] at *
  grind

/-- geometry 4.2, 4.3: a site with `r > 1` has an invalid vertical setpoint, whose height
`1 - r` is below the base. -/
theorem verticalSetpoint_invalid_beyond_unit_radius (p : Pt α Θ) (hr : 1 < p.r) :
    (verticalSetpoint p).h < 0 ∧ ¬ InCone (verticalSetpoint p) := by
  simp only [InCone, verticalSetpoint]; grind

/-- geometry 4.4: the cells are exactly the points of the explicit cell domain. -/
theorem isCell_iff_inCellDomain (p : Pt α Θ) : IsCell p ↔ InCellDomain p := by
  simp only [IsCell, IsExteriorSite, TwoSetpointAdmissible, InCone, radialSetpoint,
    verticalSetpoint, InCellDomain]
  grind

/-- geometry 4.4: no location with `r > 1` is a cell. -/
theorem no_cell_beyond_unit_radius (p : Pt α Θ) (hr : 1 < p.r) : ¬ IsCell p := by
  rw [isCell_iff_inCellDomain]; simp only [InCellDomain]; grind

/-- geometry 3.1, 6.2: no location with `h = 1` is a cell. -/
theorem no_cell_at_apex_level (p : Pt α Θ) (hh : p.h = 1) : ¬ IsCell p := by
  rw [isCell_iff_inCellDomain]; simp only [InCellDomain]; grind

/-- geometry 4.5: for a cell the common arm length is not negative. -/
theorem arm_nonneg (p : Pt α Θ) (hp : IsCell p) : 0 ≤ radialArm p ∧ 0 ≤ verticalArm p := by
  rw [isCell_iff_inCellDomain] at hp
  simp only [InCellDomain, radialArm, verticalArm, radialSetpoint, verticalSetpoint] at *
  grind

/-- geometry 5.1: for every cell, `0 ≤ d ≤ h`. -/
theorem departure_bounds (p : Pt α Θ) (hp : IsCell p) :
    0 ≤ departure p ∧ departure p ≤ p.h := by
  rw [isCell_iff_inCellDomain] at hp
  simp only [InCellDomain, departure] at *; grind

/-- geometry 5.2: at `h = 0` a cell has `r = 1` and `d = 0`. -/
theorem base_closure (p : Pt α Θ) (hp : IsCell p) (hh : p.h = 0) :
    p.r = 1 ∧ departure p = 0 := by
  rw [isCell_iff_inCellDomain] at hp
  simp only [InCellDomain, departure] at *; grind

/-- geometry 6.1: at `h = 0` the cell is `(1, θ, 0)` and `P_r = P_v = P`. -/
theorem edge_base (p : Pt α Θ) (hp : IsCell p) (hh : p.h = 0) :
    p = ⟨1, p.θ, 0⟩ ∧ radialSetpoint p = p ∧ verticalSetpoint p = p := by
  rw [isCell_iff_inCellDomain] at hp
  cases p
  simp only [InCellDomain, radialSetpoint, verticalSetpoint, Pt.mk.injEq] at *
  grind

/-- geometry 6.3: for `0 ≤ h < 1` the site `(1, θ, h)` is a cell, `P_v = (1, θ, 0)`,
`P_r = (1 - h, θ, h)` and `d = h`. -/
theorem edge_outerBound (θ : Θ) (h : α) (h0 : 0 ≤ h) (h1 : h < 1) :
    IsCell (⟨1, θ, h⟩ : Pt α Θ) ∧
    verticalSetpoint (⟨1, θ, h⟩ : Pt α Θ) = ⟨1, θ, 0⟩ ∧
    radialSetpoint (⟨1, θ, h⟩ : Pt α Θ) = ⟨1 - h, θ, h⟩ ∧
    departure (⟨1, θ, h⟩ : Pt α Θ) = h := by
  rw [isCell_iff_inCellDomain]
  simp only [InCellDomain, radialSetpoint, verticalSetpoint, departure, Pt.mk.injEq]
  grind

/-- geometry 6.4: for `0 ≤ h < 1` the site `(1 - h, θ, h)` is a cell and a point of `C`,
`d = 0` and `P_r = P_v = P`. -/
theorem edge_conicalSurface (θ : Θ) (h : α) (h0 : 0 ≤ h) (h1 : h < 1) :
    IsCell (⟨1 - h, θ, h⟩ : Pt α Θ) ∧
    InCone (⟨1 - h, θ, h⟩ : Pt α Θ) ∧
    departure (⟨1 - h, θ, h⟩ : Pt α Θ) = 0 ∧
    radialSetpoint (⟨1 - h, θ, h⟩ : Pt α Θ) = ⟨1 - h, θ, h⟩ ∧
    verticalSetpoint (⟨1 - h, θ, h⟩ : Pt α Θ) = ⟨1 - h, θ, h⟩ := by
  rw [isCell_iff_inCellDomain]
  simp only [InCellDomain, InCone, radialSetpoint, verticalSetpoint, departure, Pt.mk.injEq]
  grind

end Order

end ObeliskV3
