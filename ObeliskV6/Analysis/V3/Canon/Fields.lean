/-
Obelisk Stage 3, Slice 2: `canon/fields.md` 2.1, 2.2, 2.4 and 3.1 to 3.3, order and algebra
only.

Lean 4.34.0 core, no dependencies. Representation as in `Obelisk/Geometry.lean`.

What is proved here:

* fields 2.1: `Γ` is the conical surface of geometry 2.2, apex included.
* fields 2.2, items 1 and 2: in full.
* fields 2.2, items 3 and 4: in the form of explicit points and explicit margins in the
  coordinates `(r, h)` at fixed `θ`. Item 3 becomes "for every `ε` in range there is an
  interior point (or a cell) at coordinate distance `ε`". Item 4 becomes "no interior point
  lies within the stated margin of a cell with `d > 0`", and the same with the roles
  exchanged. The word "limit", which belongs to the topology of Euclidean three-space, is
  not formalized.
* fields 2.4: the apex point is on `Γ` and in neither domain.
* fields 3.1 to 3.3: the pairing `(a, b) = (h, 1 - r)`, in full, except the limit `a → 1⁻`.

Not covered: fields 2.6 is in `Obelisk/Contraction.lean`. The statements of fields with no
mathematical content to check (1.x, 2.3, 2.5, 3.4, 4.x, 5.x) are not represented.
-/

import ObeliskV6.Analysis.V3.Canon.Geometry
import ObeliskV6.Analysis.V3.Canon.Swap

/-! **Carried into v6** from obelisk-v3 `lean/Canon/Obelisk/Fields.lean` (Lean 4.34, Mathlib v4.34.0). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels such as `R-026` are v3's. -/


namespace ObeliskV3

open Lean.Grind

/-! ### Definitions -/

section Definitions

variable {α : Type} {Θ : Type} [CommRing α] [LE α] [LT α]

/-- The shared boundary `Γ = { r = 1 - h, 0 ≤ h ≤ 1 }` (fields 2.1). -/
def InGamma (p : Pt α Θ) : Prop := p.r = 1 - p.h ∧ 0 ≤ p.h ∧ p.h ≤ 1

/-- The apex point `r = 0, h = 1` (geometry 2.2). -/
def IsApexPoint (p : Pt α Θ) : Prop := p.r = 0 ∧ p.h = 1

/-- `a = h`, the height of the radial setpoint (fields 3.1). -/
def pairA (p : Pt α Θ) : α := p.h

/-- `b = 1 - r`, the height of the vertical setpoint (fields 3.1). -/
def pairB (p : Pt α Θ) : α := 1 - p.r

/-- The range of the pairing: `0 ≤ b ≤ a < 1` (fields 3.2). -/
def InPairRange (a b : α) : Prop := 0 ≤ b ∧ b ≤ a ∧ a < 1

/-- The inverse of the pairing: `(r, h) = (1 - b, a)` at angle `θ` (fields 3.2). -/
def ofPair (a b : α) (θ : Θ) : Pt α Θ := ⟨1 - b, θ, a⟩

end Definitions

/-! ### Identities that use no order -/

section Algebra

variable {α : Type} {Θ : Type} [CommRing α]

/-- fields 3.2, item 1: the inverse map undoes the pairing. -/
theorem ofPair_pair (p : Pt α Θ) : ofPair (pairA p) (pairB p) p.θ = p := by
  cases p; simp only [ofPair, pairA, pairB, Pt.mk.injEq]; grind

/-- fields 3.2, item 1: the pairing undoes the inverse map. -/
theorem pair_ofPair (a b : α) (θ : Θ) :
    pairA (ofPair a b θ) = a ∧ pairB (ofPair a b θ) = b ∧ (ofPair a b θ).θ = θ := by
  simp only [ofPair, pairA, pairB]; grind

/-- fields 3.2, item 2: a triple `(a, b, θ)` comes from at most one point. -/
theorem pair_injective (p q : Pt α Θ) (ha : pairA p = pairA q) (hb : pairB p = pairB q)
    (hθ : p.θ = q.θ) : p = q := by
  rw [← ofPair_pair p, ← ofPair_pair q, ha, hb, hθ]

/-- fields 3.2, item 2: the radial setpoint is `(1 - a, θ, a)` and the vertical setpoint is
`(1 - b, θ, b)`. -/
theorem setpoints_in_pair_coordinates (p : Pt α Θ) :
    radialSetpoint p = ⟨1 - pairA p, p.θ, pairA p⟩ ∧
    verticalSetpoint p = ⟨1 - pairB p, p.θ, pairB p⟩ := by
  cases p; simp only [radialSetpoint, verticalSetpoint, pairA, pairB, Pt.mk.injEq]; grind

/-- fields 3.2, item 3: `d = a - b`. -/
theorem departure_eq_a_sub_b (p : Pt α Θ) : departure p = pairA p - pairB p := by
  simp only [departure, pairA, pairB]; grind

/-- fields 3.2, item 4: `a = b` exactly when `d = 0`. -/
theorem pairA_eq_pairB_iff (p : Pt α Θ) : pairA p = pairB p ↔ departure p = 0 := by
  simp only [departure, pairA, pairB]; grind

/-- fields 3.3: `b = 0` exactly when `r = 1`. -/
theorem pairB_eq_zero_iff (p : Pt α Θ) : pairB p = 0 ↔ p.r = 1 := by
  simp only [pairB]; grind

/-- fields 2.2, item 3: the interior point `(0, θ, 1 - ε)` is at squared Euclidean distance
`ε²` from the apex point. -/
theorem centerline_point_sq_dist_to_apex (θ : Θ) (ε : α) :
    (⟨0, θ, 1 - ε⟩ : Pt α Θ).r ^ 2 + (1 - (⟨0, θ, 1 - ε⟩ : Pt α Θ).h) ^ 2 = ε ^ 2 := by
  grind

/-- fields 2.2, item 3: the cell `(ε, θ, 1 - ε)` is at squared Euclidean distance `2ε²` from
the apex point. -/
theorem surface_point_sq_dist_to_apex (θ : Θ) (ε : α) :
    (⟨ε, θ, 1 - ε⟩ : Pt α Θ).r ^ 2 + (1 - (⟨ε, θ, 1 - ε⟩ : Pt α Θ).h) ^ 2 = 2 * ε ^ 2 := by
  grind

end Algebra

/-! ### Statements that use the order -/

section Order

variable {α : Type} {Θ : Type}
  [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-! #### fields 2.1 and 2.2, items 1 and 2 -/

/-- fields 2.1: `Γ` is the conical surface of geometry 2.2, with the apex point included. -/
theorem inGamma_iff_onConicalSurface (p : Pt α Θ) : InGamma p ↔ OnConicalSurface p := by
  simp only [InGamma, OnConicalSurface, InCone]; grind

/-- fields 2.1: the points of `Γ` below the apex point are `Γ₀` of geometry 6.5. -/
theorem inGamma0_iff_inGamma_below_apex (p : Pt α Θ) : InGamma0 p ↔ (InGamma p ∧ p.h < 1) := by
  simp only [InGamma0, InGamma]; grind

/-- fields 2.2, item 1: `C` is the union of the interior domain and `Γ`. -/
theorem inCone_iff_interior_or_gamma (p : Pt α Θ) : InCone p ↔ (InInterior p ∨ InGamma p) := by
  simp only [InCone, InInterior, InGamma]; grind

/-- fields 2.2, item 1: that union is disjoint. -/
theorem interior_gamma_disjoint (p : Pt α Θ) : ¬ (InInterior p ∧ InGamma p) := by
  simp only [InInterior, InGamma]; grind

/-- fields 2.2, item 2: the interior domain and the cell domain have no point in common. -/
theorem interior_cellDomain_disjoint (p : Pt α Θ) : ¬ (InInterior p ∧ InCellDomain p) := by
  simp only [InInterior, InCellDomain]; grind

/-- fields 2.2, item 2: the cell domain meets `C` exactly in the points of `Γ` below the apex
point. -/
theorem cellDomain_inter_cone (p : Pt α Θ) : (InCellDomain p ∧ InCone p) ↔ InGamma0 p := by
  simp only [InCellDomain, InCone, InGamma0]; grind

/-- fields 2.2, item 2: those points are the cells with `d = 0`. -/
theorem inGamma0_iff_cell_departure_zero (p : Pt α Θ) :
    InGamma0 p ↔ (InCellDomain p ∧ departure p = 0) := by
  simp only [InGamma0, InCellDomain, departure]; grind

/-! #### fields 2.2, item 3 and fields 2.4: approach to `Γ` and to the apex point -/

/-- fields 2.2, item 3: next to every point of `Γ` below the apex point there are interior
points. For `0 < ε ≤ r`, the point with the same `θ` and `h` and radius `r - ε` is interior. -/
theorem interior_points_near_gamma0 (p : Pt α Θ) (hp : InGamma0 p) (ε : α) (h0 : 0 < ε)
    (h1 : ε ≤ p.r) : InInterior (⟨p.r - ε, p.θ, p.h⟩ : Pt α Θ) := by
  simp only [InGamma0, InInterior] at *; grind

/-- fields 2.2, item 3 and 2.4: the apex point is on `Γ` and belongs to neither domain. -/
theorem apex_on_gamma_in_neither_domain (p : Pt α Θ) (hp : IsApexPoint p) :
    InGamma p ∧ ¬ InInterior p ∧ ¬ InCellDomain p := by
  simp only [IsApexPoint, InGamma, InInterior, InCellDomain] at *; grind

/-- fields 2.2, item 3: for `0 < ε ≤ 1` the centerline point `(0, θ, 1 - ε)` is interior. -/
theorem interior_points_near_apex (θ : Θ) (ε : α) (h0 : 0 < ε) (h1 : ε ≤ 1) :
    InInterior (⟨0, θ, 1 - ε⟩ : Pt α Θ) := by
  simp only [InInterior]; grind

/-- fields 2.2, item 3: for `0 < ε ≤ 1` the point `(ε, θ, 1 - ε)` is a cell. -/
theorem cells_near_apex (θ : Θ) (ε : α) (h0 : 0 < ε) (h1 : ε ≤ 1) :
    InCellDomain (⟨ε, θ, 1 - ε⟩ : Pt α Θ) := by
  simp only [InCellDomain]; grind

/-! #### fields 2.2, item 4: separation -/

/-- fields 2.2, item 4: a cell with `d > 0` keeps interior points away. If a point `q` is
within `e₁` below in radius and within `e₂` below in height, with `e₁ + e₂ ≤ d`, then `q` is
not interior. -/
theorem no_interior_point_near_cell_off_gamma (p q : Pt α Θ) (e₁ e₂ : α)
    (hr : p.r - e₁ < q.r) (hh : p.h - e₂ < q.h) (he : e₁ + e₂ ≤ departure p) :
    ¬ InInterior q := by
  simp only [InInterior, departure] at *; grind

/-- fields 2.2, item 4: an interior point keeps cells away. Its margin is `1 - h - r > 0`. If
a point `q` is within `e₁` above in radius and within `e₂` above in height, with
`e₁ + e₂ ≤ 1 - h - r`, then `q` is not a cell. -/
theorem no_cell_near_interior_point (p q : Pt α Θ) (e₁ e₂ : α)
    (hr : q.r < p.r + e₁) (hh : q.h < p.h + e₂) (he : e₁ + e₂ ≤ 1 - p.h - p.r) :
    ¬ InCellDomain q := by
  simp only [InCellDomain] at *; grind

/-- fields 2.2, item 4: the two margins are positive. -/
theorem separation_margins_positive (p : Pt α Θ) :
    ((InCellDomain p ∧ ¬ InGamma0 p) → 0 < departure p) ∧
    (InInterior p → 0 < 1 - p.h - p.r) := by
  simp only [InCellDomain, InGamma0, InInterior, departure]; grind

/-! #### fields 3.1 to 3.3: the pairing -/

/-- fields 3.2, item 1: the pairing sends the cell domain into `0 ≤ b ≤ a < 1`. -/
theorem pair_range_of_cell (p : Pt α Θ) (hp : InCellDomain p) :
    InPairRange (pairA p) (pairB p) := by
  simp only [InCellDomain, InPairRange, pairA, pairB] at *; grind

/-- fields 3.2, item 1: the inverse map sends `0 ≤ b ≤ a < 1` into the cell domain. -/
theorem ofPair_in_cellDomain (a b : α) (θ : Θ) (h : InPairRange a b) :
    InCellDomain (ofPair a b θ) := by
  simp only [InCellDomain, InPairRange, ofPair] at *; grind

/-- fields 3.2, item 1, as one statement: a point is a cell exactly when its pair is in
range. -/
theorem inCellDomain_iff_pair_in_range (p : Pt α Θ) :
    InCellDomain p ↔ InPairRange (pairA p) (pairB p) := by
  simp only [InCellDomain, InPairRange, pairA, pairB]; grind

/-- fields 3.2, item 2: every triple `(a, b, θ)` in range comes from a cell. -/
theorem pair_surjective (a b : α) (θ : Θ) (h : InPairRange a b) :
    ∃ p : Pt α Θ, InCellDomain p ∧ pairA p = a ∧ pairB p = b ∧ p.θ = θ :=
  ⟨ofPair a b θ, ofPair_in_cellDomain a b θ h, pair_ofPair a b θ⟩

/-- fields 3.2, item 2: both setpoints of a cell lie on `Γ` below the apex point. -/
theorem setpoints_on_gamma0 (p : Pt α Θ) (hp : InCellDomain p) :
    InGamma0 (radialSetpoint p) ∧ InGamma0 (verticalSetpoint p) := by
  simp only [InCellDomain, InGamma0, radialSetpoint, verticalSetpoint] at *; grind

omit [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] in
/-- fields 3.2, item 4: when `a = b` the cell is on `Γ` and both setpoints coincide with
it. -/
theorem pair_diagonal (p : Pt α Θ) (hp : InCellDomain p) (hab : pairA p = pairB p) :
    InGamma0 p ∧ radialSetpoint p = p ∧ verticalSetpoint p = p := by
  cases p
  simp only [InCellDomain, InGamma0, radialSetpoint, verticalSetpoint, pairA, pairB,
    Pt.mk.injEq] at *
  grind

/-- fields 3.3: `a = 0` forces `b = 0`, and the cell is the base rim point `(1, θ, 0)`. -/
theorem pairA_eq_zero (p : Pt α Θ) (hp : InCellDomain p) (ha : pairA p = 0) :
    pairB p = 0 ∧ p = ⟨1, p.θ, 0⟩ := by
  cases p
  simp only [InCellDomain, pairA, pairB, Pt.mk.injEq] at *
  grind

/-- fields 3.3: neither `a` nor `b` equals `1`, so neither setpoint is the apex point. -/
theorem pair_below_one (p : Pt α Θ) (hp : InCellDomain p) :
    pairA p < 1 ∧ pairB p < 1 ∧ ¬ IsApexPoint (radialSetpoint p) ∧
    ¬ IsApexPoint (verticalSetpoint p) := by
  simp only [InCellDomain, pairA, pairB, IsApexPoint, radialSetpoint, verticalSetpoint] at *
  grind

end Order

end ObeliskV3
