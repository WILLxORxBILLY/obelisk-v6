import Obelisk.Geometry

/-! # The two domains and their boundary

Lean core only. Uses plus, minus and order.

Source: obelisk-v5 `Obelisk/DomainBoundary.lean` (main, cfbdb4f), unchanged below this header,
except that `apex_limit_of_both_domains` (squared distance) is in `Obelisk/Readings/Distance.lean`.

Section numbers marked “fields” refer to the retired v3 `canon/fields.md`.
Their use here follows [the v3 source at 60077f1](https://github.com/WILLxORxBILLY/obelisk-v3/blob/60077f138e0fb75b26fc4d6f2fd8c9fb764306e5/lean/Canon/Obelisk/Fields.lean). -/

namespace Obelisk
open Lean.Grind

variable {α Θ : Type} [CommRing α] [LE α] [LT α]

/-- The full boundary, including the point `A`. -/
def InGamma (p : Pt α Θ) : Prop := p.r = 1 - p.h ∧ 0 ≤ p.h ∧ p.h ≤ 1

variable [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- fields 2.2, item 1: `C` is the union of the interior domain and `Γ`. -/
theorem inCone_iff_interior_or_gamma (p : Pt α Θ) : InCone p ↔ (InInterior p ∨ InGamma p) := by
  simp only [InCone, InInterior, InGamma]; grind

/-- fields 2.2, item 1: that union is disjoint. -/
theorem interior_gamma_disjoint (p : Pt α Θ) : ¬ (InInterior p ∧ InGamma p) := by
  simp only [InInterior, InGamma]; grind

/-- fields 2.2, item 2: the interior domain and the cell domain have no point in common. -/
theorem interior_cellDomain_disjoint (p : Pt α Θ) : ¬ (InInterior p ∧ InCellDomain p) := by
  simp only [InInterior, InCellDomain]; grind

/-- fields 2.2, item 2: the cell domain meets `C` exactly in the points of `Γ` below the point
`A`. -/
theorem cellDomain_inter_cone (p : Pt α Θ) : (InCellDomain p ∧ InCone p) ↔ OnLateralInterface p := by
  simp only [InCellDomain, InCone, OnLateralInterface]; grind

/-- fields 2.2, item 2: those points are the cells with `d = 0`. -/
theorem inGamma0_iff_cell_departure_zero (p : Pt α Θ) :
    OnLateralInterface p ↔ (InCellDomain p ∧ departure p = 0) := by
  simp only [OnLateralInterface, InCellDomain, departure]; grind

/-! #### fields 2.2, item 3 and fields 2.4: approach to `Γ` and to the point `A` -/

/-- fields 2.2, item 3: next to every point of `Γ` below the point `A` there are interior
points. For `0 < ε ≤ r`, the point with the same `θ` and `h` and radius `r - ε` is interior. -/
theorem interior_points_near_gamma0 (p : Pt α Θ) (hp : OnLateralInterface p) (ε : α) (h0 : 0 < ε)
    (h1 : ε ≤ p.r) : InInterior (⟨p.r - ε, p.θ, p.h⟩ : Pt α Θ) := by
  simp only [OnLateralInterface, InInterior] at *; grind

/-- fields 2.2, item 3 and 2.4: the point `A` is on `Γ` and belongs to neither domain. -/
theorem apex_on_gamma_in_neither_domain (p : Pt α Θ) (hp : p.r = 0 ∧ p.h = 1) :
    InGamma p ∧ ¬ InInterior p ∧ ¬ InCellDomain p := by
  simp only [InGamma, InInterior, InCellDomain] at *; grind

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
    ((InCellDomain p ∧ ¬ OnLateralInterface p) → 0 < departure p) ∧
    (InInterior p → 0 < 1 - p.h - p.r) := by
  simp only [InCellDomain, OnLateralInterface, InInterior, departure]; grind

/-- Item 4: at a centerline point below the point `A`, `r = 0, h < 1`, the formula gives radius
`1 - h > 0` at height exactly `1`. That is neither a cell nor an interior point. -/
theorem swap_centerline_leaves_domains (p : Pt α Θ) (hr : p.r = 0) (h1 : p.h < 1) :
    0 < (swap p).r ∧ (swap p).h = 1 ∧ ¬ InCellDomain (swap p) ∧ ¬ InInterior (swap p) := by
  simp only [swap, InCellDomain, InInterior]; grind

/-- A centerline point below the point `A` is in none of `E°`, `I°`, `Γ₀`. -/
theorem centerline_in_no_domain (p : Pt α Θ) (hr : p.r = 0) (h1 : p.h < 1) :
    ¬ InStrictExterior p ∧ ¬ InStrictInterior p ∧ ¬ OnLateralInterface p := by
  simp only [InStrictExterior, InStrictInterior, OnLateralInterface]; grind

end Obelisk
