import Obelisk.Geometry

/-!
# Symmetries of the primitives: any relabelling of `θ`, and the swap

Lean core only. Uses plus, minus and order.

Nothing in `Obelisk/Primitives.lean` depends on `θ` beyond carrying it along. So any map
`g : Θ → Θ` (a rotation, a reflection, any permutation) acts on points by `θ ↦ g θ`, and:

* `relabel_inCone`, `relabel_inInterior`, `relabel_onInterface`, `relabel_isExteriorSite`,
  `relabel_isCell`: every predicate of the locked file is unchanged.
* `relabel_radialSetpoint`, `relabel_verticalSetpoint`: both setpoints move with the point.
* `relabel_apex`: `A` on meridian `θ` goes to `A` on meridian `g θ`.
* `relabel_comp`, `relabel_id`: relabellings compose like the maps of `Θ`.
* `swap_relabel`: the swap `Φ` commutes with every relabelling.

`Φ` itself is not a symmetry of the cells: it sends strict exterior cells to strict interior
points (`swap_exchanges_strict_domains`, `Obelisk/Geometry.lean`) and fixes the boundary. So the
maps that act are `θ`-relabellings, which keep each field, and `Φ`, which exchanges the two
fields and fixes their boundary; the two kinds commute.
-/
namespace Obelisk
open Lean.Grind

section Relabel
variable {α : Type} {Θ : Type} [CommRing α] [LE α] [LT α]

/-- Move a point to another meridian, keeping `r` and `h`. -/
def relabel (g : Θ → Θ) (p : Pt α Θ) : Pt α Θ := ⟨p.r, g p.θ, p.h⟩

omit [CommRing α] [LE α] [LT α] in
theorem relabel_id (p : Pt α Θ) : relabel id p = p := rfl

omit [CommRing α] [LE α] [LT α] in
theorem relabel_comp (g g' : Θ → Θ) (p : Pt α Θ) :
    relabel g (relabel g' p) = relabel (g ∘ g') p := rfl

omit [LT α] in
theorem relabel_inCone (g : Θ → Θ) (p : Pt α Θ) : InCone (relabel g p) ↔ InCone p := Iff.rfl
theorem relabel_inInterior (g : Θ → Θ) (p : Pt α Θ) :
    InInterior (relabel g p) ↔ InInterior p := Iff.rfl
theorem relabel_onInterface (g : Θ → Θ) (p : Pt α Θ) :
    OnLateralInterface (relabel g p) ↔ OnLateralInterface p := Iff.rfl
theorem relabel_isExteriorSite (g : Θ → Θ) (p : Pt α Θ) :
    IsExteriorSite (relabel g p) ↔ IsExteriorSite p := Iff.rfl

omit [LE α] [LT α] in
theorem relabel_radialSetpoint (g : Θ → Θ) (p : Pt α Θ) :
    radialSetpoint (relabel g p) = relabel g (radialSetpoint p) := rfl

omit [LE α] [LT α] in
theorem relabel_verticalSetpoint (g : Θ → Θ) (p : Pt α Θ) :
    verticalSetpoint (relabel g p) = relabel g (verticalSetpoint p) := rfl

theorem relabel_isCell (g : Θ → Θ) (p : Pt α Θ) : IsCell (relabel g p) ↔ IsCell p := Iff.rfl

omit [LE α] [LT α] in
theorem relabel_apex (g : Θ → Θ) (θ : Θ) : relabel g (apex θ : Pt α Θ) = apex (g θ) := rfl

omit [LE α] [LT α] in
/-- The swap commutes with every relabelling of `θ`. -/
theorem swap_relabel (g : Θ → Θ) (p : Pt α Θ) : swap (relabel g p) = relabel g (swap p) := rfl

end Relabel

end Obelisk
