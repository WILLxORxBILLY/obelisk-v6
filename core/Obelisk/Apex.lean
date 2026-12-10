import Obelisk.Geometry

/-!
# `A` is the one point of the closed region `C` in neither field

Lean core only. Uses plus, minus and order.

`InInterior` is strict and `IsExteriorSite` requires `h < 1`, so exactly one point of each
meridian of the closed region `C` lies in neither field: `r = 0`, `h = 1`. That point is `apex`.
This locates `A` from the definitions. It does not derive the reference `A`, which the locked
file supplies.

Source: obelisk-v5, branch `claude/combine-65-68`, `Obelisk/Geometry.lean`; statements unchanged.
-/
namespace Obelisk
open Lean.Grind

variable {α : Type} {Θ : Type}
variable [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

theorem cone_outside_fields_iff (p : Pt α Θ) :
    (InCone p ∧ ¬ InInterior p ∧ ¬ IsExteriorSite p) ↔ p.r = 0 ∧ p.h = 1 := by
  cases p with
  | mk r θ h =>
    simp only [InCone, InInterior, IsExteriorSite]
    grind

theorem cone_outside_fields_eq_apex (p : Pt α Θ)
    (h : InCone p ∧ ¬ InInterior p ∧ ¬ IsExteriorSite p) : p = apex p.θ := by
  have hc := (cone_outside_fields_iff p).mp h
  cases p with
  | mk r θ hv =>
    have hr : r = 0 := hc.1
    have hh : hv = 1 := hc.2
    simp only [apex, hr, hh]

end Obelisk
