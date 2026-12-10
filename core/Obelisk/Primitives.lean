/-!
# The invariants

Obelisk is a metric-free model of the boundary between two fields. This file states the invariants
it starts from. Every condition is an equation or an order between sums and differences: no
distance, angle or measure is put in. Points are labelled `(r, θ, h)`; `θ` names a meridian and
carries no structure.

1. The point `A` at `(r = 0, h = 1)` in every meridian.
2. The boundary `Γ`: `r = 1 - h` (`0 ≤ h ≤ 1`). Below `A` (`h < 1`) it is `Γ₀`.
3. Two fields: the interior field (`0 ≤ h < 1`, `0 ≤ r < 1 - h`; off the axis, `0 < r < 1 - h`) and
   the exterior field of sites (`0 ≤ h < 1`, `r ≥ 1 - h`). They meet along `Γ₀`.
4. Two-setpoint admissibility (`IsCell`): an exterior site is a cell when its horizontal and its
   vertical setpoint both lie in the closed region `C` (`0 ≤ h ≤ 1`, `0 ≤ r ≤ 1 - h`), which is the
   interior field, `Γ₀` and `A`.

The shape of the boundary is derived from these invariants, not assumed
(`Obelisk.ScaleGauge.contraction_invariant_is_cone`).

Carried from obelisk-v5; since then only this comment has changed. This file is hash-locked and the
gate checks its digest. Any edit requires the owner's sign-off.
-/
namespace Obelisk

open Lean.Grind

/-- Cylindrical coordinates `(r, θ, h)`. Setpoint and reflection operations preserve `θ`. -/
structure Pt (α : Type) (Θ : Type) where
  r : α
  θ : Θ
  h : α
  deriving DecidableEq, Repr

section Primitives
variable {α : Type} {Θ : Type} [CommRing α] [LE α] [LT α]

/-- Fixed geometric location of the external reference `A` in meridian `θ`: `(r = 0, h = 1)`. -/
def apex (θ : Θ) : Pt α Θ := ⟨0, θ, 1⟩

/-- Membership in the unit solid cone `C`: `0 ≤ h ≤ 1` and `0 ≤ r ≤ 1 - h`. -/
def InCone (p : Pt α Θ) : Prop := 0 ≤ p.h ∧ p.h ≤ 1 ∧ 0 ≤ p.r ∧ p.r ≤ 1 - p.h

/-- Full interior field domain `I` (including axis `r = 0`): `0 ≤ h < 1` and `0 ≤ r < 1 - h`. -/
def InInterior (p : Pt α Θ) : Prop := 0 ≤ p.h ∧ p.h < 1 ∧ 0 ≤ p.r ∧ p.r < 1 - p.h

/-- Off-axis strict interior `I \ {r = 0}`: `0 ≤ h < 1` and `0 < r < 1 - h`. -/
def InStrictInterior (p : Pt α Θ) : Prop := 0 ≤ p.h ∧ p.h < 1 ∧ 0 < p.r ∧ p.r < 1 - p.h

/-- Lateral conical interface `Γ₀` below the apex: `0 ≤ h < 1` and `r = 1 - h`. -/
def OnLateralInterface (p : Pt α Θ) : Prop := 0 ≤ p.h ∧ p.h < 1 ∧ p.r = 1 - p.h

/-- Candidate exterior site at or beyond the lateral interface, below the apex. -/
def IsExteriorSite (p : Pt α Θ) : Prop := 0 ≤ p.h ∧ p.h < 1 ∧ 1 - p.h ≤ p.r

/-- Horizontal projection onto the lateral interface at fixed `(θ, h)`. -/
def radialSetpoint (p : Pt α Θ) : Pt α Θ := ⟨1 - p.h, p.θ, p.h⟩

/-- Vertical projection onto the line `r + h = 1` at fixed `(r, θ)`. -/
def verticalSetpoint (p : Pt α Θ) : Pt α Θ := ⟨p.r, p.θ, 1 - p.r⟩

/-- Both projected setpoints belong to the finite solid cone `C`. -/
def TwoSetpointAdmissible (p : Pt α Θ) : Prop :=
  InCone (radialSetpoint p) ∧ InCone (verticalSetpoint p)

/-- An exterior site is a cell iff both orthogonal projections land on the finite cone `C`. -/
def IsCell (p : Pt α Θ) : Prop := IsExteriorSite p ∧ TwoSetpointAdmissible p

end Primitives

section Inhabitance

/-- Non-vacuity witness: the README reference cell `(r, h) = (3/4, 1/2)` is an admissible cell. -/
def sampleCell : Pt Rat Unit := ⟨3 / 4, (), 1 / 2⟩

/-- Non-vacuity witness: `(r, h) = (1/2, 1/2)` lies on the lateral interface `Γ₀`. -/
def sampleInterfacePt : Pt Rat Unit := ⟨1 / 2, (), 1 / 2⟩

/-- Non-vacuity witness: `(r, h) = (1/2, 1/4)` lies in the off-axis strict interior. -/
def sampleInteriorPt : Pt Rat Unit := ⟨1 / 2, (), 1 / 4⟩

/-- Admissible cells exist (prevents vacuous universal theorems over `IsCell`). -/
theorem isCell_nonempty : ∃ p : Pt Rat Unit, IsCell p :=
  ⟨sampleCell, by
    simp only [IsCell, IsExteriorSite, TwoSetpointAdmissible, InCone, radialSetpoint,
      verticalSetpoint, sampleCell]
    grind⟩

/-- Lateral interface points exist (prevents vacuous universal theorems over `OnLateralInterface`). -/
theorem lateralInterface_nonempty : ∃ p : Pt Rat Unit, OnLateralInterface p :=
  ⟨sampleInterfacePt, by simp only [OnLateralInterface, sampleInterfacePt]; grind⟩

/-- Off-axis interior points exist (prevents vacuous universal theorems over `InStrictInterior`). -/
theorem strictInterior_nonempty : ∃ p : Pt Rat Unit, InStrictInterior p :=
  ⟨sampleInteriorPt, by simp only [InStrictInterior, sampleInteriorPt]; grind⟩

end Inhabitance

end Obelisk
