/-!
# Constitutional Primitives

Only the four primitives of Obelisk v5 live in this file:
1. Fixed apex reference `A` at `(r = 0, h = 1)`.
2. Unit 45° conical interface `r = 1 - h` (`0 ≤ h ≤ 1`) in 3D cylindrical coordinates `(r, θ, h)`.
3. Two distinct field domains: strict interior `I` (`0 ≤ r < 1 - h`, off-axis `0 < r < 1 - h`) and
   candidate exterior sites (`r ≥ 1 - h`, `0 ≤ h < 1`), meeting along `Γ`.
4. Two-setpoint admissibility (`IsCell`): horizontal and vertical projections must both land on `C`.

`tools/obelisk.py` hash-locks this file. Any edit requires explicit founder sign-off.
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
