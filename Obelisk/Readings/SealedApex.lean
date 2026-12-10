import Obelisk.Geometry

/-! **Carried into v6** from obelisk-v5 `Obelisk/Bridges/SealedApex.lean` (main `cfbdb4f`). Proofs unchanged; only imports changed, and names that v6 had already defined are taken from v6. Adds a heat or wave law with a sealed boundary: harmonic modes near `A`. "Sealed" and "wall" are v5's words. -/

namespace Obelisk.SealedApex

section Polynomial
open Lean.Grind
variable {α : Type} [Field α]

/-- Cartesian sector-one mode and the implicit equation of the boundary (`wall`). -/
def mode (x _y z : α) : α := x*z
def wall (k x y z : α) : α := x*x + y*y - k*k*z*z

/-- Coefficient of the linear term along a line, exact for degree at most two when 2 is invertible. -/
def linearPart (p : α → α) : α := (p 1 - p (-1))/2

/-- Twice the quadratic coefficient along a coordinate line. -/
def secondPart (p : α → α) : α := p 1 - 2*p 0 + p (-1)

theorem harmonic (x y z : α) :
    secondPart (fun t => mode (x+t) y z) + secondPart (fun t => mode x (y+t) z) +
    secondPart (fun t => mode x y (z+t)) = 0 := by
  simp only [secondPart, mode]; grind

/-- Normal flux without the positive normalization factor. -/
def flux (k x y z : α) : α :=
  linearPart (fun t => mode (x+t) y z) * linearPart (fun t => wall k (x+t) y z) +
  linearPart (fun t => mode x (y+t) z) * linearPart (fun t => wall k x (y+t) z) +
  linearPart (fun t => mode x y (z+t)) * linearPart (fun t => wall k x y (z+t))

variable [IsCharP α 0]

theorem quadratic_coefficients (a b c : α) :
    linearPart (fun t => a + b*t + c*t*t) = b ∧
    secondPart (fun t => a + b*t + c*t*t) = 2*c := by
  simp only [linearPart, secondPart]; constructor <;> grind

theorem flux_value (k x y z : α) : flux k x y z = 2*x*z*(1-k*k) := by
  simp only [flux, mode, wall, linearPart]; grind

variable [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

theorem sealed_iff (k : α) (hk : 0 < k) :
    (∀ x y z : α, 0 < z → wall k x y z = 0 → flux k x y z = 0) ↔ k*k = 1 := by
  constructor
  · intro h
    have hw : wall k k 0 1 = 0 := by simp only [wall]; grind
    have e := h k 0 1 (by grind) hw
    rw [flux_value] at e
    rcases Field.of_mul_eq_zero e with hb | hb <;> grind
  · intro h x y z _ _
    rw [flux_value, h]; grind

end Polynomial

/-- Bulk stiffness multiplied by n, in bin coordinates. tau scales radial
links and the sector-one potential. Axis rows have zero left-face weight. -/
def bulkRow (tau r z : Rat) (u : Rat → Rat → Rat) : Rat :=
  tau * ((r-1/2)*(u r z-u (r-1) z) + (r+1/2)*(u r z-u (r+1) z)) +
  r*(2*u r z-u r (z-1)-u r (z+1)) + tau*(r*u r z)/(r*r)

/-- At an interior diagonal site the two retained faces point toward smaller
radius and greater depth. The base is outside this stencil. -/
def sealRow (tau r volume : Rat) (u : Rat → Rat → Rat) : Rat :=
  tau*(r-1/2)*(u r r-u (r-1) r) + r*(u r r-u r (r+1)) + tau*(volume*u r r)/(r*r)

theorem bulk_harmonic (tau r z : Rat) (hr : 0 < r) :
    bulkRow tau r z (fun a b => a*b) = 0 := by
  simp only [bulkRow]
  have hpos := Lean.Grind.OrderedRing.mul_pos hr hr
  have h : r*r ≠ 0 := by grind
  grind

theorem seal_residual (tau r volume : Rat) (hr : 0 < r) :
    sealRow tau r volume (fun a b => a*b) = tau*((r-1/2)*r+volume)-r*r := by
  simp only [sealRow]
  have hpos := Lean.Grind.OrderedRing.mul_pos hr hr
  have h : r*r ≠ 0 := by grind
  grind

theorem equal_half_diagonal (tau r : Rat) (hr : 0 < r) :
    sealRow tau r (r/2) (fun a b => a*b) = (tau-1)*r*r := by
  rw [seal_residual _ _ _ hr]; grind

theorem triangle_diagonal (r : Rat) (hr : 0 < r) :
    sealRow 1 r (r/2-1/12) (fun a b => a*b) = -1/12 := by
  rw [seal_residual _ _ _ hr]; grind

/-- Finite sheet row in the bin units of the certificate. At the axis
the left coefficient is zero. At the base the upward face is absent. -/
def interiorRow (n i j : Nat) (triangle : Bool) (u : Rat → Rat → Rat) : Rat :=
  let r : Rat := i + 1/2
  let z : Rat := j + 1/2
  let row := if i = j then sealRow 1 r (if triangle then r/2-1/12 else r/2) u
             else bulkRow 1 r z u
  if j+1 < n then row else row - r*(u r z-u r (z+1))

theorem lattice_harmonic (n i j : Nat) (_ : i ≤ j) (away : j+1 < n) :
    interiorRow n i j false (fun a b => a*b) = 0 := by
  have hr : 0 < (i : Rat) + 1/2 := by grind
  simp only [interiorRow, away, ite_true, Bool.false_eq_true, ite_false]
  split
  · rw [equal_half_diagonal _ _ hr]; grind
  · exact bulk_harmonic _ _ _ hr

theorem integrated_lattice_residual (n i : Nat) (away : i+1 < n) :
    interiorRow n i i true (fun a b => a*b) = -1/12 := by
  have hr : 0 < (i : Rat) + 1/2 := by grind
  simpa [interiorRow, away] using triangle_diagonal ((i : Rat)+1/2) hr

end Obelisk.SealedApex
