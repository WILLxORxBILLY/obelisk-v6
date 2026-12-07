/-
The bridge from the canon library to Mathlib.

The canon library (`math/lean/Obelisk/`) states its theorems over an arbitrary commutative
ring, ordered where needed, and uses no outside library. This file checks that the real
numbers of Mathlib are such a ring, so every canon theorem can be used at `ℝ` from here on.
It proves nothing new; each example is a canon theorem read at `ℝ`.
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Algebra.Order.Ring.Defs
import Obelisk.Geometry
import Obelisk.Swap
import Obelisk.QubitChart

namespace ObeliskMathlib

open Obelisk

/-- A point of the canonical coordinates with real radius and height and a real angle. -/
abbrev RPt := Pt ℝ ℝ

/-- geometry 4.5 at the real numbers: the two arms have the same length. -/
example (p : RPt) : radialArm p = verticalArm p := arms_equal p

/-- geometry 5.1 at the real numbers: for every cell, `0 ≤ d ≤ h`. -/
example (p : RPt) (hp : IsCell p) : 0 ≤ departure p ∧ departure p ≤ p.h := departure_bounds p hp

/-- The qubit chart at the real numbers: a cell's state lies in the upper half of the ball. -/
example (v : Bloch ℝ) (p : RPt) (hp : IsCell p) (hv : Represents v p) :
    0 < v.z ∧ Bloch.sqNorm v ≤ 1 ∧ v.z ≤ p.r :=
  represents_cell_in_upper_half_ball v p hp hv

end ObeliskMathlib
