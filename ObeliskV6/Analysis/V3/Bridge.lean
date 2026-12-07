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
import ObeliskV6.Analysis.V3.Canon.Geometry
import ObeliskV6.Analysis.V3.Canon.Swap
import ObeliskV6.Analysis.V3.Lenses.QubitChart

/-! **Carried into v6** from obelisk-v3 `lean/Mathlib/ObeliskMathlib/Bridge.lean` (Lean 4.34, Mathlib v4.34.0). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels such as `R-026` are v3's. -/


namespace ObeliskV3M

open ObeliskV3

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

end ObeliskV3M
