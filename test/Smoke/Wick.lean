import Physlib.QFT.PerturbationTheory.WickContraction.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Smoke test: the v6 root sees Physlib's Wick calculus and Mathlib analysis.

Not a result. It checks that the pinned dependency graph resolves and builds.
-/
namespace ObeliskV6.Smoke

/-- Physlib's Wick contractions are reachable as a type. -/
abbrev Contractions (n : ℕ) : Type := WickContraction n

/-- A Mathlib analysis fact, so the audit sees real axioms in use. -/
theorem exp_pos_smoke (x : ℝ) : 0 < Real.exp x := Real.exp_pos x

end ObeliskV6.Smoke
