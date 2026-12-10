import Mathlib

/-!
# At n = 3 every change of directions fixes a direction

Mathlib. Real numbers. Continues `ObeliskV6.Forms.TracelessThree` (the rung `n = 3` in core Lean,
over `ℚ`), where this statement cannot be made: a rational matrix can have irrational eigenlines.

* `three_fixes`: every real `3 × 3` matrix `A` has a nonzero `v` with `A v = λ v`: its
  characteristic polynomial has odd degree, so a real root (`IsRealClosed`), and a root makes
  `λ I − A` singular.
* `odd_fixes`: the same in every odd dimension.

So at `n = 3` there is no part of the space of changes whose elements fix no direction. At `n = 2`
there is (`ObeliskV6.Forms.Traceless.interior_no_port`): the port-free interior is a feature of even
dimension.
-/
namespace ObeliskV6.Analysis.Substrate.ThreeFixed

open Matrix Polynomial

/-- **In odd dimension every real matrix fixes a direction.** -/
theorem odd_fixes (n : ℕ) (hn : Odd n) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧ ∃ l : ℝ, A *ᵥ v = l • v := by
  obtain ⟨l, hl⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f := A.charpoly)
    (by rw [charpoly_natDegree_eq_dim]; simpa using hn)
  have hdet : (scalar (Fin n) l - A).det = 0 := by
    rw [← Matrix.eval_charpoly]; exact hl
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨v, hv, l, ?_⟩
  rw [sub_mulVec] at hv0
  have : (scalar (Fin n) l) *ᵥ v = l • v := by
    ext i; simp [scalar, mulVec, dotProduct, Matrix.diagonal, Finset.sum_ite_eq']
  rw [this] at hv0
  exact (sub_eq_zero.mp hv0).symm

theorem three_fixes (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ ∃ l : ℝ, A *ᵥ v = l • v :=
  odd_fixes 3 (by decide) A

end ObeliskV6.Analysis.Substrate.ThreeFixed
