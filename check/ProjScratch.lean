import Mathlib
open scoped Matrix

abbrev Generator := LieAlgebra.SpecialLinear.sl (Fin 2) ℝ

def det2 (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := A 0 0 * A 1 1 - A 0 1 * A 1 0

def discr (A : Generator) : ℝ := -det2 A.1

lemma entry_one_one_eq_neg (A : Generator) : A.1 1 1 = -A.1 0 0 := by
  have ht : Matrix.trace A.1 = 0 := A.2
  rw [Matrix.trace_fin_two] at ht
  linarith

-- square law, entry 0 0 only, to isolate
example (A : Generator) : (A.1 * A.1) 0 0 = discr A := by
  have hd : A.1 1 1 = -A.1 0 0 := entry_one_one_eq_neg A
  simp [Matrix.mul_apply, Fin.sum_univ_two, discr, det2, hd]
  ring

example (A : Generator) : (A.1 * A.1) 0 1 = 0 := by
  have hd : A.1 1 1 = -A.1 0 0 := entry_one_one_eq_neg A
  simp [Matrix.mul_apply, Fin.sum_univ_two, discr, det2, hd]
  ring

example (A : Generator) : (A.1 * A.1) 1 0 = 0 := by
  have hd : A.1 1 1 = -A.1 0 0 := entry_one_one_eq_neg A
  simp [Matrix.mul_apply, Fin.sum_univ_two, discr, det2, hd]
  ring

example (A : Generator) : (A.1 * A.1) 1 1 = discr A := by
  have hd : A.1 1 1 = -A.1 0 0 := entry_one_one_eq_neg A
  simp [Matrix.mul_apply, Fin.sum_univ_two, discr, det2, hd]
  ring
