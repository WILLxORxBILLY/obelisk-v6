import ObeliskV6.Analysis.Substrate.FormalReality

/-!
# Concrete spin-factor witnesses

The coordinate presentation of the two- and three-dimensional real spin factors. These examples
show that the quadratic field-law and formal-reality definitions are inhabited. With `τ(e)=1`, the
quadratic residual is negative on the horizontal Euclidean directions.
-/

namespace Obelisk.Substrate

noncomputable section

/-- Componentwise multiplication on `ℝ × ℝ`, normalized so that `τ(e)=1`. -/
def pairLaw : QuadraticLaw (ℝ × ℝ) where
  mul x y := (x.1 * y.1, x.2 * y.2)
  e := (1, 1)
  mul_e x := by ext <;> simp
  mul_comm x y := by ext <;> simp [mul_comm]
  mul_add x y z := by ext <;> simp [add_mul]
  mul_smul c x y := by ext <;> simp [mul_assoc, mul_left_comm]
  trace := (1 / 2 : ℝ) • ((LinearMap.fst ℝ ℝ ℝ) + (LinearMap.snd ℝ ℝ ℝ))
  trace_e := by norm_num
  norm x := x.1 * x.2
  square x := by
    ext <;> simp [Prod.smul_mk, smul_eq_mul] <;> ring

lemma pairLaw_formallyReal : FormallyReal pairLaw := by
  intro ι s a hs i hi
  have hs1 : ∑ j ∈ s, (a j).1 ^ 2 = 0 := by
    have h := congrArg Prod.fst hs
    simpa [pairLaw, Prod.fst_sum, pow_two] using h
  have hs2 : ∑ j ∈ s, (a j).2 ^ 2 = 0 := by
    have h := congrArg Prod.snd hs
    simpa [pairLaw, Prod.snd_sum, pow_two] using h
  have h1 : (a i).1 = 0 := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => sq_nonneg (a j).1)).mp hs1 i hi
    exact sq_eq_zero_iff.mp hz
  have h2 : (a i).2 = 0 := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => sq_nonneg (a j).2)).mp hs2 i hi
    exact sq_eq_zero_iff.mp hz
  exact Prod.ext h1 h2

/-- The three-dimensional spin factor in `(trace, horizontal-x, horizontal-y)` coordinates. -/
abbrev Spin3 := ℝ × ℝ × ℝ

/-- The three-dimensional real spin-factor Jordan product. -/
def spin3Law : QuadraticLaw Spin3 where
  mul x y := (x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2,
    x.1 * y.2.1 + y.1 * x.2.1, x.1 * y.2.2 + y.1 * x.2.2)
  e := (1, 0, 0)
  mul_e x := by ext <;> simp
  mul_comm x y := by ext <;> simp [mul_comm, add_comm]
  mul_add x y z := by ext <;> simp [add_mul, mul_add, add_assoc, add_comm, add_left_comm] <;> ring
  mul_smul c x y := by ext <;> simp [mul_add, add_mul, mul_assoc, mul_comm, mul_left_comm] <;> ring
  trace := LinearMap.fst ℝ ℝ (ℝ × ℝ)
  trace_e := by norm_num
  norm x := x.1 ^ 2 - (x.2.1 ^ 2 + x.2.2 ^ 2)
  square x := by ext <;> simp [Prod.smul_mk, smul_eq_mul] <;> ring

lemma spin3Law_formallyReal : FormallyReal spin3Law := by
  intro ι s a hs i hi
  have hs1 : ∑ j ∈ s, ((a j).1 ^ 2 + (a j).2.1 ^ 2 + (a j).2.2 ^ 2) = 0 := by
    have h := congrArg Prod.fst hs
    simpa [spin3Law, Prod.fst_sum, pow_two, add_assoc] using h
  have hnonneg : ∀ j ∈ s, 0 ≤ (a j).1 ^ 2 + (a j).2.1 ^ 2 + (a j).2.2 ^ 2 := by
    intro j hj
    positivity
  have hzero : ∀ j ∈ s, (a j).1 ^ 2 + (a j).2.1 ^ 2 + (a j).2.2 ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hs1
  have h := hzero i hi
  have h1 : (a i).1 = 0 := by nlinarith [sq_nonneg (a i).1, sq_nonneg (a i).2.1, sq_nonneg (a i).2.2]
  have h2 : (a i).2.1 = 0 := by nlinarith [sq_nonneg (a i).1, sq_nonneg (a i).2.1, sq_nonneg (a i).2.2]
  have h3 : (a i).2.2 = 0 := by nlinarith [sq_nonneg (a i).1, sq_nonneg (a i).2.1, sq_nonneg (a i).2.2]
  exact Prod.ext h1 (Prod.ext h2 h3)

example : Nonempty (QuadraticLaw (ℝ × ℝ)) := ⟨pairLaw⟩
example : Nonempty (QuadraticLaw Spin3) := ⟨spin3Law⟩

end

end Obelisk.Substrate
