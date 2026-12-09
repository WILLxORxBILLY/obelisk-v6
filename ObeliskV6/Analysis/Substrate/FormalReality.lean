import ObeliskV6.Analysis.Substrate.Form

/-!
# Formal reality and positive signature

A quadratic field law is formally real when a vanishing finite sum of squares has only zero
summands. The two-square case makes the trace-kernel coefficient form positive definite.
-/

namespace Obelisk.Substrate

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (J : QuadraticLaw E)

/-- The usual finite-sum-of-squares formally real condition. -/
def FormallyReal : Prop :=
  ∀ {ι : Type} (s : Finset ι) (a : ι → E),
    ∑ i ∈ s, J.mul (a i) (a i) = 0 → ∀ i ∈ s, a i = 0

lemma FormallyReal.eq_zero_of_two_squares (h : FormallyReal J) (x y : E)
    (hxy : J.mul x x + J.mul y y = 0) : x = 0 ∧ y = 0 := by
  let ι := Fin 2
  let s : Finset ι := {0, 1}
  let a : ι → E := ![x, y]
  have hsum : ∑ i ∈ s, J.mul (a i) (a i) = 0 := by
    simp only [s, Finset.sum_insert, Finset.mem_singleton, zero_ne_one, not_false_eq_true,
      Finset.sum_singleton, a, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hxy
  have hfin := h s a hsum
  have hx := hfin 0 (by simp [s])
  have hy := hfin 1 (by simp [s])
  exact ⟨by simpa [a] using hx, by simpa [a] using hy⟩

lemma unit_square_smul (c : ℝ) : J.mul (c • J.e) (c • J.e) = (c ^ 2) • J.e := by
  rw [J.mul_smul, J.mul_e]
  simp only [smul_smul]
  congr 1
  ring

lemma form_eq_zero_iff_of_trace_zero (h : FormallyReal J) {u : E} (hu : J.trace u = 0) :
    form J u u = 0 ↔ u = 0 := by
  constructor
  · intro hz
    have hs : J.mul u u = 0 := by
      rw [square_of_trace_zero J u hu]
      have hs0 := form_self J u
      rw [hz] at hs0
      rw [show J.norm u = 0 by linarith [hs0]]
      simp
    have hzero := FormallyReal.eq_zero_of_two_squares J h u 0 (by simpa [mul_zero_left] using hs)
    exact hzero.1
  · rintro rfl
    simp [form_zero_left]

lemma form_nonneg_of_trace_zero (h : FormallyReal J) {u : E} (hu : J.trace u = 0) :
    0 ≤ form J u u := by
  by_contra hn
  have hneg : form J u u < 0 := lt_of_not_ge hn
  let c : ℝ := Real.sqrt (-form J u u)
  have hc : c ^ 2 = -form J u u := by
    dsimp [c]
    exact Real.sq_sqrt (neg_nonneg.mpr hneg.le)
  have hc' : c ^ 2 = J.norm u := by
    rw [form_self J u] at hc
    simpa using hc
  have hsq : J.mul u u + J.mul (c • J.e) (c • J.e) = 0 := by
    rw [square_of_trace_zero J u hu, unit_square_smul, hc']
    simp
  have hu0 := (FormallyReal.eq_zero_of_two_squares J h u (c • J.e) hsq).1
  subst u
  simp [form_zero_left] at hneg

lemma form_pos_of_trace_zero (h : FormallyReal J) {u : E} (hu : J.trace u = 0)
    (hu0 : u ≠ 0) : 0 < form J u u := by
  have hn := form_nonneg_of_trace_zero J h hu
  by_contra hp
  have hz : form J u u = 0 := le_antisymm (le_of_not_gt hp) hn
  exact hu0 ((form_eq_zero_iff_of_trace_zero J h hu).mp hz)

end

end Obelisk.Substrate
