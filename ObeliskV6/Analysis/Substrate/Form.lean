import ObeliskV6.Analysis.Substrate.Quadratic

/-!
# The coefficient form of a quadratic field law

The square law gives an explicit bilinear companion for its scalar residual. Its polarization
is the product coefficient. No metric is assumed.
-/

namespace Obelisk.Substrate

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (J : QuadraticLaw E)

/-- The bilinear companion read directly from the trace of the square law. -/
def companion : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
  (fun x y => 4 * J.trace x * J.trace y - 2 * J.trace (J.mul x y))
  (by
    intro x x' y
    simp only [map_add, J.mul_add]
    ring)
  (by
    intro c x y
    simp only [map_smul, J.mul_smul]
    ring)
  (by
    intro x y y'
    simp only [map_add, mul_add_right]
    ring)
  (by
    intro c x y
    simp only [map_smul, mul_smul_right]
    ring)

/-- The residual quadratic map of the square law. -/
def normMap : QuadraticForm ℝ E where
  toFun := J.norm
  toFun_smul := by
    intro c x
    rw [norm_smul]
    simp only [smul_eq_mul]
    ring
  exists_companion' := by
    refine ⟨companion J, ?_⟩
    intro x y
    have hs := congrArg J.trace (J.square (x + y))
    simp only [map_add, map_sub, map_smul, J.trace_e, smul_eq_mul] at hs
    simp only [J.mul_add, mul_add_right] at hs
    simp only [J.mul_comm y x] at hs
    simp only [map_add] at hs
    have ht : J.trace (2 • (J.trace x + J.trace y) • (x + y)) =
        2 * (J.trace x + J.trace y) * (J.trace x + J.trace y) := by
      norm_num [map_add, map_smul, smul_eq_mul]
      ring
    rw [ht] at hs
    have hx := congrArg J.trace (J.square x)
    have hy := congrArg J.trace (J.square y)
    simp only [map_sub, map_smul, J.trace_e, smul_eq_mul] at hx hy
    have ht' (z : E) : J.trace (2 • J.trace z • z) = 2 * J.trace z * J.trace z := by
      norm_num [map_smul, smul_eq_mul]
      ring
    simp only [ht'] at hx hy
    simp only [companion, LinearMap.mk₂_apply]
    linear_combination hs - hx - hy

lemma normMap_apply (x : E) : normMap J x = J.norm x := rfl

lemma normMap_polar (x y : E) :
    QuadraticMap.polar (normMap J) x y = J.norm (x + y) - J.norm x - J.norm y := rfl

/-- The product coefficient is the negative normalized polarization of the residual. -/
def form (x y : E) : ℝ := -QuadraticMap.polar (normMap J) x y / 2

lemma form_eq_beta (x y : E) : form J x y = beta J x y := by
  simp only [form, beta, normMap_polar]
  ring

lemma form_self (x : E) : form J x x = -J.norm x := by
  rw [form_eq_beta, beta_self]

lemma form_comm (x y : E) : form J x y = form J y x := by
  simp only [form, QuadraticMap.polar_comm]

lemma form_add_left (x y z : E) :
    form J (x + y) z = form J x z + form J y z := by
  simp only [form, QuadraticMap.polar_add_left]
  ring

lemma form_add_right (x y z : E) :
    form J x (y + z) = form J x y + form J x z := by
  rw [form_comm, form_add_left, form_comm J x, form_comm J x]

lemma form_smul_left (c : ℝ) (x y : E) :
    form J (c • x) y = c * form J x y := by
  simp only [form, QuadraticMap.polar_smul_left]
  ring

lemma form_smul_right (c : ℝ) (x y : E) :
    form J x (c • y) = c * form J x y := by
  rw [form_comm, form_smul_left, form_comm J x]

lemma form_zero_left (x : E) : form J 0 x = 0 := by
  simp [form]

lemma form_zero_right (x : E) : form J x 0 = 0 := by
  simp [form]

end

end Obelisk.Substrate
