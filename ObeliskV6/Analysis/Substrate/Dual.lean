import ObeliskV6.Analysis.Substrate.Polarity

/-!
# Polar-body characterization of the cylinder

The cylinder is exactly the unit polar of the sum-norm ball `ConeBall` under the induced metric. The proof uses only
bilinearity and positive-definiteness of the coefficient form, plus explicit extremal rays.
-/

namespace Obelisk.Substrate

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (J : QuadraticLaw E)

lemma form_add_both (x y z w : E) :
    form J (x + y) (z + w) = form J x z + form J x w + form J y z + form J y w := by
  rw [form_add_left J, form_add_right J, form_add_right J]
  ring

lemma form_sub_both (x y z w : E) :
    form J (x - y) (z - w) = form J x z - form J x w - form J y z + form J y w := by
  simp only [sub_eq_add_neg]
  rw [form_add_both J]
  rw [show form J x (-w) = -form J x w by
    rw [← neg_one_smul ℝ w, form_smul_right]; ring]
  rw [show form J (-y) z = -form J y z by
    rw [← neg_one_smul ℝ y, form_smul_left]; ring]
  rw [show form J (-y) (-w) = form J y w by
    rw [← neg_one_smul ℝ y, ← neg_one_smul ℝ w, form_smul_left, form_smul_right]; ring]

lemma form_neg_left (x y : E) : form J (-x) y = -form J x y := by
  rw [← neg_one_smul ℝ x, form_smul_left]
  ring

lemma form_neg_right (x y : E) : form J x (-y) = -form J x y := by
  rw [← neg_one_smul ℝ y, form_smul_right]
  ring

/-- Cauchy–Schwarz for the positive-definite coefficient form on trace-zero vectors. -/
lemma metric_cauchy_schwarz (h : FormallyReal J) (x y : E) :
    metric J x y * metric J x y ≤ metric J x x * metric J y y := by
  letI cd : InnerProductSpace.Core ℝ E := metricCore J h
  letI : NormedAddCommGroup E := cd.toNormedAddCommGroup
  letI : NormedSpace ℝ E := InnerProductSpace.Core.toNormedSpace
  letI : InnerProductSpace ℝ E := InnerProductSpace.ofCore { cd with }
  have hi := abs_real_inner_le_norm x y
  have hs : (inner ℝ x y) ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
    have hsq := (sq_le_sq₀ (abs_nonneg (inner ℝ x y))
      (mul_nonneg (norm_nonneg x) (norm_nonneg y))).mpr hi
    rw [sq_abs] at hsq
    nlinarith [hsq]
  have hnormx : ‖x‖ ^ 2 = metric J x x := by
    rw [← real_inner_self_eq_norm_sq]
    rfl
  have hnormy : ‖y‖ ^ 2 = metric J y y := by
    rw [← real_inner_self_eq_norm_sq]
    rfl
  rw [hnormx, hnormy] at hs
  have hinner : (inner ℝ x y) = metric J x y := by
    change cd.inner x y = metric J x y
    rfl
  rw [hinner] at hs
  simpa [pow_two] using hs

/-- Cauchy–Schwarz for the positive-definite coefficient form on trace-zero vectors. -/
lemma form_mul_le_mul_sqrt (h : FormallyReal J) {u v : E}
    (hu : J.trace u = 0) (hv : J.trace v = 0) :
    form J u v * form J u v ≤ form J u u * form J v v := by
  have hm := metric_cauchy_schwarz J h u v
  simp only [metric, horizontal_of_trace_zero J hu, horizontal_of_trace_zero J hv,
    hu, hv, zero_mul, zero_add] at hm
  exact hm

lemma form_le_radius_mul (h : FormallyReal J) (x y : E) :
    form J (horizontal J x) (horizontal J y) ≤ radius J x * radius J y := by
  have hcs := form_mul_le_mul_sqrt J h (trace_horizontal J x) (trace_horizontal J y)
  rw [← radius_sq J h x, ← radius_sq J h y] at hcs
  have ha := abs_le_of_sq_le_sq (by nlinarith [hcs]) (mul_nonneg (radius_nonneg J x) (radius_nonneg J y))
  exact (le_abs_self _).trans ha

lemma metric_le_of_cone (h : FormallyReal J) {x y : E}
    (hx : |J.trace x| + radius J x ≤ 1) (hy : y ∈ CylinderBall J) :
    metric J x y ≤ 1 := by
  have hy' : max (|J.trace y|) (radius J y) ≤ 1 := hy
  have hay : |J.trace y| ≤ 1 := (le_max_left _ _).trans hy'
  have hry : radius J y ≤ 1 := (le_max_right _ _).trans hy'
  rw [metric]
  calc
    J.trace x * J.trace y + form J (horizontal J x) (horizontal J y)
      ≤ |J.trace x| * |J.trace y| + radius J x * radius J y := by
        apply add_le_add
        · rw [← abs_mul]
          exact le_abs_self _
        · exact form_le_radius_mul J h x y
    _ ≤ |J.trace x| + radius J x := by
      nlinarith [abs_nonneg (J.trace x), radius_nonneg J x, abs_nonneg (J.trace y),
        radius_nonneg J y, mul_nonneg (sub_nonneg.mpr hay) (sub_nonneg.mpr hry)]
    _ ≤ 1 := hx

/-- The exact polar-body characterization of the cylinder. -/
theorem cylinder_iff_polar (h : FormallyReal J) (y : E) :
    y ∈ CylinderBall J ↔ ∀ x ∈ ConeBall J, metric J x y ≤ 1 := by
  constructor
  · intro hy x hx
    exact metric_le_of_cone J h hx hy
  · intro hy
    have hay : |J.trace y| ≤ 1 := by
      let s : ℝ := if 0 ≤ J.trace y then 1 else -1
      have hs2 : s * s = 1 := by
        dsimp [s]
        split_ifs <;> ring
      have hx : (s • J.e) ∈ ConeBall J := by
        change |J.trace (s • J.e)| + radius J (s • J.e) ≤ 1
        rw [map_smul, QuadraticLaw.trace_e, smul_eq_mul]
        have hzero : horizontal J (s • J.e) = 0 := by
          rw [horizontal_smul, horizontal_e, smul_zero]
        have hr : radius J (s • J.e) = 0 := by
          rw [radius, hzero, form_zero_left, Real.sqrt_zero]
        rw [hr, add_zero, mul_one]
        dsimp [s]
        split_ifs <;> norm_num
      have hm := hy (s • J.e) hx
      rw [metric_smul_left] at hm
      have he : metric J J.e y = J.trace y := by
        simp [metric, QuadraticLaw.trace_e, horizontal_e, form_zero_left]
      rw [he] at hm
      have hsa : s * J.trace y = |J.trace y| := by
        dsimp [s]
        split_ifs with hs
        · simp [abs_of_nonneg hs]
        · have hs' : J.trace y < 0 := lt_of_not_ge hs
          simp [abs_of_neg hs']
      rwa [hsa] at hm
    have hry : radius J y ≤ 1 := by
      let u := horizontal J y
      by_cases hu0 : u = 0
      · have hr0 : radius J y = 0 := by
          simp only [radius]
          rw [show horizontal J y = 0 from hu0, form_zero_left]
          exact Real.sqrt_zero
        rw [hr0]
        norm_num
      · let c : ℝ := (radius J y)⁻¹
        let x : E := c • u
        have hu : J.trace u = 0 := trace_horizontal J y
        have hux : horizontal J x = c • u := by
          rw [horizontal_smul, horizontal_of_trace_zero J hu]
        have hfx : form J (horizontal J x) (horizontal J x) = 1 := by
          rw [hux, form_smul_left, form_smul_right]
          change c * (c * form J u u) = 1
          rw [← radius_sq J h y]
          change c * (c * radius J y ^ 2) = 1
          have hrne : radius J y ≠ 0 := by
            intro hr
            have hzero : form J u u = 0 := by
              have hs := radius_sq J h y
              rw [hr] at hs
              simpa using hs.symm
            exact hu0 ((form_eq_zero_iff_of_trace_zero J h hu).mp hzero)
          dsimp [c]
          field_simp
        have hx : x ∈ ConeBall J := by
          change |J.trace x| + radius J x ≤ 1
          have htx : J.trace x = 0 := by simp [x, hu]
          rw [htx, abs_zero, zero_add]
          have hr : radius J x = 1 := by
            rw [radius, hfx, Real.sqrt_one]
          exact hr.le
        have hm := hy x hx
        rw [metric] at hm
        have htx : J.trace x = 0 := by simp [x, hu]
        rw [htx] at hm
        simp only [zero_mul, zero_add, hux, form_smul_left] at hm
        have hfu : form J u (horizontal J y) = form J u u := by
          change form J u u = form J u u
          rfl
        rw [hfu, ← radius_sq J h y] at hm
        change c * radius J y ^ 2 ≤ 1 at hm
        have hrne : radius J y ≠ 0 := by
          intro hr
          have hzero : form J u u = 0 := by
            have hs := radius_sq J h y
            rw [hr] at hs
            simpa using hs.symm
          exact hu0 ((form_eq_zero_iff_of_trace_zero J h hu).mp hzero)
        have hrpos : 0 < radius J y := lt_of_le_of_ne (radius_nonneg J y) (Ne.symm hrne)
        have hcpos : 0 < c := by dsimp [c]; positivity
        have hid : c * radius J y ^ 2 = radius J y := by
          dsimp [c]
          field_simp
        rwa [hid] at hm
    exact max_le hay hry

end

end Obelisk.Substrate
