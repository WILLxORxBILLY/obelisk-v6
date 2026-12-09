import ObeliskV6.Analysis.Substrate.Metric

/-!
# Spectral idempotents of a quadratic field law

A normalized horizontal vector has square `e`. Its two primitive idempotents and their trace-form
inner product are derived from the product law; no angle primitive is introduced.
-/

namespace Obelisk.Substrate

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (J : QuadraticLaw E)

/-- The two spectral idempotents associated to a normalized horizontal direction. -/
def spectralIdempotent (u : E) (s : ℝ) : E := (1 / 2 : ℝ) • (J.e + s • u)

lemma horizontal_mul (u v : E) (hu : J.trace u = 0) (hv : J.trace v = 0) :
    J.mul u v = form J u v • J.e := by
  rw [mul_eq_beta_of_trace_zero J u v hu hv, form_eq_beta]

lemma spectral_square (u : E) (hu : J.trace u = 0) (hn : form J u u = 1) :
    J.mul u u = J.e := by
  rw [horizontal_mul J u u hu hu, hn, one_smul]

lemma spectral_idempotent (u : E) (hu : J.trace u = 0) (hn : form J u u = 1) (s : ℝ)
    (hs : s = 1 ∨ s = -1) :
    J.mul (spectralIdempotent J u s) (spectralIdempotent J u s) = spectralIdempotent J u s := by
  have hsq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  simp only [spectralIdempotent]
  rw [J.mul_smul, mul_smul_right]
  simp only [J.mul_add, mul_add_right, J.mul_e, J.mul_smul, mul_smul_right]
  rw [J.mul_comm u J.e]
  simp only [J.mul_e, spectral_square J u hu hn, smul_add, smul_smul]
  simp [pow_two] at hsq
  rw [hsq]
  module

lemma spectral_sum (u : E) :
    spectralIdempotent J u 1 + spectralIdempotent J u (-1) = J.e := by
  simp only [spectralIdempotent]
  module

lemma spectral_orthogonal (u : E) (hu : J.trace u = 0) (hn : form J u u = 1) :
    J.mul (spectralIdempotent J u 1) (spectralIdempotent J u (-1)) = 0 := by
  simp only [spectralIdempotent]
  rw [J.mul_smul, mul_smul_right]
  simp only [J.mul_add, mul_add_right, J.mul_e, J.mul_smul, mul_smul_right]
  rw [J.mul_comm u J.e]
  simp only [J.mul_e, spectral_square J u hu hn, smul_sub, smul_smul]
  module

lemma spectral_trace (u : E) (hu : J.trace u = 0) (s : ℝ) :
    J.trace (spectralIdempotent J u s) = 1 / 2 := by
  simp only [spectralIdempotent, map_add, map_smul, hu, QuadraticLaw.trace_e, smul_eq_mul]
  norm_num

lemma spectral_horizontal (u : E) (hu : J.trace u = 0) (s : ℝ) :
    horizontal J (spectralIdempotent J u s) = (s / 2) • u := by
  simp only [spectralIdempotent, horizontal, map_add, map_smul, hu,
    QuadraticLaw.trace_e, smul_eq_mul]
  module

lemma spectral_leftTraceForm (u : E) (hu : J.trace u = 0) (hn : form J u u = 1) (s t : ℝ) :
    leftTraceForm J (spectralIdempotent J u s) (spectralIdempotent J u t) =
      3 * (1 + s * t) / 4 := by
  simp only [leftTraceForm, spectral_trace J u hu, spectral_horizontal J u hu,
    form_smul_left J, form_smul_right J, hn]
  ring

lemma spectral_leftTraceForm_cross (u : E) (hu : J.trace u = 0) (hn : form J u u = 1) :
    leftTraceForm J (spectralIdempotent J u 1) (spectralIdempotent J u (-1)) = 0 := by
  rw [spectral_leftTraceForm J u hu hn]
  norm_num

/-- The cosine-squared of the angle between the unit and one primitive idempotent is `1/2`. -/
lemma unit_idempotent_cos_sq (u : E) (hu : J.trace u = 0) (hn : form J u u = 1) :
    (leftTraceForm J J.e (spectralIdempotent J u 1)) ^ 2 /
      (leftTraceForm J J.e J.e *
        leftTraceForm J (spectralIdempotent J u 1) (spectralIdempotent J u 1)) = 1 / 2 := by
  have he : leftTraceForm J J.e J.e = 3 := by
    simp [leftTraceForm, QuadraticLaw.trace_e, horizontal_e, form_zero_left]
  have hc : leftTraceForm J J.e (spectralIdempotent J u 1) = 3 / 2 := by
    rw [leftTraceForm, spectral_trace J u hu]
    have he0 : form J (horizontal J J.e) (horizontal J (spectralIdempotent J u 1)) = 0 := by
      rw [horizontal_e J]
      simp [form_zero_left J]
    rw [he0]
    simp [QuadraticLaw.trace_e]
    norm_num
  rw [hc, he]
  have hcc : leftTraceForm J (spectralIdempotent J u 1) (spectralIdempotent J u 1) = 3 / 2 := by
    rw [spectral_leftTraceForm J u hu hn]
    norm_num
  rw [hcc]
  norm_num

end

end Obelisk.Substrate
