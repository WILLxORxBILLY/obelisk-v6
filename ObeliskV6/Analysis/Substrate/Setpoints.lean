import ObeliskV6.Analysis.Substrate.Spectral

/-!
# Setpoint fields and their equal orthogonal arms

The two setpoints are obtained from the spectral decomposition of an exterior field. No coordinate
geometry is introduced: all identities use the trace form derived from the field law.
-/

namespace Obelisk.Substrate

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (J : QuadraticLaw E)

/-- An exterior field with opposite-sign spectral eigenvalues. -/
def Exterior (x : E) : Prop :=
  ∃ (u : E) (lp lm : ℝ), J.trace u = 0 ∧ form J u u = 1 ∧ 0 < lp ∧ lm < 0 ∧
    x = lp • spectralIdempotent J u 1 + lm • spectralIdempotent J u (-1)

/-- Trace setpoint, with the sum of the spectral eigenvalues. -/
def traceSetpoint (u : E) (lp lm : ℝ) : E :=
  (lp + lm) • spectralIdempotent J u 1

/-- Split setpoint, with the difference of the spectral eigenvalues. -/
def splitSetpoint (u : E) (lp lm : ℝ) : E :=
  (lp - lm) • spectralIdempotent J u 1

/-- The arm from the trace setpoint to the exterior field. -/
def traceArm (u : E) (lp lm : ℝ) : E :=
  lm • (spectralIdempotent J u (-1) - spectralIdempotent J u 1)

/-- The arm from the split setpoint to the exterior field. -/
def splitArm (u : E) (lm : ℝ) : E := lm • J.e

lemma trace_arm_decomposition (u : E) (lp lm : ℝ) :
    lp • spectralIdempotent J u 1 + lm • spectralIdempotent J u (-1) =
      traceSetpoint J u lp lm + traceArm J u lp lm := by
  simp only [traceSetpoint, traceArm]
  module

lemma split_arm_decomposition (u : E) (lp lm : ℝ) :
    lp • spectralIdempotent J u 1 + lm • spectralIdempotent J u (-1) =
      splitSetpoint J u lp lm + splitArm J u lm := by
  simp only [splitSetpoint, splitArm]
  rw [← spectral_sum J u]
  module

lemma traceArm_horizontal (u : E) (hu : J.trace u = 0) (lp lm : ℝ) :
    horizontal J (traceArm J u lp lm) = -lm • u := by
  simp only [traceArm, horizontal_smul J, horizontal_sub J, spectral_horizontal J u hu]
  module

lemma spectral_difference_horizontal (u : E) (hu : J.trace u = 0) :
    horizontal J (spectralIdempotent J u (-1) - spectralIdempotent J u 1) = -u := by
  rw [horizontal_sub J, spectral_horizontal J u hu, spectral_horizontal J u hu]
  module

lemma traceArm_trace (u : E) (hu : J.trace u = 0) (lp lm : ℝ) :
    J.trace (traceArm J u lp lm) = 0 := by
  simp only [traceArm, map_smul, map_sub, spectral_trace J u hu]
  ring

lemma traceArm_form (u : E) (hu : J.trace u = 0) (hn : form J u u = 1) (lp lm : ℝ) :
    form J (horizontal J (traceArm J u lp lm)) (horizontal J (traceArm J u lp lm)) = lm ^ 2 := by
  rw [traceArm_horizontal J u hu lp lm]
  simp only [form_smul_left J, form_smul_right J]
  rw [hn]
  ring

lemma setpoint_arm_norm_sq (u : E) (hu : J.trace u = 0) (hn : form J u u = 1) (lp lm : ℝ) :
    leftTraceForm J (traceArm J u lp lm) (traceArm J u lp lm) =
      leftTraceForm J (splitArm J u lm) (splitArm J u lm) := by
  rw [leftTraceForm, leftTraceForm]
  rw [traceArm_trace J u hu]
  rw [traceArm_form J u hu hn]
  simp only [splitArm, horizontal, map_smul, QuadraticLaw.trace_e]
  have hz : form J (lm • J.e - lm • J.e) (lm • J.e - lm • J.e) = 0 := by
    rw [sub_self]
    simp [form_zero_left J]
  have hz' : form J (lm • J.e - (lm • (1 : ℝ)) • J.e) (lm • J.e - (lm • (1 : ℝ)) • J.e) = 0 := by
    rw [show lm • J.e - (lm • (1 : ℝ)) • J.e = (0 : E) by module]
    exact form_zero_left J 0
  rw [hz']
  ring

lemma setpoint_arm_orthogonal (u : E) (hu : J.trace u = 0) (hn : form J u u = 1) (lp lm : ℝ) :
    leftTraceForm J (traceArm J u lp lm) (splitArm J u lm) = 0 := by
  simp only [leftTraceForm, splitArm, horizontal, map_smul, QuadraticLaw.trace_e,
    traceArm_trace J u hu]
  have hz : form J (traceArm J u lp lm - (0 : ℝ) • J.e) (lm • J.e - (lm • (1 : ℝ)) • J.e) = 0 := by
    rw [show lm • J.e - (lm • (1 : ℝ)) • J.e = (0 : E) by module]
    exact form_zero_right J _
  rw [hz]
  ring

end

end Obelisk.Substrate
