import ObeliskV6.Analysis.Substrate.RevolutionVolumes
import ObeliskV6.Analysis.Substrate.Circular
import ObeliskV6.Analysis.Substrate.Polarity

/-!
# Exact volumes in the circular spin-factor representation

The circular representation is explicitly equivalent to `EuclideanSpace ℝ (Fin 2) × ℝ`. The closed-region,
cylinder, and half-ball volume formulas are transported through that continuous equivalence.
-/

namespace Obelisk.Substrate

noncomputable section

open MeasureTheory Real

/-- The circular coordinate equivalence used by the spin factor and the volume backend. -/
def fromRevolution : Revolution.Point ≃ₗ[ℝ] Spin3 where
  toFun p := (p.2, p.1 0, p.1 1)
  invFun p := (WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![p.2.1, p.2.2], p.1)
  left_inv p := by
    ext i
    · fin_cases i <;> rfl
    · rfl
  right_inv p := by rfl
  map_add' p q := by ext <;> rfl
  map_smul' c p := by ext <;> rfl

lemma horizontal_norm_eq (p : Revolution.Point) :
    ‖p.1‖ = Real.sqrt ((fromRevolution p).2.1 ^ 2 + (fromRevolution p).2.2 ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [fromRevolution, Fin.sum_univ_two, norm_eq_abs, sq_abs]

lemma fromRevolution_continuous : Continuous fromRevolution := by
  exact LinearMap.continuous_of_finiteDimensional fromRevolution.toLinearMap

lemma fromRevolution_symm_continuous : Continuous fromRevolution.symm := by
  exact LinearMap.continuous_of_finiteDimensional fromRevolution.symm.toLinearMap

/-- The closed region `C` in the concrete spin factor, in trace-first coordinates. -/
def spinCone : Set Spin3 := {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧
  p.2.1 ^ 2 + p.2.2 ^ 2 ≤ (1 - p.1) ^ 2}

/-- The dual cylinder in the same circular coordinates. -/
def spinCylinder : Set Spin3 := {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧
  p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1}

/-- The unit half-ball above the base plane in spin-factor coordinates. -/
def spinHalfBall : Set Spin3 := {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧
  p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1 - p.1 ^ 2}

/-- The unit half-ball in the standard circular coordinate model. -/
def halfBall : Set Revolution.Point := {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧
  ‖p.1‖ ^ 2 ≤ 1 - p.2 ^ 2}

lemma spinCone_preimage : spinCone = fromRevolution.symm ⁻¹' Revolution.cone := by
  ext p
  change (0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2.1 ^ 2 + p.2.2 ^ 2 ≤ (1 - p.1) ^ 2) ↔
    (0 ≤ p.1 ∧ p.1 ≤ 1 ∧ ‖(fromRevolution.symm p).1‖ ≤ 1 - p.1)
  have hn := horizontal_norm_eq (fromRevolution.symm p)
  rw [hn]
  have hq : (fromRevolution (fromRevolution.symm p)).2.1 ^ 2 + (fromRevolution (fromRevolution.symm p)).2.2 ^ 2 =
      p.2.1 ^ 2 + p.2.2 ^ 2 := by rw [fromRevolution.apply_symm_apply]
  rw [hq]
  constructor
  · rintro ⟨h0, h1, hr⟩
    refine ⟨h0, h1, ?_⟩
    have hr' : p.2.1 ^ 2 + p.2.2 ^ 2 ≤ (1 - p.1) ^ 2 := hr
    exact (Real.sqrt_le_left (by positivity)).mpr hr'
  · rintro ⟨h0, h1, hr⟩
    refine ⟨h0, h1, ?_⟩
    have hr' := (Real.sqrt_le_left (by positivity)).mp hr
    exact hr'

lemma spinCylinder_preimage : spinCylinder = fromRevolution.symm ⁻¹' Revolution.cylinder := by
  ext p
  change (0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1) ↔
    (0 ≤ p.1 ∧ p.1 ≤ 1 ∧ ‖(fromRevolution.symm p).1‖ ≤ 1)
  have hn := horizontal_norm_eq (fromRevolution.symm p)
  rw [hn]
  have hq : (fromRevolution (fromRevolution.symm p)).2.1 ^ 2 + (fromRevolution (fromRevolution.symm p)).2.2 ^ 2 =
      p.2.1 ^ 2 + p.2.2 ^ 2 := by rw [fromRevolution.apply_symm_apply]
  rw [hq]
  constructor
  · rintro ⟨h0, h1, hr⟩
    refine ⟨h0, h1, ?_⟩
    have hr' : p.2.1 ^ 2 + p.2.2 ^ 2 ≤ (1 : ℝ) ^ 2 := by simpa using hr
    exact (Real.sqrt_le_left (by positivity)).mpr hr'
  · rintro ⟨h0, h1, hr⟩
    refine ⟨h0, h1, ?_⟩
    have hr' := (Real.sqrt_le_left (by positivity)).mp hr
    simpa using hr'

lemma spinHalfBall_preimage : spinHalfBall = fromRevolution.symm ⁻¹' halfBall := by
  ext p
  change (0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1 - p.1 ^ 2) ↔
    (0 ≤ p.1 ∧ p.1 ≤ 1 ∧ ‖(fromRevolution.symm p).1‖ ^ 2 ≤ 1 - p.1 ^ 2)
  have hn := horizontal_norm_eq (fromRevolution.symm p)
  rw [hn]
  have hq : (fromRevolution (fromRevolution.symm p)).2.1 ^ 2 + (fromRevolution (fromRevolution.symm p)).2.2 ^ 2 =
      p.2.1 ^ 2 + p.2.2 ^ 2 := by rw [fromRevolution.apply_symm_apply]
  rw [hq]
  have hs : (Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2)) ^ 2 = p.2.1 ^ 2 + p.2.2 ^ 2 := by
    rw [Real.sq_sqrt]
    positivity
  rw [hs]

/-- The circular volume measure is transported from the standard coordinate model. -/
noncomputable def spinVolume : Measure Spin3 := Measure.map (fromRevolution : Revolution.Point → Spin3) volume

lemma spinCone_volume : spinVolume spinCone = ENNReal.ofReal (Real.pi / 3) := by
  rw [spinVolume, spinCone_preimage, Measure.map_apply]
  have hpre : fromRevolution ⁻¹' (fromRevolution.symm ⁻¹' Revolution.cone) = Revolution.cone := by
    ext q
    change (fromRevolution.symm (fromRevolution q) ∈ Revolution.cone) ↔ (q ∈ Revolution.cone)
    rw [fromRevolution.symm_apply_apply]
  rw [hpre]
  exact Revolution.volume_cone
  · exact fromRevolution_continuous.measurable
  · exact fromRevolution_symm_continuous.measurable Revolution.cone_isClosed.measurableSet

lemma spinCylinder_volume : spinVolume spinCylinder = ENNReal.ofReal Real.pi := by
  rw [spinVolume, spinCylinder_preimage, Measure.map_apply]
  have hpre : fromRevolution ⁻¹' (fromRevolution.symm ⁻¹' Revolution.cylinder) = Revolution.cylinder := by
    ext q
    change (fromRevolution.symm (fromRevolution q) ∈ Revolution.cylinder) ↔ (q ∈ Revolution.cylinder)
    rw [fromRevolution.symm_apply_apply]
  rw [hpre]
  exact Revolution.volume_cylinder
  · exact fromRevolution_continuous.measurable
  · exact fromRevolution_symm_continuous.measurable Revolution.cylinder_isClosed.measurableSet

/-- The half-ball volume is the integral of the circular slice areas. -/
lemma halfBall_volume : volume halfBall = ENNReal.ofReal (2 * Real.pi / 3) := by
  have hs := Revolution.volume_slices (fun z => Real.sqrt (1 - z ^ 2))
    (by continuity) (by intro z hz; positivity)
  have heq : halfBall =
      {p : Revolution.Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ Real.sqrt (1 - p.2 ^ 2)} := by
    ext p
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h0, h1, hr⟩
      refine ⟨h0, h1, ?_⟩
      exact (Real.le_sqrt (norm_nonneg _) (by nlinarith)).mpr hr
    · rintro ⟨h0, h1, hr⟩
      refine ⟨h0, h1, ?_⟩
      have hsq := Real.sq_sqrt (show 0 ≤ 1 - p.2 ^ 2 by nlinarith)
      have hnorm := sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _) |>.mpr hr
      nlinarith
  rw [heq, hs]
  congr 1
  have hi : ∫ z in (0 : ℝ)..1, (Real.sqrt (1 - z ^ 2)) ^ 2 * Real.pi = 2 * Real.pi / 3 := by
    have he : (∫ z in (0 : ℝ)..1, (Real.sqrt (1 - z ^ 2)) ^ 2 * Real.pi) =
        ∫ z in (0 : ℝ)..1, (1 - z ^ 2) * Real.pi := by
      apply intervalIntegral.integral_congr
      intro z hz
      have hz' : z ∈ Set.uIcc (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le zero_le_one]
        exact hz
      have hnonneg : 0 ≤ 1 - z ^ 2 := by
        rw [Set.uIcc_of_le zero_le_one] at hz'
        rcases hz' with ⟨hz0, hz1⟩
        nlinarith [sq_nonneg z]
      change (Real.sqrt (1 - z ^ 2)) ^ 2 * Real.pi = (1 - z ^ 2) * Real.pi
      rw [Real.sq_sqrt hnonneg]
    rw [he]
    simp only [intervalIntegral.integral_mul_const]
    have hp : ∫ z in (0 : ℝ)..1, (1 - z ^ 2) = 2 / 3 := by
      rw [intervalIntegral.integral_sub]
      · simp only [intervalIntegral.integral_const, integral_pow]
        norm_num
      · exact intervalIntegrable_const
      · exact intervalIntegral.intervalIntegrable_pow 2
    rw [hp]
    ring
  exact hi

lemma spinHalfBall_volume : spinVolume spinHalfBall = ENNReal.ofReal (2 * Real.pi / 3) := by
  rw [spinVolume, spinHalfBall_preimage, Measure.map_apply]
  have hpre : fromRevolution ⁻¹' (fromRevolution.symm ⁻¹' halfBall) = halfBall := by
    ext q
    change (fromRevolution.symm (fromRevolution q) ∈ halfBall) ↔ (q ∈ halfBall)
    rw [fromRevolution.symm_apply_apply]
  rw [hpre]
  exact halfBall_volume
  · exact fromRevolution_continuous.measurable
  · have hclosed : IsClosed halfBall := by
      simp only [halfBall, Set.ofPred_and]
      apply IsClosed.inter (isClosed_le continuous_const continuous_snd)
      apply IsClosed.inter (isClosed_le continuous_snd continuous_const)
      exact isClosed_le ((continuous_norm.comp continuous_fst).pow 2)
        (continuous_const.sub (continuous_snd.pow 2))
    exact fromRevolution_symm_continuous.measurable hclosed.measurableSet

lemma spin_volume_ratio_1_2_3 :
    spinVolume spinCone = ENNReal.ofReal (Real.pi / 3) ∧
      spinVolume spinHalfBall = ENNReal.ofReal (2 * Real.pi / 3) ∧
      spinVolume spinCylinder = ENNReal.ofReal Real.pi := by
  exact ⟨spinCone_volume, spinHalfBall_volume, spinCylinder_volume⟩

lemma spin3_radius_eq (p : Spin3) :
    radius spin3Law p = Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2) := by
  rw [radius, spin3_horizontal_form]
  congr 1
  ring

lemma spin3_metric_self_eq (p : Spin3) :
    metric spin3Law p p = p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 := by
  rw [metric_self, spin3_horizontal_form]
  change p.1 ^ 2 + (p.2.1 * p.2.1 + p.2.2 * p.2.2) = p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2
  ring

lemma spinCone_eq_coneBall :
    spinCone = {p : Spin3 | p ∈ ConeBall spin3Law ∧ 0 ≤ spin3Law.trace p} := by
  ext p
  simp only [spinCone, Set.mem_ofPred_eq, mem_cone_iff, spin3_radius_eq]
  change (0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2.1 ^ 2 + p.2.2 ^ 2 ≤ (1 - p.1) ^ 2) ↔
    (|p.1| + Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2) ≤ 1 ∧ 0 ≤ p.1)
  constructor
  · rintro ⟨h0, h1, hr⟩
    refine ⟨?_, h0⟩
    rw [abs_of_nonneg h0]
    have hs : Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2) ≤ 1 - p.1 :=
      (Real.sqrt_le_left (by linarith)).mpr hr
    linarith
  · rintro ⟨hc, h0⟩
    rw [abs_of_nonneg h0] at hc
    have hsqrt0 : 0 ≤ Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2) := Real.sqrt_nonneg _
    have h1 : p.1 ≤ 1 := by linarith
    have hs : Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2) ≤ 1 - p.1 := by linarith
    exact ⟨h0, h1, (Real.sqrt_le_left (by linarith)).mp hs⟩

lemma spinHalfBall_eq_metricBall :
    spinHalfBall = {p : Spin3 | 0 ≤ spin3Law.trace p ∧ metric spin3Law p p ≤ 1} := by
  ext p
  simp only [spinHalfBall, Set.mem_ofPred_eq, spin3_metric_self_eq]
  change (0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1 - p.1 ^ 2) ↔
    (0 ≤ p.1 ∧ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1)
  constructor
  · rintro ⟨h0, _, hr⟩
    exact ⟨h0, by linarith⟩
  · rintro ⟨h0, hm⟩
    have hp2 : 0 ≤ p.2.1 ^ 2 + p.2.2 ^ 2 := by positivity
    have h1 : p.1 ≤ 1 := by nlinarith
    exact ⟨h0, h1, by linarith⟩

lemma spinCylinder_eq_cylinderBall :
    spinCylinder = {p : Spin3 | p ∈ CylinderBall spin3Law ∧ 0 ≤ spin3Law.trace p} := by
  ext p
  simp only [spinCylinder, Set.mem_ofPred_eq, mem_cylinder_iff, spin3_radius_eq]
  change (0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1) ↔
    (max (|p.1|) (Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2)) ≤ 1 ∧ 0 ≤ p.1)
  constructor
  · rintro ⟨h0, h1, hr⟩
    refine ⟨max_le ?_ ?_, h0⟩
    · rwa [abs_of_nonneg h0]
    · have hr' : p.2.1 ^ 2 + p.2.2 ^ 2 ≤ (1 : ℝ) ^ 2 := by simpa using hr
      exact (Real.sqrt_le_left (by positivity)).mpr hr'
  · rintro ⟨hm, h0⟩
    have h1 : p.1 ≤ 1 := by
      have ha : |p.1| ≤ 1 := (le_max_left _ _).trans hm
      rwa [abs_of_nonneg h0] at ha
    have hr : p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1 := by
      have hs : Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2) ≤ 1 := (le_max_right _ _).trans hm
      have hr' := (Real.sqrt_le_left (by positivity)).mp hs
      simpa using hr'
    exact ⟨h0, h1, hr⟩

/-- Archimedes `1 : 2 : 3` volumes stated directly on the positive-trace halves of the
derived `ConeBall`, `metric` unit ball, and `CylinderBall` of `spin3Law`. -/
theorem derived_volume_1_2_3 :
    spinVolume {p | p ∈ ConeBall spin3Law ∧ 0 ≤ spin3Law.trace p} =
      ENNReal.ofReal (Real.pi / 3) ∧
    spinVolume {p | 0 ≤ spin3Law.trace p ∧ metric spin3Law p p ≤ 1} =
      ENNReal.ofReal (2 * Real.pi / 3) ∧
    spinVolume {p | p ∈ CylinderBall spin3Law ∧ 0 ≤ spin3Law.trace p} =
      ENNReal.ofReal Real.pi := by
  rw [← spinCone_eq_coneBall, ← spinHalfBall_eq_metricBall, ← spinCylinder_eq_cylinderBall]
  exact spin_volume_ratio_1_2_3

end

end Obelisk.Substrate
