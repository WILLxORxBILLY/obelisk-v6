import Mathlib

/-!
# Volumes of solids of revolution over the unit height

The ambient space `EuclideanSpace ℝ (Fin 2) × ℝ`, the cone and the cylinder of unit height on the
unit base circle, the volume of a height-sliced solid of revolution, and the volumes `π / 3` and
`π` of the cone and the cylinder. `ObeliskV6/Analysis/Substrate/Volumes.lean` carries these to
the circular spin factor.

A reading: it adds the Euclidean plane, its norm and the Lebesgue volume, none of which is in
`Obelisk/Primitives.lean`.

The definitions, statements and proofs are those of the geometry module of obelisk v1 in the
archive (`archive/`, part `V1`, module `Geometry`, namespace `ObeliskV1`), restated here in
namespace `Obelisk.Substrate.Revolution` so that no live module imports the archive.
-/

namespace Obelisk.Substrate.Revolution

open Real MeasureTheory

noncomputable section

/-- The ambient space: the horizontal plane times height. -/
abbrev Point := EuclideanSpace ℝ (Fin 2) × ℝ

/-- The cone of revolution: unit height, base radius 1, radius `1 - z` at height `z`. -/
def cone : Set Point := {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ 1 - p.2}

/-- The cylinder on the same base circle, up to the height of the point `A`. -/
def cylinder : Set Point := {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ 1}

theorem cone_isClosed : IsClosed cone := by
  simp only [cone, Set.setOf_and]
  apply IsClosed.inter (isClosed_le continuous_const continuous_snd)
  apply IsClosed.inter (isClosed_le continuous_snd continuous_const)
  exact isClosed_le (continuous_norm.comp continuous_fst) (continuous_const.sub continuous_snd)

theorem cylinder_isClosed : IsClosed cylinder := by
  simp only [cylinder, Set.setOf_and]
  apply IsClosed.inter (isClosed_le continuous_const continuous_snd)
  apply IsClosed.inter (isClosed_le continuous_snd continuous_const)
  exact isClosed_le (continuous_norm.comp continuous_fst) continuous_const

/-- Volume of a height-sliced solid of revolution with radius `r z` at height `z ∈ [0,1]`. -/
theorem volume_slices (r : ℝ → ℝ) (hr : Continuous r) (hr0 : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ r z) :
    volume {p : Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ r p.2} =
      ENNReal.ofReal (∫ z in (0 : ℝ)..1, r z ^ 2 * π) := by
  have hmeas : MeasurableSet {p : Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ r p.2} := by
    apply IsClosed.measurableSet
    simp only [Set.setOf_and]
    apply IsClosed.inter (isClosed_le continuous_const continuous_snd)
    apply IsClosed.inter (isClosed_le continuous_snd continuous_const)
    exact isClosed_le (continuous_norm.comp continuous_fst) (hr.comp continuous_snd)
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmeas]
  have hslice : ∀ z : ℝ, (fun x : EuclideanSpace ℝ (Fin 2) => (x, z)) ⁻¹'
      {p : Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ r p.2} =
      if z ∈ Set.Icc (0 : ℝ) 1 then Metric.closedBall 0 (r z) else ∅ := by
    intro z
    ext x
    by_cases hz : z ∈ Set.Icc (0 : ℝ) 1
    · simp [hz, hz.1, hz.2]
    · simp only [Set.mem_Icc, not_and_or, not_le] at hz
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc]
      rcases hz with hz | hz <;> simp [not_le.mpr hz]
  simp_rw [hslice]
  have : (fun z : ℝ => volume (if z ∈ Set.Icc (0 : ℝ) 1 then
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r z) else ∅)) =
      Set.indicator (Set.Icc (0 : ℝ) 1) (fun z => ENNReal.ofReal (r z ^ 2 * π)) := by
    funext z
    by_cases hz : z ∈ Set.Icc (0 : ℝ) 1
    · simp only [hz, ite_true, Set.indicator_of_mem, EuclideanSpace.volume_closedBall_fin_two]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (hr0 z hz)]
    · simp [hz]
  rw [this, lintegral_indicator measurableSet_Icc]
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  rw [ofReal_integral_eq_lintegral_ofReal]
  · exact (hr.pow 2 |>.mul continuous_const).integrableOn_Icc
  · exact Filter.Eventually.of_forall fun z => by positivity

/-- The cone's volume is π/3. -/
theorem volume_cone : volume cone = ENNReal.ofReal (π / 3) := by
  have := volume_slices (fun z => 1 - z) (continuous_const.sub continuous_id) ?_
  · rw [show cone = {p : Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ (fun z => 1 - z) p.2} from rfl, this]
    congr 1
    have : ∫ z in (0 : ℝ)..1, (1 - z) ^ 2 * π = π / 3 := by
      simp only [intervalIntegral.integral_mul_const]
      have h := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ 2) (a := 0) (b := 1) 1
      simp only [sub_zero, sub_self] at h
      rw [h, integral_pow]; ring
    exact this
  · intro z hz; linarith [hz.2]

/-- The cylinder's volume is π. -/
theorem volume_cylinder : volume cylinder = ENNReal.ofReal π := by
  have := volume_slices (fun _ => 1) continuous_const (fun _ _ => zero_le_one)
  rw [show cylinder = {p : Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ (fun _ => (1 : ℝ)) p.2} from rfl,
    this]
  congr 1; simp

end

end Obelisk.Substrate.Revolution
