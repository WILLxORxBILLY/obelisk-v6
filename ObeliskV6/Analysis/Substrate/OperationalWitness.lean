import ObeliskV6.Analysis.Substrate.OperationalAffineModel

/-!
# The operational axioms have a model: the segment

Mathlib, over `ℝ`. `OperationalAffineModel.exists_quadraticLaw_geometry` reconstructs the quadratic
law from any `AffineReciprocalModel`. This module exhibits one, so that theorem is not vacuous: the
segment `[−1, 1]` with its two pure states `±1` and the reciprocal response `(1 + p x)/2`.

**Proved.**
* `segmentModel`: the segment satisfies every field of `AffineReciprocalModel`.
* `model_exists`: the structure is inhabited.
* `segment_reconstructs`: the reconstruction theorem applies to it.
-/

namespace Obelisk.Substrate.Operational

open Set

theorem segment_pure {p : ℝ} (hp : p ∈ (Icc (-1 : ℝ) 1).extremePoints ℝ) : p = -1 ∨ p = 1 := by
  rw [Set.extremePoints_Icc (by norm_num)] at hp
  simpa using hp

theorem one_pure : (1 : ℝ) ∈ (Icc (-1 : ℝ) 1).extremePoints ℝ := by
  rw [Set.extremePoints_Icc (by norm_num)]; simp

theorem neg_one_pure : (-1 : ℝ) ∈ (Icc (-1 : ℝ) 1).extremePoints ℝ := by
  rw [Set.extremePoints_Icc (by norm_num)]; simp

/-- The reciprocal response of the pure state `p` to the point `x`: `(1 + p x)/2`. -/
noncomputable def segmentEffect (p : ℝ) : ℝ →ᵃ[ℝ] ℝ where
  toFun x := (1 + p * x) / 2
  linear := (p / 2) • LinearMap.id
  map_vadd' x v := by
    simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    ring

theorem segmentEffect_apply (p x : ℝ) : segmentEffect p x = (1 + p * x) / 2 := rfl

/-- **The segment is a model of the operational axioms.** -/
noncomputable def segmentModel : AffineReciprocalModel ℝ where
  state := Icc (-1) 1
  nonempty := ⟨0, by norm_num⟩
  convex := convex_Icc _ _
  spans := affineSpan_eq_top_of_nonempty_interior (by
    rw [(convex_Icc (-1 : ℝ) 1).convexHull_eq, interior_Icc]; exact ⟨0, by norm_num⟩)
  effect p := segmentEffect p
  calibrated p := by
    rw [segmentEffect_apply]
    rcases segment_pure p.2 with h | h <;> rw [h] <;> norm_num
  effect_range p x hx := by
    rw [segmentEffect_apply]
    obtain ⟨h1, h2⟩ := hx
    rcases segment_pure p.2 with h | h <;> rw [h] <;> constructor <;> linarith
  reciprocal p q := by
    rw [segmentEffect_apply, segmentEffect_apply, mul_comm]
  spectral x hx := by
    obtain ⟨h1, h2⟩ := hx
    refine ⟨⟨1, one_pure⟩, ⟨-1, neg_one_pure⟩, (1 + x) / 2, by linarith, by linarith, ?_, ?_⟩
    · show segmentEffect 1 (-1) = 0
      rw [segmentEffect_apply]; norm_num
    · simp only [smul_eq_mul]; ring

/-- The operational axioms are consistent: the structure is inhabited. -/
theorem model_exists : Nonempty (AffineReciprocalModel ℝ) := ⟨segmentModel⟩

/-- The reconstruction theorem applies to the segment. -/
theorem segment_reconstructs :
    ∃ c : ℝ, ∃ J : QuadraticLaw (ℝ × ℝ),
      c ∈ segmentModel.state ∧ J.e = prepare c :=
  let ⟨c, J, hc, he, _⟩ := segmentModel.exists_quadraticLaw_geometry
  ⟨c, J, hc, he⟩

end Obelisk.Substrate.Operational
