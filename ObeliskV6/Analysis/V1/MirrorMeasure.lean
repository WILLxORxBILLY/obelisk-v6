import Mathlib
import ObeliskV6.Analysis.V1.ConeMirror

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/MirrorMeasure.lean` at branch `claude/polarity-axes-488038`, commit `ea7dd80c`; Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The mirror and volume on the off-axis, below-the-top region

Agent-written (Claude Code subagent alpha-trion, worker session `polarity-axes-488038`),
2026-11-15, **tracker #246**.

Write `r = ‖x‖` for the distance of a place `p = (x, h)` from the centre line and `D = 1 - h` for
its depth below the apex. `quarter` is the set of places off the centre line and below the top
(`0 < r`, `h < 1`). `ConeMirror.mirrorPt` sends `(x, h)` to `((D / r) • x, 1 - r)`.

What is proved (plain words):

* `mirrorPt` carries `quarter` onto itself and is one-to-one there (`mapsTo_mirrorPt_quarter`,
  `image_mirrorPt_quarter`, `injOn_mirrorPt_quarter`).
* At every place off the centre line, `mirrorPt` has derivative `mirrorDeriv p`
  (`hasFDerivAt_mirrorPt`), whose determinant is `-(D / r)` (`det_mirrorDeriv`).
* Change of variables (`integral_mirror_quarter`): for every real function `f`, the integral over
  `quarter` of `(D / r) * f (mirrorPt p)` equals the integral over `quarter` of `f`, with no
  integrability hypothesis (both sides are Bochner integrals, read as zero when not integrable).
* Integrability matches (`integrableOn_mirror_quarter`): `(D / r) * f (mirrorPt p)` is integrable on
  `quarter` exactly when `f` is.

Route: Mathlib's change-of-variables theorems for an injective map differentiable on a measurable
set (`integral_image_eq_integral_abs_det_fderiv_smul`,
`integrableOn_image_iff_integrableOn_abs_det_fderiv_smul`), applied to `mirrorPt` on `quarter`;
the determinant is computed in the standard basis of `EuclideanSpace ℝ (Fin 2) × ℝ`.
-/

namespace ObeliskV1.MirrorMeasure

open MeasureTheory Set ObeliskV1

noncomputable section

/-- The places off the centre line and below the top. -/
def quarter : Set Point := {p | 0 < ‖p.1‖ ∧ p.2 < 1}

theorem isOpen_quarter : IsOpen quarter := by
  show IsOpen ({p : Point | (0:ℝ) < ‖p.1‖} ∩ {p : Point | p.2 < 1})
  exact (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).inter
    (isOpen_lt continuous_snd continuous_const)

theorem measurableSet_quarter : MeasurableSet quarter := isOpen_quarter.measurableSet

/-- The mirror written out. -/
theorem mirrorPt_apply (p : Point) :
    ConeMirror.mirrorPt p = (((1 - p.2) / ‖p.1‖) • p.1, 1 - ‖p.1‖) := rfl

/-- The mirror keeps a place off the centre line and below the top in that region. -/
theorem mapsTo_mirrorPt_quarter : MapsTo ConeMirror.mirrorPt quarter quarter := by
  intro p hp
  obtain ⟨hr, hh⟩ := hp
  have hD : 0 < 1 - p.2 := by linarith
  refine ⟨?_, ?_⟩
  · rw [mirrorPt_apply, norm_smul_of_nonneg (div_nonneg hD.le hr.le), div_mul_cancel₀ _ hr.ne']
    exact hD
  · rw [mirrorPt_apply]; simp only; linarith

/-- The mirror is one-to-one on the region. -/
theorem injOn_mirrorPt_quarter : InjOn ConeMirror.mirrorPt quarter := by
  intro p hp q hq hpq
  rw [← ConeMirror.mirrorPt_mirrorPt hp.1 hp.2, ← ConeMirror.mirrorPt_mirrorPt hq.1 hq.2, hpq]

/-- The mirror carries the region onto itself. -/
theorem image_mirrorPt_quarter : ConeMirror.mirrorPt '' quarter = quarter := by
  refine Subset.antisymm mapsTo_mirrorPt_quarter.image_subset fun p hp => ?_
  exact ⟨ConeMirror.mirrorPt p, mapsTo_mirrorPt_quarter hp,
    ConeMirror.mirrorPt_mirrorPt hp.1 hp.2⟩

/-- The derivative of the mirror at `p`: it sends a change `(u, k)` to
`((D / r) • u + (-(D / r ^ 3) * ⟪x, u⟫ - k / r) • x, -(⟪x, u⟫ / r))`. -/
def mirrorDeriv (p : Point) : Point →L[ℝ] Point :=
  ((((1 - p.2) / ‖p.1‖) • ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) +
    (-((1 - p.2) / ‖p.1‖ ^ 3) • (innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
      - ‖p.1‖⁻¹ • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).smulRight p.1).prod
  (-(‖p.1‖⁻¹ • (innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)))

/-- Off the centre line, the mirror has derivative `mirrorDeriv p`. -/
theorem hasFDerivAt_mirrorPt {p : Point} (hr : 0 < ‖p.1‖) :
    HasFDerivAt ConeMirror.mirrorPt (mirrorDeriv p) p := by
  have hsq : HasFDerivAt (fun q : Point => ‖q.1‖ ^ 2)
      ((2 • innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)) p :=
    (hasStrictFDerivAt_norm_sq p.1).hasFDerivAt.comp p hasFDerivAt_fst
  have hn := hsq.sqrt (by positivity)
  have hinv := (hasDerivAt_inv (by positivity : √(‖p.1‖ ^ 2) ≠ 0)).comp_hasFDerivAt p hn
  have hg := ((hasFDerivAt_snd (p := p)).const_sub 1).mul hinv
  have hm := (hg.smul (hasFDerivAt_fst (p := p))).prodMk (hn.const_sub 1)
  have hfun : (fun x : Point =>
      ((((fun x : Point => 1 - x.2) * (fun y : ℝ => y⁻¹) ∘ fun y : Point => √(‖y.1‖ ^ 2)) •
        Prod.fst) x, 1 - √(‖x.1‖ ^ 2))) = ConeMirror.mirrorPt := by
    funext q
    simp only [mirrorPt_apply, Pi.smul_apply', Pi.mul_apply, Function.comp_apply,
      Real.sqrt_sq (norm_nonneg _), div_eq_mul_inv]
  rw [hfun] at hm
  have hne := hr.ne'
  refine hm.congr_fderiv (ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_)
  · simp [mirrorDeriv, Real.sqrt_sq (norm_nonneg _)]
    match_scalars
    · field_simp
    · field_simp; ring
  · simp [mirrorDeriv, Real.sqrt_sq (norm_nonneg _)]
    field_simp

/-- The standard basis of `EuclideanSpace ℝ (Fin 2) × ℝ`. -/
def basisPoint : Module.Basis (Fin 2 ⊕ Unit) ℝ Point :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.prod (Module.Basis.singleton Unit ℝ)

/-- Numbering of the basis by `Fin 3`. -/
def basisIndex : Fin 2 ⊕ Unit ≃ Fin 3 :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.equivPUnit (Fin 1)).symm).trans finSumFinEquiv

/-- The determinant of the mirror's derivative is `-(D / r)`. -/
theorem det_mirrorDeriv {p : Point} (hr : 0 < ‖p.1‖) :
    (mirrorDeriv p).det = -((1 - p.2) / ‖p.1‖) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisPoint,
    ← Matrix.det_reindex_self basisIndex, Matrix.det_fin_three]
  have e0 : basisIndex.symm 0 = Sum.inl 0 := rfl
  have e1 : basisIndex.symm 1 = Sum.inl 1 := rfl
  have e2 : basisIndex.symm 2 = Sum.inr () := rfl
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e0, e1, e2, LinearMap.toMatrix_apply,
    basisPoint, Module.Basis.prod_apply, Module.Basis.prod_repr_inl, Module.Basis.prod_repr_inr]
  simp [mirrorDeriv, EuclideanSpace.inner_single_right]
  have h2 : ‖p.1‖ ^ 2 = p.1.ofLp 0 ^ 2 + p.1.ofLp 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
  have hne := hr.ne'
  field_simp
  linear_combination (1 - p.2) * ‖p.1‖ ^ 2 * h2

/-- On the region the size of the determinant is `D / r`. -/
theorem abs_det_mirrorDeriv {p : Point} (hp : p ∈ quarter) :
    |(mirrorDeriv p).det| = (1 - p.2) / ‖p.1‖ := by
  rw [det_mirrorDeriv hp.1, abs_neg, abs_of_nonneg]
  exact div_nonneg (by linarith [hp.2]) hp.1.le

/-- **Change of variables under the mirror**, with no integrability hypothesis. -/
theorem integral_mirror_quarter (f : Point → ℝ) :
    ∫ p in quarter, ((1 - p.2) / ‖p.1‖) * f (ConeMirror.mirrorPt p) = ∫ p in quarter, f p := by
  have key := integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_quarter
    (fun p hp => (hasFDerivAt_mirrorPt hp.1).hasFDerivWithinAt) injOn_mirrorPt_quarter f
  rw [image_mirrorPt_quarter] at key
  rw [key]
  refine setIntegral_congr_fun measurableSet_quarter fun p hp => ?_
  simp only [smul_eq_mul, abs_det_mirrorDeriv hp]

/-- **Integrability under the mirror**: the weighted pull-back is integrable on the region exactly
when the function is. -/
theorem integrableOn_mirror_quarter (f : Point → ℝ) :
    IntegrableOn (fun p => ((1 - p.2) / ‖p.1‖) * f (ConeMirror.mirrorPt p)) quarter ↔
      IntegrableOn f quarter := by
  have key := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_quarter
    (fun p hp => (hasFDerivAt_mirrorPt hp.1).hasFDerivWithinAt) injOn_mirrorPt_quarter f
  rw [image_mirrorPt_quarter] at key
  rw [key]
  refine integrableOn_congr_fun (fun p hp => ?_) measurableSet_quarter
  simp only [smul_eq_mul, abs_det_mirrorDeriv hp]

end

end ObeliskV1.MirrorMeasure
