import Mathlib
import ObeliskV6.Analysis.V3.ConeMirror

/-! **Carried into v6** from obelisk-v3 `lean/Mathlib/ObeliskMathlib/MirrorMeasure.lean` (Lean 4.34, Mathlib v4.34.0). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels such as `R-026` are v3's. -/


/-!
# The mirror and volume off the axis, below the top

Nothing here is canon. Restated from `StrandedV1/MirrorMeasure.lean` on
`ObeliskV3M.ConeMirror.mirrorPt`.

`quarter` is `0 < ‖x‖` and `h < 1`. There `mirrorPt` is a bijection, its derivative has
determinant `-(D / r)`, and `∫ (D / r) f(mirrorPt p) = ∫ f`. The factor `D / r` is the
absolute Jacobian. The unitary half-density `√(D / r)` is in `FourChannels.lean`.
-/

namespace ObeliskV3M.MirrorMeasure

open MeasureTheory Set ObeliskV3M.ConeMirror

noncomputable section

/-- The places off the centre line and below the top. -/
def quarter : Set Point := {p | 0 < ‖p.1‖ ∧ p.2 < 1}

theorem isOpen_quarter : IsOpen quarter := by
  show IsOpen ({p : Point | (0 : ℝ) < ‖p.1‖} ∩ {p : Point | p.2 < 1})
  exact (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).inter
    (isOpen_lt continuous_snd continuous_const)

theorem measurableSet_quarter : MeasurableSet quarter := isOpen_quarter.measurableSet

/-- The mirror written out. -/
theorem mirrorPt_apply (p : Point) :
    mirrorPt p = (((1 - p.2) / ‖p.1‖) • p.1, 1 - ‖p.1‖) := rfl

/-- The mirror keeps a place off the centre line and below the top in that region. -/
theorem mapsTo_mirrorPt_quarter : MapsTo mirrorPt quarter quarter := by
  intro p hp
  obtain ⟨hr, hh⟩ := hp
  have hD : 0 < 1 - p.2 := by linarith
  refine ⟨?_, ?_⟩
  · rw [mirrorPt_apply, norm_smul_of_nonneg (div_nonneg hD.le hr.le), div_mul_cancel₀ _ hr.ne']
    exact hD
  · rw [mirrorPt_apply]; simp only; linarith

/-- The mirror is one-to-one on the region. -/
theorem injOn_mirrorPt_quarter : InjOn mirrorPt quarter := by
  intro p hp q hq hpq
  rw [← mirrorPt_mirrorPt hp.1 hp.2, ← mirrorPt_mirrorPt hq.1 hq.2, hpq]

/-- The mirror carries the region onto itself. -/
theorem image_mirrorPt_quarter : mirrorPt '' quarter = quarter := by
  refine Subset.antisymm mapsTo_mirrorPt_quarter.image_subset fun p hp => ?_
  exact ⟨mirrorPt p, mapsTo_mirrorPt_quarter hp,
    mirrorPt_mirrorPt hp.1 hp.2⟩

/-- The derivative of the mirror at `p`: it sends a change `(u, k)` to
`((D / r) • u + (-(D / r ^ 3) * ⟪x, u⟫ - k / r) • x, -(⟪x, u⟫ / r))`. -/
def mirrorDeriv (p : Point) : Point →L[ℝ] Point :=
  ((((1 - p.2) / ‖p.1‖) • ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) +
    (-((1 - p.2) / ‖p.1‖ ^ 3) • (innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
      - ‖p.1‖⁻¹ • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).smulRight p.1).prod
  (-(‖p.1‖⁻¹ • (innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)))

/-- Off the centre line, the mirror has derivative `mirrorDeriv p`. -/
theorem hasFDerivAt_mirrorPt {p : Point} (hr : 0 < ‖p.1‖) :
    HasFDerivAt mirrorPt (mirrorDeriv p) p := by
  have hsq : HasFDerivAt (fun q : Point => ‖q.1‖ ^ 2)
      ((2 • innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)) p :=
    (hasStrictFDerivAt_norm_sq p.1).hasFDerivAt.comp p hasFDerivAt_fst
  have hn := hsq.sqrt (by positivity)
  have hinv := (hasDerivAt_inv (by positivity : √(‖p.1‖ ^ 2) ≠ 0)).comp_hasFDerivAt p hn
  have hg := ((hasFDerivAt_snd (p := p)).const_sub 1).mul hinv
  have hm := (hg.smul (hasFDerivAt_fst (p := p))).prodMk (hn.const_sub 1)
  have hfun : (fun x : Point =>
      ((((fun x : Point => 1 - x.2) * (fun y : ℝ => y⁻¹) ∘ fun y : Point => √(‖y.1‖ ^ 2)) •
        Prod.fst) x, 1 - √(‖x.1‖ ^ 2))) = mirrorPt := by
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

/-- The product of the two Lebesgue measures is the volume on `Point`, and it is a Haar measure
because it is the Haar measure of the product of the standard orthonormal bases. -/
instance : Measure.IsAddHaarMeasure (volume : Measure Point) := by
  let bE := (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 2))).toBasis
  let bR := (stdOrthonormalBasis ℝ ℝ).toBasis
  have hE : bE.addHaar = (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 2))).addHaar_eq_volume
  have hR : bR.addHaar = (volume : Measure ℝ) := (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume
  have hvol : (volume : Measure Point) =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (volume : Measure ℝ) :=
    Measure.volume_eq_prod _ _
  have h : (bE.prod bR).addHaar = (volume : Measure Point) := by
    rw [Module.Basis.prod_addHaar, hE, hR, hvol]
  exact h ▸ isAddHaarMeasure_basis_addHaar (bE.prod bR)

/-- **Change of variables under the mirror**, with no integrability hypothesis. -/
theorem integral_mirror_quarter (f : Point → ℝ) :
    ∫ p in quarter, ((1 - p.2) / ‖p.1‖) * f (mirrorPt p) = ∫ p in quarter, f p := by
  have key := integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_quarter
    (fun p hp => (hasFDerivAt_mirrorPt hp.1).hasFDerivWithinAt) injOn_mirrorPt_quarter f
  rw [image_mirrorPt_quarter] at key
  rw [key]
  refine setIntegral_congr_fun measurableSet_quarter fun p hp => ?_
  simp only [smul_eq_mul, abs_det_mirrorDeriv hp]

/-- **Integrability under the mirror**: the weighted pull-back is integrable on the region exactly
when the function is. -/
theorem integrableOn_mirror_quarter (f : Point → ℝ) :
    IntegrableOn (fun p => ((1 - p.2) / ‖p.1‖) * f (mirrorPt p)) quarter ↔
      IntegrableOn f quarter := by
  have key := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_quarter
    (fun p hp => (hasFDerivAt_mirrorPt hp.1).hasFDerivWithinAt) injOn_mirrorPt_quarter f
  rw [image_mirrorPt_quarter] at key
  rw [key]
  refine integrableOn_congr_fun (fun p hp => ?_) measurableSet_quarter
  simp only [smul_eq_mul, abs_det_mirrorDeriv hp]

end

end ObeliskV3M.MirrorMeasure
