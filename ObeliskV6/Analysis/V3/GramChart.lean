import Mathlib

/-! **Carried into v6** from obelisk-v3 `lean/Mathlib/ObeliskMathlib/GramChart.lean` (Lean 4.34, Mathlib v4.34.0). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels such as `R-026` are v3's. -/


/-!
# Gram matrices of product modes, and the height chart that absorbs the taper

Not canon. This machine-checks the two hand-proved theorems of
`theory/dynamics/density-pyramid-cylinder-audit.md`: Theorem 7 (ring reduction, §2) and
Theorem 8 (generalized Theorem 6, §3).

## How the objects are represented

* A mode is a real function (the square root of a density). Its Gram entry against a measure is
  `gram μ φ i j = (∫ φᵢ φⱼ) / √((∫ φᵢ φᵢ) (∫ φⱼ φⱼ))`.
* The cone interior is written in the coordinates of `canon/geometry.md`: depth `D = 1 − h`,
  relative radius `ρ = r / D` and angle `θ`, as points `((D, ρ), θ)`. Its volume element there is
  `D² ρ dρ dD dθ`. A mode `a(D) g(D) F(ρ) A(θ)` therefore sees the weight `w(D) = a(D)² D²` in
  depth and `ρ` in relative radius (`coneMeasure d₀ d₁ w`).
* A height chart is a map `W` on `[d₀, d₁]` that is injective and has derivative `w`. The
  comparison space is the flat product `dz ⊗ R² ρ dρ ⊗ dθ` on `W([d₀, d₁]) × [0, 1] × [0, 2π]`
  (`chartMeasure`). A solid cylinder of radius `R` carries exactly this measure. No cylinder enters
  the model: it is the space a rival model with the same cells would use.

## What is proved

1. `integral_prod_modes`, `gram_prod` (Theorem 7, ring reduction). If each mode is a product of a
   factor on each of two coordinate blocks, then each inner product is the product of the factors'
   inner products. The Gram matrix is then the entrywise product of the two factors' Gram matrices.
   A cone and any rival with the same angular factors can differ only through the depth–radial
   factor.
2. `depth_integral_chart` (one-variable change of variables). If `W' = w ≥ 0` and the transplanted
   depth profiles satisfy `g̃ ∘ W = g` on `[d₀, d₁]`, then `∫_{W[d₀,d₁]} g̃ᵢ g̃ⱼ = ∫_{[d₀,d₁]} w gᵢ gⱼ`.
3. `gram_cone_eq_gram_chart` (Theorem 8). Cone modes `gᵢ(D) Fᵢ(ρ) Aᵢ(θ)` and their transplants
   `g̃ᵢ(z) Fᵢ(ρ) Aᵢ(θ)` on the flat product have the same Gram matrix, for every `R ≠ 0` and any
   meridional profiles, relative-radius profiles and angular bumps. The two named charts are
   `gram_cone_eq_gram_chart_volume` (`L²` volume modes, `z = D³/3`) and
   `gram_cone_eq_gram_chart_area` (area-balanced modes, `z = D²/2`, which is Theorem 6's `u`).

## What is not covered

* Radial profiles in physical radius `r = ρ D` (Route B's partner profiles). There the depth and
  radius do not separate, and the theory note's Proposition 9 (absorption by a re-weighted height
  axis) is numerical only.
* Result 10 (the gradient budget picks the layout) and the lab probes.
* The ring layout itself (cells evenly spaced in angle). Theorem 7 is stated for any family of
  product modes, so it covers rings as a special case.
-/

namespace ObeliskV3M.GramChart

open MeasureTheory Set
open scoped NNReal ENNReal

variable {ι : Type*}

/-- Gram entry of real modes `φ` against a measure `μ`: the normalized inner product. -/
noncomputable def gram {α : Type*} [MeasurableSpace α] (μ : Measure α) (φ : ι → α → ℝ)
    (i j : ι) : ℝ :=
  (∫ x, φ i x * φ j x ∂μ) / Real.sqrt ((∫ x, φ i x * φ i x ∂μ) * ∫ x, φ j x * φ j x ∂μ)

/-! ## Theorem 7: product modes factor -/

section Product

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
  [SigmaFinite μ] [SigmaFinite ν]

/-- **Ring reduction, inner products.** The inner product of two product modes is the product of
their factors' inner products. -/
theorem integral_prod_modes (P : ι → α → ℝ) (A : ι → β → ℝ) (i j : ι) :
    ∫ z, (P i z.1 * A i z.2) * (P j z.1 * A j z.2) ∂μ.prod ν
      = (∫ x, P i x * P j x ∂μ) * ∫ y, A i y * A j y ∂ν := by
  have h : (fun z : α × β => (P i z.1 * A i z.2) * (P j z.1 * A j z.2))
      = fun z => (P i z.1 * P j z.1) * (A i z.2 * A j z.2) := by
    funext z
    ring
  rw [h]
  exact integral_prod_mul (fun x => P i x * P j x) (fun y => A i y * A j y)

/-- **Theorem 7 (ring reduction).** The Gram matrix of product modes is the entrywise product of
the two factors' Gram matrices. -/
theorem gram_prod (P : ι → α → ℝ) (A : ι → β → ℝ) (i j : ι) :
    gram (μ.prod ν) (fun k z => P k z.1 * A k z.2) i j = gram μ P i j * gram ν A i j := by
  simp only [gram]
  rw [integral_prod_modes μ ν P A i j, integral_prod_modes μ ν P A i i,
    integral_prod_modes μ ν P A j j]
  have hPi : 0 ≤ ∫ x, P i x * P i x ∂μ := integral_nonneg fun x => mul_self_nonneg _
  have hPj : 0 ≤ ∫ x, P j x * P j x ∂μ := integral_nonneg fun x => mul_self_nonneg _
  rw [show (∫ x, P i x * P i x ∂μ) * (∫ y, A i y * A i y ∂ν) *
        ((∫ x, P j x * P j x ∂μ) * ∫ y, A j y * A j y ∂ν)
      = ((∫ x, P i x * P i x ∂μ) * ∫ x, P j x * P j x ∂μ) *
        ((∫ y, A i y * A i y ∂ν) * ∫ y, A j y * A j y ∂ν) by ring,
    Real.sqrt_mul (mul_nonneg hPi hPj), mul_div_mul_comm]

/-- Two spaces that share the angular factor and agree on the other factor's Gram matrix have the
same Gram matrix. -/
theorem gram_prod_congr {μ' : Measure α} [SigmaFinite μ'] (P P' : ι → α → ℝ) (A : ι → β → ℝ)
    (i j : ι) (h : gram μ P i j = gram μ' P' i j) :
    gram (μ.prod ν) (fun k z => P k z.1 * A k z.2) i j
      = gram (μ'.prod ν) (fun k z => P' k z.1 * A k z.2) i j := by
  rw [gram_prod, gram_prod, h]

end Product

/-! ## The cone and the flat comparison product -/

/-- The cone's depth factor: Lebesgue measure on `[d₀, d₁]` with density `w`. For amplitude
`a(D)`, `w = a² D²`: `D²` for `L²` volume modes, `D` for area-balanced modes. -/
noncomputable abbrev depthMeasure (d₀ d₁ : ℝ) (w : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Icc d₀ d₁)).withDensity fun x => ((w x).toNNReal : ℝ≥0∞)

/-- Relative-radius factor `c ρ dρ` on `[0, 1]`: `c = 1` on the cone, `c = R²` on the flat product. -/
noncomputable abbrev radialMeasure (c : ℝ) : Measure ℝ :=
  (volume.restrict (Icc (0 : ℝ) 1)).withDensity fun ρ => ((c * ρ).toNNReal : ℝ≥0∞)

/-- Angle factor: Lebesgue measure on `[0, 2π]`. -/
noncomputable abbrev angleMeasure : Measure ℝ :=
  volume.restrict (Icc (0 : ℝ) (2 * Real.pi))

/-- The cone interior in coordinates `((D, ρ), θ)`, with depth weight `w`. -/
noncomputable abbrev coneMeasure (d₀ d₁ : ℝ) (w : ℝ → ℝ) : Measure ((ℝ × ℝ) × ℝ) :=
  ((depthMeasure d₀ d₁ w).prod (radialMeasure 1)).prod angleMeasure

/-- The flat comparison product: uniform height on `S`, weight `R² ρ`, uniform angle. -/
noncomputable abbrev chartMeasure (S : Set ℝ) (R : ℝ) : Measure ((ℝ × ℝ) × ℝ) :=
  ((volume.restrict S).prod (radialMeasure (R ^ 2))).prod angleMeasure

/-- A product mode `g(D) F(ρ) A(θ)` at the point `((D, ρ), θ)`. -/
def mode (g F A : ι → ℝ → ℝ) (k : ι) (x : (ℝ × ℝ) × ℝ) : ℝ :=
  g k x.1.1 * F k x.1.2 * A k x.2

theorem integral_depthMeasure {d₀ d₁ : ℝ} {w : ℝ → ℝ} (hw_meas : Measurable w)
    (hw : ∀ x ∈ Icc d₀ d₁, 0 ≤ w x) (f : ℝ → ℝ) :
    ∫ x, f x ∂depthMeasure d₀ d₁ w = ∫ x in Icc d₀ d₁, w x * f x := by
  rw [integral_withDensity_eq_integral_smul hw_meas.real_toNNReal]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hw x hx)]

theorem integral_radialMeasure {c : ℝ} (hc : 0 ≤ c) (f : ℝ → ℝ) :
    ∫ ρ, f ρ ∂radialMeasure c = c * ∫ ρ in Icc (0 : ℝ) 1, ρ * f ρ := by
  have hm : Measurable fun ρ : ℝ => (c * ρ).toNNReal :=
    (continuous_const.mul continuous_id).measurable.real_toNNReal
  rw [integral_withDensity_eq_integral_smul hm, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun ρ hρ => ?_
  simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (mul_nonneg hc hρ.1)]
  ring

/-- Scaling the radial weight by `c > 0` leaves the radial Gram matrix unchanged. -/
theorem gram_radialMeasure_scale {c : ℝ} (hc : 0 < c) (F : ι → ℝ → ℝ) (i j : ι) :
    gram (radialMeasure c) F i j = gram (radialMeasure 1) F i j := by
  simp only [gram, integral_radialMeasure hc.le, integral_radialMeasure zero_le_one, one_mul]
  have hi : 0 ≤ ∫ ρ in Icc (0 : ℝ) 1, ρ * (F i ρ * F i ρ) :=
    setIntegral_nonneg measurableSet_Icc fun ρ hρ => mul_nonneg hρ.1 (mul_self_nonneg _)
  have hj : 0 ≤ ∫ ρ in Icc (0 : ℝ) 1, ρ * (F j ρ * F j ρ) :=
    setIntegral_nonneg measurableSet_Icc fun ρ hρ => mul_nonneg hρ.1 (mul_self_nonneg _)
  rw [show c * (∫ ρ in Icc (0 : ℝ) 1, ρ * (F i ρ * F i ρ)) *
        (c * ∫ ρ in Icc (0 : ℝ) 1, ρ * (F j ρ * F j ρ))
      = c ^ 2 * ((∫ ρ in Icc (0 : ℝ) 1, ρ * (F i ρ * F i ρ)) *
        ∫ ρ in Icc (0 : ℝ) 1, ρ * (F j ρ * F j ρ)) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, mul_div_mul_left _ _ hc.ne']

/-! ## Theorem 8: the height chart absorbs the depth weight -/

/-- **One-variable change of variables.** A height chart `W` with `W' = w ≥ 0` turns the cone's
weighted depth integral into a flat one, for transplanted profiles `g̃ ∘ W = g`. -/
theorem depth_integral_chart {d₀ d₁ : ℝ} {W w : ℝ → ℝ}
    (hW : ∀ x ∈ Icc d₀ d₁, HasDerivWithinAt W (w x) (Icc d₀ d₁) x)
    (hinj : InjOn W (Icc d₀ d₁)) (hw : ∀ x ∈ Icc d₀ d₁, 0 ≤ w x)
    (g gt : ι → ℝ → ℝ) (hg : ∀ k, ∀ x ∈ Icc d₀ d₁, gt k (W x) = g k x) (i j : ι) :
    ∫ z in W '' Icc d₀ d₁, gt i z * gt j z = ∫ x in Icc d₀ d₁, w x * (g i x * g j x) := by
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hW hinj]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  simp only [smul_eq_mul, abs_of_nonneg (hw x hx), hg i x hx, hg j x hx]

/-- **Theorem 8 (generalized Theorem 6).** Modes `gᵢ(D) Fᵢ(ρ) Aᵢ(θ)` on the cone with depth weight
`w`, and their transplants `g̃ᵢ(z) Fᵢ(ρ) Aᵢ(θ)` on the flat product over the chart's height range,
have the same Gram matrix. This holds for any meridional profiles, relative-radius profiles and
angular bumps, and for every `R ≠ 0`. -/
theorem gram_cone_eq_gram_chart {d₀ d₁ R : ℝ} (hR : R ≠ 0) {W w : ℝ → ℝ}
    (hw_meas : Measurable w) (hW : ∀ x ∈ Icc d₀ d₁, HasDerivWithinAt W (w x) (Icc d₀ d₁) x)
    (hinj : InjOn W (Icc d₀ d₁)) (hw : ∀ x ∈ Icc d₀ d₁, 0 ≤ w x)
    (g gt F A : ι → ℝ → ℝ) (hg : ∀ k, ∀ x ∈ Icc d₀ d₁, gt k (W x) = g k x) (i j : ι) :
    gram (coneMeasure d₀ d₁ w) (mode g F A) i j
      = gram (chartMeasure (W '' Icc d₀ d₁) R) (mode gt F A) i j := by
  have hc : 0 < R ^ 2 := by positivity
  have hcone : gram (coneMeasure d₀ d₁ w) (mode g F A) i j
      = gram (depthMeasure d₀ d₁ w) g i j * gram (radialMeasure 1) F i j
        * gram angleMeasure A i j := by
    rw [← gram_prod (depthMeasure d₀ d₁ w) (radialMeasure 1) g F i j]
    exact gram_prod _ _ (fun k (y : ℝ × ℝ) => g k y.1 * F k y.2) A i j
  have hchart : gram (chartMeasure (W '' Icc d₀ d₁) R) (mode gt F A) i j
      = gram (volume.restrict (W '' Icc d₀ d₁)) gt i j * gram (radialMeasure (R ^ 2)) F i j
        * gram angleMeasure A i j := by
    rw [← gram_prod (volume.restrict (W '' Icc d₀ d₁)) (radialMeasure (R ^ 2)) gt F i j]
    exact gram_prod _ _ (fun k (y : ℝ × ℝ) => gt k y.1 * F k y.2) A i j
  rw [hcone, hchart, gram_radialMeasure_scale hc]
  congr 2
  simp only [gram, integral_depthMeasure hw_meas hw, depth_integral_chart hW hinj hw g gt hg]

/-- `L²` volume modes (`w = D²`): the chart is `z = D³/3`. -/
theorem gram_cone_eq_gram_chart_volume {d₀ d₁ R : ℝ} (hR : R ≠ 0)
    (g gt F A : ι → ℝ → ℝ) (hg : ∀ k, ∀ x ∈ Icc d₀ d₁, gt k (x ^ 3 / 3) = g k x) (i j : ι) :
    gram (coneMeasure d₀ d₁ fun x => x ^ 2) (mode g F A) i j
      = gram (chartMeasure ((fun x : ℝ => x ^ 3 / 3) '' Icc d₀ d₁) R) (mode gt F A) i j := by
  refine gram_cone_eq_gram_chart hR (continuous_pow 2).measurable (fun x _ => ?_) ?_
    (fun x _ => sq_nonneg x) g gt F A hg i j
  · have h := ((hasDerivAt_pow 3 x).div_const 3).hasDerivWithinAt (s := Icc d₀ d₁)
    convert h using 1
    push_cast
    ring
  · intro x _ y _ hxy
    have h3 : x ^ 3 = y ^ 3 := by linarith [hxy]
    exact (Odd.strictMono_pow (by decide : Odd 3)).injective h3

/-- Area-balanced modes (`w = D`, the units of `engine/constraint_field/cone.py`): the chart is
`z = D²/2`, Theorem 6's `u`. Depths are nonnegative here. -/
theorem gram_cone_eq_gram_chart_area {d₀ d₁ R : ℝ} (hR : R ≠ 0) (hd₀ : 0 ≤ d₀)
    (g gt F A : ι → ℝ → ℝ) (hg : ∀ k, ∀ x ∈ Icc d₀ d₁, gt k (x ^ 2 / 2) = g k x) (i j : ι) :
    gram (coneMeasure d₀ d₁ fun x => x) (mode g F A) i j
      = gram (chartMeasure ((fun x : ℝ => x ^ 2 / 2) '' Icc d₀ d₁) R) (mode gt F A) i j := by
  refine gram_cone_eq_gram_chart hR measurable_id' (fun x _ => ?_) ?_
    (fun x hx => hd₀.trans hx.1) g gt F A hg i j
  · have h := ((hasDerivAt_pow 2 x).div_const 2).hasDerivWithinAt (s := Icc d₀ d₁)
    convert h using 1
    push_cast
    ring
  · intro x hx y hy hxy
    have h2 : x ^ 2 = y ^ 2 := by linarith [hxy]
    exact (pow_left_inj₀ (hd₀.trans hx.1) (hd₀.trans hy.1) two_ne_zero).1 h2

end ObeliskV3M.GramChart
