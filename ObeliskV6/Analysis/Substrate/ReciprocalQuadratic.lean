import ObeliskV6.Analysis.Substrate.BoundarySymmetryAverage
import ObeliskV6.Analysis.Substrate.FormalReality
import ObeliskV6.Analysis.Substrate.OperationalReconstruction

/-!
# The quadratic law reconstructed from a response pairing

Declared structure: a real module `V`, a symmetric real bilinear form `B`, and, for formal
reality, positive definiteness of that form. No norm, inner-product instance, finite dimension,
coordinate basis, or multiplication on `V` is assumed.

The intended input is the pairing reconstructed from reciprocal affine response probabilities.
That reconstruction is a separate theorem; this file does not assume its conclusion under the
name of an operational axiom. The existing `formLaw` constructor in `BoundarySymmetryAverage`
supplies the quadratic law. This file proves that its induced horizontal coefficient form is
exactly the supplied pairing, and that formal reality is equivalent to positive definiteness.

This is the classical spin-factor construction, used here as a JOIN to System Q. The additional
special-automorphism hypothesis used for dimension selection is not supplied by this file.
-/

namespace Obelisk.Substrate

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

variable (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ u v, B u v = B v u)

@[simp] theorem formLaw_mul (x y : ℝ × V) :
    (formLaw B hB).mul x y =
      (x.1 * y.1 + B x.2 y.2, x.1 • y.2 + y.1 • x.2) := rfl

@[simp] theorem formLaw_unit : (formLaw B hB).e = (1, 0) := rfl

@[simp] theorem formLaw_trace (x : ℝ × V) : (formLaw B hB).trace x = x.1 := rfl

@[simp] theorem formLaw_norm (x : ℝ × V) :
    (formLaw B hB).norm x = x.1 ^ 2 - B x.2 x.2 := rfl

/-- The existing polarization construction recovers the response pairing on contrasts, and
the negative scalar product on the unit direction. -/
theorem formLaw_form (x y : ℝ × V) :
    form (formLaw B hB) x y = B x.2 y.2 - x.1 * y.1 := by
  rw [form_eq_beta]
  simp only [beta, formLaw_norm, Prod.fst_add, Prod.snd_add, map_add,
    LinearMap.add_apply]
  rw [hB y.2 x.2]
  ring

/-- On the trace kernel, there is no new metric: the recovered form is the input pairing. -/
theorem formLaw_form_horizontal (u v : V) :
    form (formLaw B hB) (0, u) (0, v) = B u v := by
  simp [formLaw_form]

/-- A positive definite response pairing supplies System Q's formal-reality assumption. -/
theorem formLaw_formallyReal
    (hpos : ∀ v : V, v ≠ 0 → 0 < B v v) : FormallyReal (formLaw B hB) := by
  have hnonneg (v : V) : 0 ≤ B v v := by
    by_cases hv : v = 0
    · subst v
      simp
    · exact (hpos v hv).le
  intro ι s a hs i hi
  have hsum : ∑ j ∈ s, ((a j).1 ^ 2 + B (a j).2 (a j).2) = 0 := by
    have h := congrArg Prod.fst hs
    simpa [formLaw, Prod.fst_sum, pow_two] using h
  have hsum_nonneg : ∀ j ∈ s, 0 ≤ (a j).1 ^ 2 + B (a j).2 (a j).2 := by
    intro j hj
    exact add_nonneg (sq_nonneg _) (hnonneg _)
  have hzero : (a i).1 ^ 2 + B (a i).2 (a i).2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hsum_nonneg).mp hsum i hi
  have hscalar : (a i).1 = 0 := by
    nlinarith [hnonneg (a i).2, sq_nonneg (a i).1]
  have hvector : (a i).2 = 0 := by
    by_contra hv
    have hpositive := hpos (a i).2 hv
    nlinarith [sq_nonneg (a i).1]
  exact Prod.ext hscalar hvector

/-- Conversely, formal reality of this law excludes every null or negative contrast. -/
theorem formLaw_pos_of_formallyReal
    (hfr : FormallyReal (formLaw B hB)) (v : V) (hv : v ≠ 0) : 0 < B v v := by
  have htrace : (formLaw B hB).trace (0, v) = 0 := rfl
  have hne : (0, v) ≠ (0 : ℝ × V) := by
    intro h
    apply hv
    exact congrArg Prod.snd h
  have h := form_pos_of_trace_zero (formLaw B hB) hfr htrace hne
  simpa [formLaw_form_horizontal] using h

/-- Exact interface equivalence: formal reality is neither stronger nor weaker than
positive definiteness of the reconstructed response pairing. -/
theorem formLaw_formallyReal_iff :
    FormallyReal (formLaw B hB) ↔ ∀ v : V, v ≠ 0 → 0 < B v v := by
  constructor
  · exact formLaw_pos_of_formallyReal B hB
  · exact formLaw_formallyReal B hB

/-- The horizontal scalar-square identity matches the existing quadratic-law convention. -/
theorem formLaw_horizontal_square (v : V) :
    (formLaw B hB).mul (0, v) (0, v) = B v v • (formLaw B hB).e := by
  apply Prod.ext <;> simp

/-- The scalar residual is determined, rather than independently imposed. -/
theorem formLaw_residual (t : ℝ) (v : V) :
    (formLaw B hB).norm (t, v) = t ^ 2 - B v v := rfl

end

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hC : ∀ x y, C x y = C y x)
variable (τ : E →ₗ[ℝ] ℝ) (c : E) (hc : τ c = 1)
variable (hcenter : ∀ x, C c x = τ x / 2)

/-- The law directly on the homogeneous operational carrier. The neutral preparation is
the algebraic unit. Only the derived response pairing, total mass, and center occur in the
formula; there is no choice of basis or identification with a product space. -/
def responseLaw : QuadraticLaw E where
  mul x y := τ x • y + τ y • x + (2 * (C x y - τ x * τ y)) • c
  e := c
  mul_e x := by
    rw [hc, hcenter x]
    module
  mul_comm x y := by
    rw [hC x y]
    module
  mul_add x y z := by
    simp only [map_add, LinearMap.add_apply]
    module
  mul_smul a x y := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    module
  trace := τ
  trace_e := hc
  norm x := 2 * (τ x) ^ 2 - 2 * C x x
  square x := by module

@[simp] theorem responseLaw_unit : (responseLaw C hC τ c hc hcenter).e = c := rfl

@[simp] theorem responseLaw_trace (x : E) :
    (responseLaw C hC τ c hc hcenter).trace x = τ x := rfl

@[simp] theorem responseLaw_mul (x y : E) :
    (responseLaw C hC τ c hc hcenter).mul x y =
      τ x • y + τ y • x + (2 * (C x y - τ x * τ y)) • c := rfl

@[simp] theorem responseLaw_norm (x : E) :
    (responseLaw C hC τ c hc hcenter).norm x = 2 * (τ x) ^ 2 - 2 * C x x := rfl

/-- Taking total mass of the product recovers twice the homogeneous response pairing. -/
theorem responseLaw_mass_mul (x y : E) :
    τ ((responseLaw C hC τ c hc hcenter).mul x y) = 2 * C x y := by
  simp only [responseLaw_mul, map_add, map_smul, smul_eq_mul, hc]
  ring

/-- Positivity needed for formal reality is the positivity derived from the responses. -/
theorem responseLaw_formallyReal (hpos : ∀ x : E, x ≠ 0 → 0 < C x x) :
    FormallyReal (responseLaw C hC τ c hc hcenter) := by
  have hnonneg (x : E) : 0 ≤ C x x := by
    by_cases hx : x = 0
    · subst x
      simp
    · exact (hpos x hx).le
  intro ι s a hs i hi
  have hsum : ∑ j ∈ s, 2 * C (a j) (a j) = 0 := by
    have h := congrArg τ hs
    simpa only [map_sum, map_zero, responseLaw_mass_mul] using h
  have hsum_nonneg : ∀ j ∈ s, 0 ≤ 2 * C (a j) (a j) := by
    intro j hj
    exact mul_nonneg (by norm_num) (hnonneg _)
  have hzero : 2 * C (a i) (a i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hsum_nonneg).mp hsum i hi
  by_contra hai
  have hpositive := hpos (a i) hai
  linarith

include hC hc hcenter in
/-- Exact orthogonal splitting of the homogeneous response pairing around the neutral
preparation. This identity is derived, not an extra orthogonality assumption. -/
theorem response_pairing_decompose (x : E) :
    C x x = (τ x) ^ 2 / 2 + C (x - τ x • c) (x - τ x • c) := by
  have hcc : C c c = 1 / 2 := by rw [hcenter c, hc]
  have hcx : C c x = τ x / 2 := hcenter x
  have hxc : C x c = τ x / 2 := by rw [hC x c, hcx]
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, hcc, hcx, hxc]
  ring

include c hC hc hcenter in
/-- Positive definiteness on mass-zero directions already forces it on the full homogeneous
carrier: the missing direction contributes the positive square of total mass. -/
theorem response_pairing_pos_of_tangent
    (hpos : ∀ v : E, τ v = 0 → v ≠ 0 → 0 < C v v) :
    ∀ x : E, x ≠ 0 → 0 < C x x := by
  intro x hx
  have hdec := response_pairing_decompose C hC τ c hc hcenter x
  have hmass : τ (x - τ x • c) = 0 := by
    simp [hc]
  by_cases hv : x - τ x • c = 0
  · have ht : τ x ≠ 0 := by
      intro ht
      apply hx
      simpa [ht] using hv
    have hz : C (x - τ x • c) (x - τ x • c) = 0 := by rw [hv]; simp
    have htpos : 0 < (τ x) ^ 2 := sq_pos_of_ne_zero ht
    linarith
  · have hpositive := hpos _ hmass hv
    nlinarith [sq_nonneg (τ x)]

/-- The operational reconstruction only has to return positivity on its contrast space. -/
theorem responseLaw_formallyReal_of_tangent
    (hpos : ∀ v : E, τ v = 0 → v ≠ 0 → 0 < C v v) :
    FormallyReal (responseLaw C hC τ c hc hcenter) :=
  responseLaw_formallyReal C hC τ c hc hcenter
    (response_pairing_pos_of_tangent C hC τ c hc hcenter hpos)

/-- The canonical coefficient form of the homogeneous law is recovered exactly. -/
theorem responseLaw_form (x y : E) :
    form (responseLaw C hC τ c hc hcenter) x y = 2 * (C x y - τ x * τ y) := by
  rw [form_eq_beta]
  simp only [beta, responseLaw_norm, map_add, LinearMap.add_apply]
  rw [hC y x]
  ring

/-- On mass-zero contrasts this is the factor `2` in the operational reconstruction. -/
theorem responseLaw_form_tangent (x y : E) (hx : τ x = 0) (hy : τ y = 0) :
    form (responseLaw C hC τ c hc hcenter) x y = 2 * C x y := by
  rw [responseLaw_form, hx, hy]
  ring

/-- The exact equivalence also holds without passing to scalar-plus-contrast coordinates. -/
theorem responseLaw_formallyReal_iff :
    FormallyReal (responseLaw C hC τ c hc hcenter) ↔
      ∀ x : E, x ≠ 0 → 0 < C x x := by
  constructor
  · intro hfr
    apply response_pairing_pos_of_tangent C hC τ c hc hcenter
    intro v hv hv0
    have htrace : (responseLaw C hC τ c hc hcenter).trace v = 0 := hv
    have h := form_pos_of_trace_zero (responseLaw C hC τ c hc hcenter) hfr htrace hv0
    rw [responseLaw_form_tangent C hC τ c hc hcenter v v hv hv] at h
    linarith
  · exact responseLaw_formallyReal C hC τ c hc hcenter

/-- Among quadratic laws with the reconstructed unit and mass that reproduce the quadratic
response moments, the scalar residual is forced. -/
theorem responseLaw_norm_unique (J : QuadraticLaw E) (he : J.e = c)
    (htrace : ∀ x, J.trace x = τ x)
    (hmoment : ∀ x, τ (J.mul x x) = 2 * C x x) (x : E) :
    J.norm x = (responseLaw C hC τ c hc hcenter).norm x := by
  have hs := congrArg τ (J.square x)
  rw [hmoment x] at hs
  simp only [map_sub, map_add, map_smul, htrace x, he, hc, smul_eq_mul, two_nsmul] at hs
  rw [responseLaw_norm]
  nlinarith

/-- The product is canonical in the same class: equal diagonal responses determine all
products by polarization. This uniqueness claim does not assume associativity. -/
theorem responseLaw_mul_unique (J : QuadraticLaw E) (he : J.e = c)
    (htrace : ∀ x, J.trace x = τ x)
    (hmoment : ∀ x, τ (J.mul x x) = 2 * C x x) (x y : E) :
    J.mul x y = (responseLaw C hC τ c hc hcenter).mul x y := by
  let K := responseLaw C hC τ c hc hcenter
  have hdiag (z : E) : J.mul z z = K.mul z z := by
    rw [J.square, K.square, htrace z, he]
    rw [responseLaw_norm_unique C hC τ c hc hcenter J he htrace hmoment z]
    rfl
  have hs := hdiag (x + y)
  rw [J.mul_add, mul_add_right J, mul_add_right J,
    K.mul_add, mul_add_right K, mul_add_right K,
    J.mul_comm y x, K.mul_comm y x, hdiag x, hdiag y] at hs
  apply smul_right_injective E (show (2 : ℝ) ≠ 0 by norm_num)
  change (2 : ℝ) • J.mul x y = (2 : ℝ) • K.mul x y
  linear_combination (norm := module) hs

include hcenter in
/-- Full response compatibility also forces the unit: the candidate's unit pairs with every
preparation exactly as the derived center does, and positive definiteness separates them. -/
theorem responseLaw_unit_unique (hpos : ∀ x : E, x ≠ 0 → 0 < C x x)
    (J : QuadraticLaw E) (hpair : ∀ x y, τ (J.mul x y) = 2 * C x y) : J.e = c := by
  have hepair (x : E) : C J.e x = C c x := by
    have h := hpair J.e x
    rw [J.mul_e] at h
    rw [hcenter x]
    linarith
  have hz : C (J.e - c) (J.e - c) = 0 := by
    simp only [map_sub, LinearMap.sub_apply, hepair]
    ring
  apply sub_eq_zero.mp
  by_contra hne
  have h := hpos (J.e - c) hne
  linarith

/-- Hence the unit, multiplication, and scalar residual are all forced by the operational
pairing and total mass, within the quadratic-law interface. No choice of center remains. -/
theorem responseLaw_unique (hpos : ∀ x : E, x ≠ 0 → 0 < C x x)
    (J : QuadraticLaw E) (htrace : ∀ x, J.trace x = τ x)
    (hpair : ∀ x y, τ (J.mul x y) = 2 * C x y) :
    J.e = c ∧
      (∀ x y, J.mul x y = (responseLaw C hC τ c hc hcenter).mul x y) ∧
      (∀ x, J.norm x = (responseLaw C hC τ c hc hcenter).norm x) := by
  have he := responseLaw_unit_unique C τ c hcenter hpos J hpair
  exact ⟨he,
    responseLaw_mul_unique C hC τ c hc hcenter J he htrace (fun x => hpair x x),
    responseLaw_norm_unique C hC τ c hc hcenter J he htrace (fun x => hpair x x)⟩

end

namespace Operational.SpectralBody

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {B : LinearMap.BilinForm ℝ E}

/-- Binary spectral preparations and reciprocal responses construct a formally real
quadratic law on the actual preparation carrier. Its unit is the derived common midpoint,
its trace is total mass, and its product reproduces the response pairing exactly. -/
theorem exists_response_law (D : SpectralBody B) :
    ∃ J : QuadraticLaw E,
      J.e ∈ D.state ∧ J.trace = D.mass ∧ FormallyReal J ∧
      (∀ x y, D.mass (J.mul x y) = 2 * B x y) ∧
      (∀ p ∈ D.pure, ∀ q ∈ D.pure, B p q = 0 →
        (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q = J.e) ∧
      (∀ x y, form J x y = 2 * (B x y - D.mass x * D.mass y)) := by
  obtain ⟨c, hc, hmass, hcenter, hframes, hpos⟩ := D.exists_center_positive
  let J := responseLaw B D.symmetric D.mass c hmass hcenter
  refine ⟨J, hc, rfl, responseLaw_formallyReal B D.symmetric D.mass c hmass hcenter hpos,
    ?_, hframes, ?_⟩
  · exact responseLaw_mass_mul B D.symmetric D.mass c hmass hcenter
  · exact responseLaw_form B D.symmetric D.mass c hmass hcenter

end Operational.SpectralBody

end Obelisk.Substrate
