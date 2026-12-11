import ObeliskV6.Analysis.Substrate.OperationalPairing
import ObeliskV6.Analysis.Substrate.OperationalInterior
import ObeliskV6.Analysis.Substrate.ReciprocalQuadratic
import Mathlib.Analysis.Convex.Extreme

/-!
# Reciprocal operational preparations construct the existing quadratic substrate

The input is probability data on a convex set of normalized preparations. Pure preparations
are extreme, span the homogeneous carrier, carry calibrated reciprocal affine tests (written
as their linear homogeneous extensions), and spectrally prepare every state using a pair
whose assigned transition is zero. No pairing, center, positive form, product, metric,
tomographic separation, or symmetry group is supplied.

Finite-dimensional convex linear algebra supplies the algebraic interior witness; reciprocity
supplies the pairing; binary spectrality supplies its center and strict positivity. The final
theorem constructs v6's `QuadraticLaw` on this same carrier, with exactly the supplied mass
and the derived neutral state as unit. The product reproduces the assigned response values.
Classification: JOIN; the ingredient convex/spin-factor structure is classical.
-/

namespace Obelisk.Substrate.Operational

noncomputable section

variable (E : Type*) [AddCommGroup E] [Module ℝ E]

/-- Finite-dimensionality is imposed only by the reconstruction theorems below. The spanning
condition says the homogeneous carrier contains precisely the preparation span; it does
not require that the assigned tests already separate its vectors. -/
structure ReciprocalModel where
  state : Set E
  pure : Set E
  mass : E →ₗ[ℝ] ℝ
  nonempty : state.Nonempty
  normalized : ∀ x ∈ state, mass x = 1
  convex : Convex ℝ state
  pure_extreme : pure ⊆ state.extremePoints ℝ
  spans : Submodule.span ℝ pure = ⊤
  effect : pure → E →ₗ[ℝ] ℝ
  calibrated : ∀ p : pure, effect p p = 1
  effect_range : ∀ p : pure, ∀ x ∈ state, 0 ≤ effect p x ∧ effect p x ≤ 1
  reciprocal : ∀ p q : pure, effect p q = effect q p
  spectral : ∀ x ∈ state, ∃ p q : pure, ∃ a : ℝ,
    0 ≤ a ∧ a ≤ 1 ∧ effect p q = 0 ∧ x = a • (p : E) + (1 - a) • (q : E)

namespace ReciprocalModel

variable {E} (D : ReciprocalModel E)

theorem pure_state : D.pure ⊆ D.state := fun _p hp => (D.pure_extreme hp).1

theorem pure_nonempty : D.pure.Nonempty := by
  obtain ⟨x, hx⟩ := D.nonempty
  obtain ⟨p, q, a, ha, ha1, hpq, heq⟩ := D.spectral x hx
  exact ⟨p, p.property⟩

theorem generators_span :
    Submodule.span ℝ (Set.range ((↑) : D.pure → E)) = ⊤ := by
  simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using D.spans

/-- The homogeneous response form is constructed from the effects. -/
def pairing : LinearMap.BilinForm ℝ E :=
  responsePairing ((↑) : D.pure → E) D.effect D.generators_span D.reciprocal

@[simp] theorem pairing_generator (p : D.pure) (x : E) :
    D.pairing p x = D.effect p x := by
  exact congrArg (fun f : E →ₗ[ℝ] ℝ => f x)
    (responsePairing_generator ((↑) : D.pure → E) D.effect
      D.generators_span D.reciprocal p)

theorem pairing_symmetric (x y : E) : D.pairing x y = D.pairing y x :=
  responsePairing_symmetric ((↑) : D.pure → E) D.effect
    D.generators_span D.reciprocal x y

theorem pairing_pure_diag (p : E) (hp : p ∈ D.pure) : D.pairing p p = 1 := by
  change D.pairing (⟨p, hp⟩ : D.pure) p = 1
  rw [D.pairing_generator]
  exact D.calibrated ⟨p, hp⟩

theorem pairing_nonneg (x : E) (hx : x ∈ D.state)
    (y : E) (hy : y ∈ D.state) : 0 ≤ D.pairing x y := by
  obtain ⟨p, q, a, ha, ha1, hpq, heq⟩ := D.spectral x hx
  rw [heq, map_add, LinearMap.add_apply, map_smul, map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  rw [D.pairing_generator, D.pairing_generator]
  exact add_nonneg (mul_nonneg ha (D.effect_range p y hy).1)
    (mul_nonneg (sub_nonneg.mpr ha1) (D.effect_range q y hy).1)

theorem pure_midpoint_extreme (p : E) (hp : p ∈ D.pure)
    (q : E) (hq : q ∈ D.pure)
    (hm : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q ∈ D.pure) : p = q := by
  have hsegment : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q ∈ openSegment ℝ p q :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hh := (mem_extremePoints.mp (D.pure_extreme hm)).2
    p (D.pure_state hp) q (D.pure_state hq) hsegment
  exact hh.1.trans hh.2.symm

variable [FiniteDimensional ℝ E]

/-- Every premise of the algebraic reconstruction follows from the operational data.
In particular, algebraic interior and the bilinear pairing are conclusions of adapters. -/
def spectralBody : SpectralBody D.pairing where
  state := D.state
  pure := D.pure
  mass := D.mass
  pure_state := D.pure_state
  normalized := D.normalized
  convex := D.convex
  symmetric := D.pairing_symmetric
  pure_diag := D.pairing_pure_diag
  pair_nonneg := D.pairing_nonneg
  midpoint_extreme := D.pure_midpoint_extreme
  spectral x hx := by
    obtain ⟨p, q, a, ha, ha1, hpq, heq⟩ := D.spectral x hx
    refine ⟨p, p.property, q, q.property, a, ha, ha1, ?_, heq⟩
    simpa only [D.pairing_generator] using hpq
  interior := exists_thickAt_of_span D.mass D.convex D.pure_nonempty D.pure_state
    (fun p hp => D.normalized p (D.pure_state hp)) D.spans

/-- The derived homogeneous response pairing is strictly positive on every nonzero vector.
The operational input only asserted positivity of actual response probabilities. -/
theorem pairing_pos (x : E) (hx : x ≠ 0) : 0 < D.pairing x x := by
  obtain ⟨c, hc, hmass, hcenter, hframes, hpos⟩ := D.spectralBody.exists_center_positive
  exact hpos x hx

/-- All normalized states, including the converse inclusion, are determined by responses. -/
theorem state_iff (x : E) :
    x ∈ D.state ↔ D.mass x = 1 ∧ D.pairing x x ≤ 1 := D.spectralBody.state_iff x

/-- Pure states are exactly the boundary of the reconstructed normalized body. -/
theorem pure_iff (x : E) :
    x ∈ D.pure ↔ D.mass x = 1 ∧ D.pairing x x = 1 := D.spectralBody.pure_iff x

/-- The positive preparation cone consists of nonnegative multiples of normalized states. -/
def preparationCone : Set E := {z | ∃ a : ℝ, 0 ≤ a ∧ ∃ x ∈ D.state, z = a • x}

/-- The entire positive cone is forced by the reciprocal pairing and normalization.
The mass-zero case is the single apex; strict positivity rules out a hidden null edge. -/
theorem preparationCone_iff (z : E) :
    z ∈ D.preparationCone ↔ 0 ≤ D.mass z ∧ D.pairing z z ≤ (D.mass z) ^ 2 := by
  constructor
  · rintro ⟨a, ha, x, hx, rfl⟩
    have hm := D.normalized x hx
    have hb := (D.state_iff x).mp hx
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hm, mul_one]
    refine ⟨ha, ?_⟩
    have hh := mul_le_mul_of_nonneg_left hb.2 (sq_nonneg a)
    nlinarith
  · rintro ⟨hm, hb⟩
    by_cases hz : D.mass z = 0
    · have hzero : z = 0 := by
        by_contra hne
        have hp := D.pairing_pos z hne
        rw [hz] at hb
        norm_num at hb
        linarith
      obtain ⟨x, hx⟩ := D.nonempty
      exact ⟨0, le_rfl, x, hx, by simp [hzero]⟩
    · have hpos : 0 < D.mass z := lt_of_le_of_ne hm (Ne.symm hz)
      let x : E := (D.mass z)⁻¹ • z
      have hxmass : D.mass x = 1 := by
        dsimp [x]
        simp only [map_smul, smul_eq_mul]
        exact inv_mul_cancel₀ hz
      have hid : ((D.mass z)⁻¹) ^ 2 * (D.mass z) ^ 2 = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hz]
        norm_num
      have hxpair : D.pairing x x ≤ 1 := by
        have hh := mul_le_mul_of_nonneg_left hb (sq_nonneg ((D.mass z)⁻¹))
        rw [hid] at hh
        dsimp [x]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        nlinarith
      refine ⟨D.mass z, hm, x, (D.state_iff x).mpr ⟨hxmass, hxpair⟩, ?_⟩
      simp [x, smul_smul, mul_inv_cancel₀ hz]

/-- Assigned effects are tomographically separating as a consequence, even on the full
homogeneous carrier. No such separation was assumed in `ReciprocalModel`. -/
theorem effects_separate {x y : E} (h : ∀ p : D.pure, D.effect p x = D.effect p y) :
    x = y := by
  have hz : D.pairing (x - y) = 0 := by
    apply LinearMap.ext_on_range D.generators_span
    intro p
    change D.pairing (x - y) (p : E) = 0
    rw [D.pairing_symmetric, D.pairing_generator, map_sub, h p, sub_self]
  by_contra hxy
  have hp := D.pairing_pos (x - y) (sub_ne_zero.mpr hxy)
  rw [hz, LinearMap.zero_apply] at hp
  exact (lt_irrefl (0 : ℝ)) hp

/-- Main operational bridge into v6's quadratic substrate. The derived unit is the common
midpoint of every assigned zero-transition pair, and the product returns precisely twice
the original transition pairing under the normalization functional. -/
theorem exists_quadraticLaw :
    ∃ J : QuadraticLaw E,
      J.e ∈ D.state ∧ J.trace = D.mass ∧ FormallyReal J ∧
      (∀ p : D.pure, ∀ x, D.mass (J.mul p x) = 2 * D.effect p x) ∧
      (∀ p q : D.pure, D.effect p q = 0 →
        (1 / 2 : ℝ) • (p : E) + (1 / 2 : ℝ) • (q : E) = J.e) ∧
      (∀ x y, form J x y = 2 * (D.pairing x y - D.mass x * D.mass y)) := by
  obtain ⟨J, he, htrace, hfr, hresponse, hframes, hform⟩ := D.spectralBody.exists_response_law
  refine ⟨J, he, htrace, hfr, ?_, ?_, hform⟩
  · intro p x
    have hh := hresponse (p : E) x
    change D.mass (J.mul (p : E) x) = 2 * D.pairing (p : E) x at hh
    simpa only [D.pairing_generator] using hh
  · intro p q hpq
    apply hframes (p : E) p.property (q : E) q.property
    simpa only [D.pairing_generator] using hpq

/-- The reconstructed law has exactly the operational state body and positive cone.
The scalar residual is nonnegative on states, zero on pure states, and its positive-mass
sheet is precisely the preparation cone. No conical shape is an input. -/
theorem exists_quadraticLaw_geometry :
    ∃ J : QuadraticLaw E,
      J.e ∈ D.state ∧ J.trace = D.mass ∧ FormallyReal J ∧
      (∀ p : D.pure, ∀ x, D.mass (J.mul p x) = 2 * D.effect p x) ∧
      (∀ p : D.pure, D.effect p J.e = 1 / 2) ∧
      (∀ x, x ∈ D.state ↔ J.trace x = 1 ∧ 0 ≤ J.norm x) ∧
      (∀ x, x ∈ D.pure ↔ J.trace x = 1 ∧ J.norm x = 0) ∧
      (∀ x, x ∈ D.preparationCone ↔ 0 ≤ J.trace x ∧ 0 ≤ J.norm x) ∧
      (∀ p q : D.pure, D.effect p q = 0 →
        (1 / 2 : ℝ) • (p : E) + (1 / 2 : ℝ) • (q : E) = J.e) := by
  obtain ⟨J, he, htrace, hfr, hresponse, hframes, hform⟩ := D.exists_quadraticLaw
  have hnorm (x : E) : J.norm x = 2 * ((D.mass x) ^ 2 - D.pairing x x) := by
    have hh := hform x x
    rw [form_self] at hh
    nlinarith
  refine ⟨J, he, htrace, hfr, hresponse, ?_, ?_, ?_, ?_, hframes⟩
  · intro p
    have hh := hresponse p J.e
    rw [J.mul_comm, J.mul_e, D.normalized p (D.pure_state p.property)] at hh
    linarith
  · intro x
    rw [D.state_iff, htrace, hnorm]
    constructor
    · rintro ⟨hm, hb⟩
      refine ⟨hm, ?_⟩
      rw [hm]
      linarith
    · rintro ⟨hm, hb⟩
      refine ⟨hm, ?_⟩
      rw [hm] at hb
      linarith
  · intro x
    rw [D.pure_iff, htrace, hnorm]
    constructor
    · rintro ⟨hm, hb⟩
      exact ⟨hm, by rw [hm, hb]; norm_num⟩
    · rintro ⟨hm, hb⟩
      refine ⟨hm, ?_⟩
      rw [hm] at hb
      linarith
  · intro x
    rw [D.preparationCone_iff, htrace, hnorm]
    constructor <;> rintro ⟨hm, hb⟩ <;> exact ⟨hm, by linarith⟩

end ReciprocalModel

end
end Obelisk.Substrate.Operational
