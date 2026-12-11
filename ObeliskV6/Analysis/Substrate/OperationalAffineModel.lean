import ObeliskV6.Analysis.Substrate.OperationalAffine
import ObeliskV6.Analysis.Substrate.OperationalModel

/-!
# The complete affine operational input produces a quadratic substrate

This is the raw affine endpoint. The inputs are a nonempty convex state body whose
affine hull is the declared carrier, affine [0,1]-valued tests calibrated at each
extreme preparation, reciprocal transitions, and binary spectral decompositions
along assigned zero-transition pairs. No center, metric, bilinear form, product,
tomographic separation or independent pure-spanning premise is supplied.

Normalization (1,x) and the unique linear extensions of the tests construct the
homogeneous model. Extreme points and mixtures are preserved, pure spanning follows
from spectral preparation, and the existing operational construction yields v6's
`QuadraticLaw`. The final theorem returns its unit in original preparation coordinates.
Classification: JOIN of the explicit affine, convex, pairing and quadratic adapters.
-/

namespace Obelisk.Substrate.Operational

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Membership in the normalized image specifies exactly mass one and the original state. -/
theorem mem_prepare_image {S : Set V} (z : ℝ × V) :
    z ∈ prepare '' S ↔ z.1 = 1 ∧ z.2 ∈ S := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨rfl, hx⟩
  · rintro ⟨hfirst, hsecond⟩
    refine ⟨z.2, hsecond, ?_⟩
    ext <;> simp [prepare_apply, hfirst]

/-- The normalized embedding preserves and reflects actual extreme points. The proof
projects open-segment witnesses, so it does not assume only midpoint extremality. -/
theorem prepare_mem_extremePoints_iff {S : Set V} (p : V) :
    prepare p ∈ (prepare '' S).extremePoints ℝ ↔ p ∈ S.extremePoints ℝ := by
  constructor
  · intro hp
    refine ⟨((mem_prepare_image (prepare p)).mp hp.1).2, ?_⟩
    intro x hx y hy hsegment
    obtain ⟨a, b, ha, hb, hab, heq⟩ := hsegment
    have hsegment' : prepare p ∈ openSegment ℝ (prepare x) (prepare y) := by
      refine ⟨a, b, ha, hb, hab, ?_⟩
      rw [← prepare_combo x y a b hab, heq]
    exact prepare_injective (hp.2 ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hsegment')
  · intro hp
    refine ⟨⟨p, hp.1, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hsegment
    obtain ⟨a, b, ha, hb, hab, heq⟩ := hsegment
    have hsegment' : p ∈ openSegment ℝ x y := by
      refine ⟨a, b, ha, hb, hab, ?_⟩
      simpa only [Prod.snd_add, Prod.smul_snd, prepare_apply] using congrArg Prod.snd heq
    exact congrArg prepare (hp.2 hx hy hsegment')

/-- The pure set of the normalized model is exactly the image of the original pure set. -/
theorem prepare_extremePoints_image (S : Set V) :
    prepare '' S.extremePoints ℝ = (prepare '' S).extremePoints ℝ := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (prepare_mem_extremePoints_iff p).mpr hp
  · intro hz
    obtain ⟨p, hp, rfl⟩ := hz.1
    exact ⟨p, (prepare_mem_extremePoints_iff p).mp hz, rfl⟩

variable (V)

/-- An operational model stated entirely with affine preparation and response data.
The only ambient restriction is full affine span of the state body. -/
structure AffineReciprocalModel where
  state : Set V
  nonempty : state.Nonempty
  convex : Convex ℝ state
  spans : affineSpan ℝ state = ⊤
  effect : state.extremePoints ℝ → V →ᵃ[ℝ] ℝ
  calibrated : ∀ p : state.extremePoints ℝ, effect p p = 1
  effect_range : ∀ p : state.extremePoints ℝ, ∀ x ∈ state,
    0 ≤ effect p x ∧ effect p x ≤ 1
  reciprocal : ∀ p q : state.extremePoints ℝ, effect p q = effect q p
  spectral : ∀ x ∈ state, ∃ p q : state.extremePoints ℝ, ∃ a : ℝ,
    0 ≤ a ∧ a ≤ 1 ∧ effect p q = 0 ∧ x = a • (p : V) + (1 - a) • (q : V)

namespace AffineReciprocalModel

variable {V} (D : AffineReciprocalModel V)

/-- The original pure state corresponding to a normalized pure preparation. -/
def originalPure (p : prepare '' D.state.extremePoints ℝ) : D.state.extremePoints ℝ :=
  ⟨p.val.2, ((mem_prepare_image p.val).mp p.property).2⟩

/-- A pure state regarded as a normalized homogeneous preparation. -/
def preparedPure (p : D.state.extremePoints ℝ) : prepare '' D.state.extremePoints ℝ :=
  ⟨prepare p.val, ⟨p.val, p.property, rfl⟩⟩

@[simp] theorem original_prepared (p : D.state.extremePoints ℝ) :
    D.originalPure (D.preparedPure p) = p := by
  apply Subtype.ext
  rfl

theorem prepare_original (p : prepare '' D.state.extremePoints ℝ) :
    prepare (D.originalPure p : V) = (p : ℝ × V) := by
  have hp := ((mem_prepare_image p.val).mp p.property).1
  ext <;> simp [prepare_apply, originalPure, hp]

theorem pure_nonempty : (D.state.extremePoints ℝ).Nonempty := by
  obtain ⟨x, hx⟩ := D.nonempty
  obtain ⟨p, q, a, ha, ha1, hpq, heq⟩ := D.spectral x hx
  exact ⟨p, p.property⟩

theorem pure_spans : affineSpan ℝ (D.state.extremePoints ℝ) = ⊤ := by
  apply affineSpan_pure_eq_top_of_spectral D.spans
  intro x hx
  obtain ⟨p, q, a, ha, ha1, hpq, heq⟩ := D.spectral x hx
  exact ⟨p, p.property, q, q.property, a, heq⟩

/-- All homogeneous operational premises are derived from the affine data. -/
def homogeneous : ReciprocalModel (ℝ × V) where
  state := prepare '' D.state
  pure := prepare '' D.state.extremePoints ℝ
  mass := LinearMap.fst ℝ ℝ V
  nonempty := D.nonempty.image prepare
  normalized := by
    intro x hx
    exact ((mem_prepare_image x).mp hx).1
  convex := prepare_convex D.convex
  pure_extreme := by
    rw [prepare_extremePoints_image]
  spans := (affineSpan_eq_top_iff_homogeneous_span D.pure_nonempty).mp D.pure_spans
  effect p := homogenizeEffect (D.effect (D.originalPure p))
  calibrated p := by
    rw [← D.prepare_original p, homogenizeEffect_prepare]
    exact D.calibrated (D.originalPure p)
  effect_range p x hx := by
    obtain ⟨y, hy, rfl⟩ := hx
    rw [homogenizeEffect_prepare]
    exact D.effect_range (D.originalPure p) y hy
  reciprocal p q := by
    rw [← D.prepare_original q, homogenizeEffect_prepare,
      ← D.prepare_original p, homogenizeEffect_prepare]
    exact D.reciprocal (D.originalPure p) (D.originalPure q)
  spectral x hx := by
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨p, q, a, ha, ha1, hpq, heq⟩ := D.spectral y hy
    refine ⟨D.preparedPure p, D.preparedPure q, a, ha, ha1, ?_, ?_⟩
    · change homogenizeEffect (D.effect (D.originalPure (D.preparedPure p)))
        (prepare (q : V)) = 0
      simpa only [D.original_prepared, homogenizeEffect_prepare] using hpq
    · change prepare y = a • prepare (p : V) + (1 - a) • prepare (q : V)
      rw [heq, prepare_combo _ _ a (1 - a) (by ring)]

/-- Unnormalized preparations are nonnegative multiples of normalized affine states. -/
def preparationCone : Set (ℝ × V) :=
  {z | ∃ a : ℝ, 0 ≤ a ∧ ∃ x ∈ D.state, z = a • prepare x}

theorem preparationCone_eq_homogeneous :
    D.preparationCone = D.homogeneous.preparationCone := by
  ext z
  constructor
  · rintro ⟨a, ha, x, hx, heq⟩
    exact ⟨a, ha, prepare x, ⟨x, hx, rfl⟩, heq⟩
  · rintro ⟨a, ha, _, ⟨x, hx, rfl⟩, heq⟩
    exact ⟨a, ha, x, hx, heq⟩

variable [FiniteDimensional ℝ V]

/-- Tomographic separation of affine preparations is a consequence of the operational
postulates, rather than an assumption on the assigned effect family. -/
theorem effects_separate {x y : V}
    (h : ∀ p : D.state.extremePoints ℝ, D.effect p x = D.effect p y) : x = y := by
  apply prepare_injective
  apply D.homogeneous.effects_separate
  intro p
  change homogenizeEffect (D.effect (D.originalPure p)) (prepare x) =
    homogenizeEffect (D.effect (D.originalPure p)) (prepare y)
  simpa only [homogenizeEffect_prepare] using h (D.originalPure p)

/-- The raw affine theorem: calibrated reciprocal binary preparations produce v6's
formally real quadratic law, with the neutral state and response map recovered. -/
theorem exists_quadraticLaw :
    ∃ c : V, ∃ J : QuadraticLaw (ℝ × V),
      c ∈ D.state ∧ J.e = prepare c ∧ J.trace = LinearMap.fst ℝ ℝ V ∧ FormallyReal J ∧
      (∀ p : D.state.extremePoints ℝ, ∀ x : V,
        (J.mul (prepare (p : V)) (prepare x)).1 = 2 * D.effect p x) ∧
      (∀ p q : D.state.extremePoints ℝ, D.effect p q = 0 →
        (1 / 2 : ℝ) • (p : V) + (1 / 2 : ℝ) • (q : V) = c) := by
  obtain ⟨J, he, htrace, hfr, hresponse, hframes, hform⟩ := D.homogeneous.exists_quadraticLaw
  obtain ⟨c, hc, hec⟩ := he
  refine ⟨c, J, hc, hec.symm, htrace, hfr, ?_, ?_⟩
  · intro p x
    have h := hresponse (D.preparedPure p) (prepare x)
    change (J.mul (prepare (p : V)) (prepare x)).1 =
      2 * homogenizeEffect (D.effect (D.originalPure (D.preparedPure p))) (prepare x) at h
    simpa only [D.original_prepared, homogenizeEffect_prepare] using h
  · intro p q hpq
    have hpq' : D.homogeneous.effect (D.preparedPure p) (D.preparedPure q) = 0 := by
      change homogenizeEffect (D.effect (D.originalPure (D.preparedPure p)))
        (prepare (q : V)) = 0
      simpa only [D.original_prepared, homogenizeEffect_prepare] using hpq
    have h := hframes (D.preparedPure p) (D.preparedPure q) hpq'
    rw [← hec] at h
    simpa only [preparedPure, prepare_apply, Prod.snd_add, Prod.smul_snd] using
      congrArg Prod.snd h

/-- The same raw probability data recover the complete state body, pure boundary and
positive preparation cone. The quadratic residual and the common fair neutral state
are conclusions, with every characterization in the original affine coordinates. -/
theorem exists_quadraticLaw_geometry :
    ∃ c : V, ∃ J : QuadraticLaw (ℝ × V),
      c ∈ D.state ∧ J.e = prepare c ∧ J.trace = LinearMap.fst ℝ ℝ V ∧ FormallyReal J ∧
      (∀ p : D.state.extremePoints ℝ, ∀ x : V,
        (J.mul (prepare (p : V)) (prepare x)).1 = 2 * D.effect p x) ∧
      (∀ p : D.state.extremePoints ℝ, D.effect p c = 1 / 2) ∧
      (∀ x : V, x ∈ D.state ↔ 0 ≤ J.norm (prepare x)) ∧
      (∀ x : V, x ∈ D.state.extremePoints ℝ ↔ J.norm (prepare x) = 0) ∧
      (∀ z : ℝ × V, z ∈ D.preparationCone ↔ 0 ≤ z.1 ∧ 0 ≤ J.norm z) ∧
      (∀ p q : D.state.extremePoints ℝ, D.effect p q = 0 →
        (1 / 2 : ℝ) • (p : V) + (1 / 2 : ℝ) • (q : V) = c) := by
  obtain ⟨J, he, htrace, hfr, hresponse, hneutral, hstate, hpure, hcone, hframes⟩ :=
    D.homogeneous.exists_quadraticLaw_geometry
  obtain ⟨c, hc, hec⟩ := he
  refine ⟨c, J, hc, hec.symm, htrace, hfr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p x
    have h := hresponse (D.preparedPure p) (prepare x)
    change (J.mul (prepare (p : V)) (prepare x)).1 =
      2 * homogenizeEffect (D.effect (D.originalPure (D.preparedPure p))) (prepare x) at h
    simpa only [D.original_prepared, homogenizeEffect_prepare] using h
  · intro p
    have h := hneutral (D.preparedPure p)
    rw [← hec] at h
    change homogenizeEffect (D.effect (D.originalPure (D.preparedPure p)))
      (prepare c) = 1 / 2 at h
    simpa only [D.original_prepared, homogenizeEffect_prepare] using h
  · intro x
    simpa [homogeneous, mem_prepare_image, htrace] using hstate (prepare x)
  · intro x
    simpa [homogeneous, mem_prepare_image, htrace] using hpure (prepare x)
  · intro z
    rw [D.preparationCone_eq_homogeneous]
    simpa only [htrace, homogeneous, LinearMap.fst_apply] using hcone z
  · intro p q hpq
    have hpq' : D.homogeneous.effect (D.preparedPure p) (D.preparedPure q) = 0 := by
      change homogenizeEffect (D.effect (D.originalPure (D.preparedPure p)))
        (prepare (q : V)) = 0
      simpa only [D.original_prepared, homogenizeEffect_prepare] using hpq
    have h := hframes (D.preparedPure p) (D.preparedPure q) hpq'
    rw [← hec] at h
    simpa only [preparedPure, prepare_apply, Prod.snd_add, Prod.smul_snd] using
      congrArg Prod.snd h

end AffineReciprocalModel

end
end Obelisk.Substrate.Operational
