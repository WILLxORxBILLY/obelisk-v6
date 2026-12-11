import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic

/-!
# Homogeneous coordinates for affine preparation and response

The preparation x is represented by (1,x), and an affine response f has the unique
linear extension f̂(t,v)=t f(0)+f.linear(v). This preserves every response probability
on normalized preparations. Affine spanning is equivalent to homogeneous linear
spanning, and convex mixtures are preserved exactly. No metric, center or tomography
is used. This is the explicit affine adapter for the operational reconstruction.

Classification: CLASSICAL homogenization, used as the operational JOIN in REP-002.
-/

namespace Obelisk.Substrate.Operational

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Normalized homogeneous preparation. Its affine offset is only the mass coordinate. -/
def prepare : V →ᵃ[ℝ] (ℝ × V) :=
  (AffineMap.const ℝ V (1 : ℝ)).prod (AffineMap.id ℝ V)

@[simp] theorem prepare_apply (x : V) : prepare x = ((1 : ℝ), x) := rfl

theorem prepare_injective : Function.Injective (prepare (V := V)) := by
  intro x y h
  exact congrArg Prod.snd h

/-- The linear extension of an affine effect to unnormalized homogeneous coordinates. -/
def homogenizeEffect (f : V →ᵃ[ℝ] ℝ) : (ℝ × V) →ₗ[ℝ] ℝ where
  toFun z := z.1 * f 0 + f.linear z.2
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
  map_smul' a x := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply]
    ring

@[simp] theorem homogenizeEffect_apply (f : V →ᵃ[ℝ] ℝ) (t : ℝ) (v : V) :
    homogenizeEffect f (t, v) = t * f 0 + f.linear v := rfl

/-- Homogenization leaves every normalized response unchanged. -/
@[simp] theorem homogenizeEffect_prepare (f : V →ᵃ[ℝ] ℝ) (x : V) :
    homogenizeEffect f (prepare x) = f x := by
  have h := f.map_vadd (0 : V) x
  simpa only [prepare_apply, homogenizeEffect_apply, one_mul, vadd_eq_add, add_zero,
    add_comm] using h.symm

/-- Affine mixtures and their coefficients are preserved, including endpoints. -/
theorem prepare_combo (x y : V) (a b : ℝ) (hab : a + b = 1) :
    prepare (a • x + b • y) = a • prepare x + b • prepare y := by
  ext <;> simp [prepare_apply, hab]

/-- Convexity of the preparation body passes to normalized homogeneous coordinates. -/
theorem prepare_convex {S : Set V} (hS : Convex ℝ S) :
    Convex ℝ (prepare '' S) := hS.affine_image prepare

/-- Binary preparations already put the whole state body in the affine span of the pure
preparations. The coefficients need only sum to one for this spanning statement. -/
theorem affineSpan_le_of_binary_preparations {K P : Set V}
    (spectral : ∀ x ∈ K, ∃ p ∈ P, ∃ q ∈ P, ∃ a : ℝ,
      x = a • p + (1 - a) • q) :
    affineSpan ℝ K ≤ affineSpan ℝ P := by
  apply affineSpan_le.mpr
  intro x hx
  obtain ⟨p, hp, q, hq, a, rfl⟩ := spectral x hx
  have h := (affineSpan ℝ P).smul_vsub_vadd_mem a
    (mem_affineSpan ℝ hp) (mem_affineSpan ℝ hq) (mem_affineSpan ℝ hq)
  have heq : a • p + (1 - a) • q = a • (p -ᵥ q) +ᵥ q := by
    simp only [vsub_eq_sub, vadd_eq_add]
    module
  rw [heq]
  exact h

/-- Full affine dimension of the state body and binary spectral preparation force full
affine spanning by the pure preparations; pure spanning is not an extra premise. -/
theorem affineSpan_pure_eq_top_of_spectral {K P : Set V}
    (spans : affineSpan ℝ K = ⊤)
    (spectral : ∀ x ∈ K, ∃ p ∈ P, ∃ q ∈ P, ∃ a : ℝ,
      x = a • p + (1 - a) • q) :
    affineSpan ℝ P = ⊤ := by
  apply top_unique
  rw [← spans]
  exact affineSpan_le_of_binary_preparations spectral

/-- Affine spanning of preparations is precisely linear spanning after adjoining mass. -/
theorem affineSpan_eq_top_iff_homogeneous_span {S : Set V} (hne : S.Nonempty) :
    affineSpan ℝ S = ⊤ ↔ Submodule.span ℝ (prepare '' S) = ⊤ := by
  constructor
  · intro hS
    let M := Submodule.span ℝ (prepare '' S)
    have hle : affineSpan ℝ S ≤ M.toAffineSubspace.comap prepare := by
      apply affineSpan_le.mpr
      intro x hx
      exact Submodule.subset_span ⟨x, hx, rfl⟩
    rw [hS] at hle
    have hall (x : V) : prepare x ∈ M := hle (by trivial)
    have hzero (v : V) : ((0 : ℝ), v) ∈ M := by
      have h := M.sub_mem (hall v) (hall 0)
      simpa only [prepare_apply, Prod.mk_sub_mk, sub_self, sub_zero] using h
    apply top_unique
    intro z _
    have h := M.add_mem (M.smul_mem z.1 (hall 0)) (hzero z.2)
    simpa only [prepare_apply, Prod.smul_mk, smul_eq_mul, mul_one, smul_zero,
      Prod.mk_add_mk, add_zero, zero_add] using h
  · intro hS
    obtain ⟨p, hp⟩ := hne
    let N := affineSpan ℝ S
    have hpN : p ∈ N := mem_affineSpan ℝ hp
    let shift : (ℝ × V) →ₗ[ℝ] V :=
      (LinearMap.snd ℝ ℝ V) - (LinearMap.fst ℝ ℝ V).smulRight p
    let M := N.direction.comap shift
    have hle : Submodule.span ℝ (prepare '' S) ≤ M := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x, hx, rfl⟩
      have h := AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hx) hpN
      change x - (1 : ℝ) • p ∈ N.direction
      simpa only [one_smul, vsub_eq_sub] using h
    rw [hS] at hle
    apply top_unique
    intro x _
    have hx : prepare x ∈ M := hle (by trivial)
    have hx' : x -ᵥ p ∈ N.direction := by
      change x - (1 : ℝ) • p ∈ N.direction at hx
      simpa only [one_smul, vsub_eq_sub] using hx
    exact (AffineSubspace.vsub_right_mem_direction_iff_mem hpN x).mp hx'

/-- There is only one linear extension with the prescribed affine normalized responses. -/
theorem homogenizeEffect_unique (f : V →ᵃ[ℝ] ℝ) (L : (ℝ × V) →ₗ[ℝ] ℝ)
    (h : ∀ x, L (prepare x) = f x) : L = homogenizeEffect f := by
  apply LinearMap.ext_on
    ((affineSpan_eq_top_iff_homogeneous_span (Set.univ_nonempty : (Set.univ : Set V).Nonempty)).mp
      (by simp))
  rintro _ ⟨x, _, rfl⟩
  rw [h, homogenizeEffect_prepare]

/-- The midpoint-extremality condition used in the reconstruction is preserved by the
normalized preparation embedding. No extreme-point theorem is assumed here. -/
theorem prepare_midpoint_extreme {P : Set V}
    (extreme : ∀ p ∈ P, ∀ q ∈ P,
      (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q ∈ P → p = q) :
    ∀ p ∈ prepare '' P, ∀ q ∈ prepare '' P,
      (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q ∈ prepare '' P → p = q := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hmid
  rw [← prepare_combo p q (1 / 2) (1 / 2) (by norm_num)] at hmid
  obtain ⟨z, hz, heq⟩ := hmid
  have hz' := prepare_injective heq
  subst z
  exact congrArg prepare (extreme p hp q hq hz)

end
end Obelisk.Substrate.Operational
