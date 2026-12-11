import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Basic.Real.Basic

/-!
# Reciprocal response data descend to a unique bilinear pairing

Declared structure: a real vector space spanned by normalized preparation representatives,
and a linear extension of each assigned affine effect. Reciprocity is imposed only on the
preparation generators. It forces the effects to respect every linear dependence, and hence
to define a unique symmetric bilinear form on the original space. No nondegeneracy,
tomographic separation, positive definiteness, center, or inner product is assumed.

This is the linear descent step in the operational reconstruction. The quotient used by
`LinearMap.liftOfSurjective` identifies presentations of the same vector; it does not identify
distinct operational states.
-/

namespace Obelisk.Substrate.Operational

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {ι : Type*} (p : ι → E) (effect : ι → E →ₗ[ℝ] ℝ)

/-- Evaluating a linear combination of reciprocal effects on a generator reverses the
evaluation: the generator's own effect evaluates the corresponding preparation mixture. -/
theorem reciprocal_linearCombination_eval
    (hrec : ∀ i j, effect i (p j) = effect j (p i))
    (a : ι →₀ ℝ) (j : ι) :
    Finsupp.linearCombination ℝ effect a (p j) =
      effect j (Finsupp.linearCombination ℝ p a) := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum,
    LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hrec i j]

/-- Every linear relation among preparations is the same linear relation among their
assigned effects. This is the well-definedness obligation before constructing a pairing. -/
theorem reciprocal_ker_le
    (hspan : Submodule.span ℝ (Set.range p) = ⊤)
    (hrec : ∀ i j, effect i (p j) = effect j (p i)) :
    LinearMap.ker (Finsupp.linearCombination ℝ p) ≤
      LinearMap.ker (Finsupp.linearCombination ℝ effect) := by
  intro a ha
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext_on_range hspan
  intro j
  rw [reciprocal_linearCombination_eval p effect hrec a j,
    LinearMap.mem_ker.mp ha, map_zero, LinearMap.zero_apply]

/-- The reciprocal response pairing on the actual preparation space. -/
def responsePairing
    (hspan : Submodule.span ℝ (Set.range p) = ⊤)
    (hrec : ∀ i j, effect i (p j) = effect j (p i)) :
    LinearMap.BilinForm ℝ E :=
  (Finsupp.linearCombination ℝ p).liftOfSurjective
    (by rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, hspan])
    ⟨Finsupp.linearCombination ℝ effect, reciprocal_ker_le p effect hspan hrec⟩

theorem responsePairing_linearCombination
    (hspan : Submodule.span ℝ (Set.range p) = ⊤)
    (hrec : ∀ i j, effect i (p j) = effect j (p i))
    (a : ι →₀ ℝ) :
    responsePairing p effect hspan hrec (Finsupp.linearCombination ℝ p a) =
      Finsupp.linearCombination ℝ effect a := by
  exact LinearMap.equivOfSurjective_apply _ _

/-- The descended pairing recovers each entire assigned effect, not just a table of
transition values on the generators. -/
@[simp] theorem responsePairing_generator
    (hspan : Submodule.span ℝ (Set.range p) = ⊤)
    (hrec : ∀ i j, effect i (p j) = effect j (p i))
    (i : ι) : responsePairing p effect hspan hrec (p i) = effect i := by
  simpa using responsePairing_linearCombination p effect hspan hrec
    (Finsupp.single i (1 : ℝ))

theorem responsePairing_symmetric
    (hspan : Submodule.span ℝ (Set.range p) = ⊤)
    (hrec : ∀ i j, effect i (p j) = effect j (p i))
    (x y : E) :
    responsePairing p effect hspan hrec x y =
      responsePairing p effect hspan hrec y x := by
  let B := responsePairing p effect hspan hrec
  have hflip : B = B.flip := by
    apply LinearMap.ext_on_range hspan
    intro i
    apply LinearMap.ext_on_range hspan
    intro j
    change responsePairing p effect hspan hrec (p i) (p j) =
      responsePairing p effect hspan hrec (p j) (p i)
    simp only [responsePairing_generator]
    exact hrec i j
  exact congrArg (fun C : LinearMap.BilinForm ℝ E => C x y) hflip

/-- Any bilinear form agreeing with the assigned effects is the reconstructed one.
Symmetry does not have to be assumed again for this uniqueness statement. -/
theorem responsePairing_unique
    (hspan : Submodule.span ℝ (Set.range p) = ⊤)
    (hrec : ∀ i j, effect i (p j) = effect j (p i))
    (B : LinearMap.BilinForm ℝ E) (hB : ∀ i, B (p i) = effect i) :
    B = responsePairing p effect hspan hrec := by
  apply LinearMap.ext_on_range hspan
  intro i
  rw [hB i, responsePairing_generator]

/-- Reciprocity on a spanning family is equivalent to existence of a symmetric bilinear
extension of the assigned effects. The extension is unique by `responsePairing_unique`. -/
theorem reciprocal_iff_symmetric_extension
    (hspan : Submodule.span ℝ (Set.range p) = ⊤) :
    (∀ i j, effect i (p j) = effect j (p i)) ↔
      ∃ B : LinearMap.BilinForm ℝ E,
        (∀ i, B (p i) = effect i) ∧ (∀ x y, B x y = B y x) := by
  constructor
  · intro hrec
    exact ⟨responsePairing p effect hspan hrec,
      responsePairing_generator p effect hspan hrec,
      responsePairing_symmetric p effect hspan hrec⟩
  · rintro ⟨B, hB, hs⟩ i j
    rw [← hB i, ← hB j]
    exact hs (p i) (p j)

end

end Obelisk.Substrate.Operational
