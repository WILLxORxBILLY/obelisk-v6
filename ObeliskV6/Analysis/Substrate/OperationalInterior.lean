import ObeliskV6.Analysis.Substrate.OperationalReconstruction
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Algebraic interior from finitely many normalized preparations

No norm or topology is used. A finite basis of normalized preparations has a centroid
that admits a sufficiently small displacement in either sign of every mass-zero
direction. The coefficients are explicit: if the centroid coefficient is μ and v has
basis coordinates aᵢ, use t = μ / (1 + ∑ᵢ |aᵢ|). Both coefficient lists μ ± t aᵢ
are nonnegative and sum to one. Convexity puts both displaced states in the body.

The final theorem chooses the basis from any nonempty spanning set of normalized
preparations in a finite-dimensional real vector space. Thus the algebraic interior
premise of `SpectralBody` follows from finite-dimensional operational preparation data.
Classification: CLASSICAL convex linear algebra, used as the operational JOIN in REP-002.
-/

namespace Obelisk.Substrate.Operational

noncomputable section

open scoped BigOperators

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The mass of a vector is the sum of its coordinates in a normalized finite basis. -/
theorem mass_eq_sum_repr {ι : Type*} [Fintype ι] (basis : Module.Basis ι ℝ E)
    (mass : E →ₗ[ℝ] ℝ) (normalized : ∀ i, mass (basis i) = 1) (v : E) :
    mass v = ∑ i, basis.repr v i := by
  calc
    mass v = mass (∑ i, basis.repr v i • basis i) :=
      congrArg mass (basis.sum_repr v).symm
    _ = ∑ i, basis.repr v i := by
      simp only [map_sum, map_smul, smul_eq_mul, normalized, mul_one]

/-- A centroid of a finite nonempty normalized basis lies in the convex body and is thick
in every tangent direction. This is purely algebraic relative interior. -/
theorem basis_centroid_thick {ι : Type*} [Fintype ι] [Nonempty ι]
    (basis : Module.Basis ι ℝ E) (mass : E →ₗ[ℝ] ℝ) {K : Set E}
    (convex : Convex ℝ K) (inBody : ∀ i, basis i ∈ K)
    (normalized : ∀ i, mass (basis i) = 1) :
    ∃ x ∈ K, ThickAt K mass x := by
  classical
  let μ : ℝ := (Fintype.card ι : ℝ)⁻¹
  have hcard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hμ : 0 < μ := inv_pos.mpr hcard
  have hsumμ : ∑ _ : ι, μ = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, μ]
    exact mul_inv_cancel₀ (ne_of_gt hcard)
  let x : E := ∑ i, μ • basis i
  have hx : x ∈ K := by
    exact convex.sum_mem (fun _ _ => hμ.le) hsumμ (fun i _ => inBody i)
  refine ⟨x, hx, ?_⟩
  intro v hv
  have hsumv : ∑ i, basis.repr v i = 0 := by
    rw [← mass_eq_sum_repr basis mass normalized v, hv]
  let M : ℝ := 1 + ∑ i, |basis.repr v i|
  have hsum_nonneg : 0 ≤ ∑ i, |basis.repr v i| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hM : 0 < M := by dsimp [M]; linarith
  let t : ℝ := μ / M
  have ht : 0 < t := div_pos hμ hM
  have htM : t * M = μ := div_mul_cancel₀ μ (ne_of_gt hM)
  have hbound (i : ι) : |basis.repr v i| ≤ M := by
    have hi : |basis.repr v i| ≤ ∑ j, |basis.repr v j| :=
      Finset.single_le_sum (f := fun j : ι => |basis.repr v j|)
        (fun j _ => abs_nonneg (basis.repr v j)) (Finset.mem_univ i)
    dsimp [M]
    linarith
  have hplus (i : ι) : 0 ≤ μ + t * basis.repr v i := by
    have hi := (abs_le.mp (hbound i)).1
    have hm := mul_le_mul_of_nonneg_left hi ht.le
    rw [mul_neg, htM] at hm
    linarith
  have hminus (i : ι) : 0 ≤ μ - t * basis.repr v i := by
    have hi := (abs_le.mp (hbound i)).2
    have hm := mul_le_mul_of_nonneg_left hi ht.le
    rw [htM] at hm
    linarith
  have hsumplus : ∑ i, (μ + t * basis.repr v i) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsumμ, hsumv]
    ring
  have hsumminus : ∑ i, (μ - t * basis.repr v i) = 1 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsumμ, hsumv]
    ring
  have hplus_eq : (∑ i, (μ + t * basis.repr v i) • basis i) = x + t • v := by
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
      basis.sum_repr, x]
  have hminus_eq : (∑ i, (μ - t * basis.repr v i) • basis i) = x - t • v := by
    simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
      basis.sum_repr, x]
  refine ⟨t, ht, ?_, ?_⟩
  · rw [← hplus_eq]
    exact convex.sum_mem (fun i _ => hplus i) hsumplus (fun i _ => inBody i)
  · rw [← hminus_eq]
    exact convex.sum_mem (fun i _ => hminus i) hsumminus (fun i _ => inBody i)

/-- A finite-dimensional convex body spanned by nonempty normalized preparations has an
algebraic interior state. Neither a metric nor an already chosen center is supplied. -/
theorem exists_thickAt_of_span [FiniteDimensional ℝ E]
    {K P : Set E} (mass : E →ₗ[ℝ] ℝ) (convex : Convex ℝ K)
    (nonempty : P.Nonempty) (inBody : P ⊆ K)
    (normalized : ∀ p ∈ P, mass p = 1) (spans : Submodule.span ℝ P = ⊤) :
    ∃ x ∈ K, ThickAt K mass x := by
  classical
  obtain ⟨p, hp⟩ := nonempty
  have hp0 : p ≠ 0 := by
    intro h
    have hm := normalized p hp
    rw [h, map_zero] at hm
    norm_num at hm
  let : Nontrivial E := ⟨⟨p, 0, hp0⟩⟩
  let basis := Module.Basis.ofSpan (le_of_eq spans.symm)
  let := FiniteDimensional.fintypeBasisIndex basis
  let := basis.index_nonempty
  have hb (i) : basis i ∈ P := Module.Basis.ofSpan_subset (le_of_eq spans.symm) ⟨i, rfl⟩
  exact basis_centroid_thick basis mass convex
    (fun i => inBody (hb i)) (fun i => normalized (basis i) (hb i))

end
end Obelisk.Substrate.Operational
