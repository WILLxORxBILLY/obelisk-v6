import Mathlib
import ObeliskV6.Analysis.Information.OneBitRefine

/-!
# The one-bit theorem under approximate symmetry: `C > (1 + δ²)/2`

Mathlib, exact over `ℚ`. On `OneBitRefine.no_symmetry`.

A response law `w` on a finite set `A` of nonzero rationals (weights `≥ 0`, zero off `A`, total
`1`). Its distance from its own inversion is `δ = ½ Σ_{u ∈ S} |w(u) − w(u⁻¹)|`, summed over
`S = A ∪ A⁻¹` (the total-variation distance between the law and its image under `u ↦ u⁻¹`).

Proved:
* `collision_sub_return`: `C − R ≤ δ²`, with `R = Σ w(u) w(u⁻¹)`. (Over `S`, `C − R` is
  `½ Σ (w(u) − w(u⁻¹))²`; each difference is matched by its negative at `u⁻¹ ≠ u`, so it is at most
  `δ` in size, and the sum of squares is at most `δ · 2δ`.)
* `one_bit_approx`: **if `C > (1 + δ²)/2` (collision entropy below `1 − log₂(1 + δ²)` bits) and
  `w(1) ≤ ½`, then harmonic conjugation is the majority, `w(−1) > ½`.** At `δ = 0` this is the
  one-bit theorem.
* `approx_sharp`: the pair `(1 + δ)/2` at `2` and `(1 − δ)/2` at `½` is at distance `δ` from its
  inversion, has `C = (1 + δ²)/2` exactly and no weight at `±1`.
-/

namespace ObeliskV6.Analysis.Information.OneBitApprox

open Finset

variable {A : Finset ℚ} {w : ℚ → ℚ}

/-- The set closed under inversion. -/
def S (A : Finset ℚ) : Finset ℚ := A ∪ A.image (·⁻¹)

theorem inv_mem_S {u : ℚ} (h : u ∈ S A) : u⁻¹ ∈ S A := by
  simp only [S, Finset.mem_union, Finset.mem_image] at h ⊢
  rcases h with h | ⟨a, ha, rfl⟩
  · exact Or.inr ⟨u, h, rfl⟩
  · left; rwa [inv_inv]

theorem sum_inv (f : ℚ → ℚ) : ∑ u ∈ S A, f u⁻¹ = ∑ u ∈ S A, f u :=
  Finset.sum_nbij' (·⁻¹) (·⁻¹) (fun u hu => inv_mem_S hu) (fun u hu => inv_mem_S hu)
    (fun u _ => inv_inv u) (fun u _ => inv_inv u) (fun u _ => rfl)

theorem sum_S_eq (hsupp : ∀ u, u ∉ A → w u = 0) (f : ℚ → ℚ) (hf : ∀ u, w u = 0 → f u = 0) :
    ∑ u ∈ S A, f u = ∑ u ∈ A, f u := by
  symm
  apply Finset.sum_subset Finset.subset_union_left
  intro u _ hu; exact hf u (hsupp u hu)

/-- **`C − R ≤ δ²`.** -/
theorem collision_sub_return (hsupp : ∀ u, u ∉ A → w u = 0) (hA0 : (0 : ℚ) ∉ A) :
    ∑ u ∈ A, w u ^ 2 - ∑ u ∈ A, w u * w u⁻¹ ≤
      ((∑ u ∈ S A, |w u - w u⁻¹|) / 2) ^ 2 := by
  set d : ℚ → ℚ := fun u => w u - w u⁻¹
  set D := ∑ u ∈ S A, |d u|
  have hC : ∑ u ∈ A, w u ^ 2 = ∑ u ∈ S A, w u ^ 2 :=
    (sum_S_eq hsupp _ (fun u h => by simp [h])).symm
  have hR : ∑ u ∈ A, w u * w u⁻¹ = ∑ u ∈ S A, w u * w u⁻¹ :=
    (sum_S_eq hsupp _ (fun u h => by simp [h])).symm
  -- `C − R = ½ Σ d²` over `S`
  have hsq : ∑ u ∈ S A, w u ^ 2 - ∑ u ∈ S A, w u * w u⁻¹ = (∑ u ∈ S A, d u ^ 2) / 2 := by
    have h1 : ∑ u ∈ S A, w u⁻¹ ^ 2 = ∑ u ∈ S A, w u ^ 2 := sum_inv (fun u => w u ^ 2)
    have h2 : ∑ u ∈ S A, d u ^ 2 =
        ∑ u ∈ S A, w u ^ 2 + ∑ u ∈ S A, w u⁻¹ ^ 2 - 2 * ∑ u ∈ S A, w u * w u⁻¹ := by
      simp only [d, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      ring_nf
    rw [h2, h1]; ring
  -- each `|d u| ≤ D/2`
  have hd : ∀ u ∈ S A, |d u| ≤ D / 2 := by
    intro u hu
    by_cases hinv : u = u⁻¹
    · have : d u = 0 := by simp only [d]; rw [← hinv]; ring
      rw [this, abs_zero]; exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
    · have hpair : |d u| + |d u⁻¹| ≤ D := by
        have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun v => |d v|)
          (show ({u, u⁻¹} : Finset ℚ) ⊆ S A by
            intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact hu
            · exact inv_mem_S hu) (fun v _ _ => abs_nonneg _)
        rwa [Finset.sum_pair hinv] at this
      have hneg : d u⁻¹ = -d u := by simp only [d, inv_inv]; ring
      rw [hneg, abs_neg] at hpair; linarith
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hbound : ∑ u ∈ S A, d u ^ 2 ≤ D / 2 * D := by
    calc ∑ u ∈ S A, d u ^ 2 = ∑ u ∈ S A, |d u| * |d u| :=
          Finset.sum_congr rfl fun u _ => by rw [← sq_abs, sq]
      _ ≤ ∑ u ∈ S A, D / 2 * |d u| :=
          Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_right (hd u hu) (abs_nonneg _)
      _ = D / 2 * D := by rw [← Finset.mul_sum]
  rw [hC, hR, hsq]
  nlinarith

/-- **The one-bit theorem under approximate symmetry.** -/
theorem one_bit_approx (hnn : ∀ u, 0 ≤ w u) (hsupp : ∀ u, u ∉ A → w u = 0) (h0 : (0 : ℚ) ∉ A)
    (htot : ∑ u ∈ A, w u = 1) (δ : ℚ) (hδ : (∑ u ∈ S A, |w u - w u⁻¹|) / 2 ≤ δ)
    (hC : (1 + δ ^ 2) / 2 < ∑ u ∈ A, w u ^ 2) (hid : w 1 ≤ 1 / 2) : 1 / 2 < w (-1) := by
  have h := collision_sub_return hsupp h0
  have hD0 : 0 ≤ (∑ u ∈ S A, |w u - w u⁻¹|) / 2 :=
    div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  have hsq : ((∑ u ∈ S A, |w u - w u⁻¹|) / 2) ^ 2 ≤ δ ^ 2 := by
    exact pow_le_pow_left₀ hD0 hδ 2
  exact OneBitRefine.no_symmetry hnn hsupp h0 htot (by linarith) hid

/-- The pair `(1 ± δ)/2` at `2` and `½`: collision exactly `(1 + δ²)/2`. -/
theorem approx_sharp (δ : ℚ) :
    ((1 + δ) / 2) ^ 2 + ((1 - δ) / 2) ^ 2 = (1 + δ ^ 2) / 2 ∧
      (|(1 + δ) / 2 - (1 - δ) / 2| + |(1 - δ) / 2 - (1 + δ) / 2|) / 2 = |δ| := by
  constructor
  · ring
  · rw [show (1 + δ) / 2 - (1 - δ) / 2 = δ by ring, show (1 - δ) / 2 - (1 + δ) / 2 = -δ by ring,
      abs_neg]; ring

end ObeliskV6.Analysis.Information.OneBitApprox
