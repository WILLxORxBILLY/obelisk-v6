import Mathlib

/-!
# The stabiliser reduction: the reduced state of a joint fixed direction is a normalised projector

Mathlib. A finite abelian group `G` acting by matrices, `ρ : G →* Matrix ι ι K` (`K` a field of
characteristic zero) — for the area law, `G` is a Lagrangian subgroup of the words with a consistent
choice of signs, acting on `n` cells. Its **group projector** is `P_G = |G|⁻¹ Σ_g ρ(g)`.

Proved:
* `proj_idem`: `P_G² = P_G` (summing `ρ(g)ρ(h) = ρ(gh)` over the group).
* `trace_proj`: if every `ρ(g)` with `g ≠ 1` is traceless (true for the nontrivial words), then
  `tr P_G = dim / |G|`; so `P_G` is the projector onto the joint fixed space, of rank `dim/|G|`
  (for `G = L` of size `2ⁿ` on `2ⁿ` dimensions: rank one, the joint fixed direction).
* `reduce_proj`: **the reduction.** Let `τ` be a linear map (the partial trace over `B`) with
  `τ(ρ(g)) = c · σ(g)` for `g` in a subgroup `H` (the words supported on `A`, acting by
  `σ : H →* Matrix κ κ K` on `A`) and `τ(ρ(g)) = 0` otherwise (a nontrivial word on `B` has trace
  zero). Then `τ(P_G) = (c |H| / |G|) · P_H`: **the reduced state is a multiple of the group
  projector of `L_A`**, so it is flat on its support, of rank `dim_A / |L_A| = 2^{|A| − dim L_A}`
  (`trace_proj` for `H`). With `AreaLawN.area_law_half` this is the area law end to end:
  the entropy of the cut is `|A| − dim L_A = (dim L − dim L_A − dim L_B)/2` bits.

The two facts about words used as hypotheses (nontrivial words are traceless; the partial trace of
a word is `2^{|B|}` times its restriction if it is supported on `A`, else `0`) are checked exactly
at two cells (`Bridges.Information.AreaLaw`, `Bridges.ManyCells`) and three
(`engine/information/check.py`).
-/

namespace ObeliskV6.Analysis.Information.StabiliserReduction

open Matrix

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {G : Type*} [CommGroup G] [Fintype G]

/-- The group projector `|G|⁻¹ Σ_g ρ(g)`. -/
noncomputable def proj (ρ : G →* Matrix ι ι K) : Matrix ι ι K :=
  ((Fintype.card G : K)⁻¹) • ∑ g, ρ g

theorem sum_mul_sum (ρ : G →* Matrix ι ι K) :
    (∑ g, ρ g) * (∑ h, ρ h) = (Fintype.card G : K) • ∑ k, ρ k := by
  rw [Finset.sum_mul]
  have : ∀ g, ρ g * ∑ h, ρ h = ∑ k, ρ k := by
    intro g
    rw [Finset.mul_sum]
    simp_rw [← map_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun h => rfl)
  rw [Finset.sum_congr rfl (fun g _ => this g), Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul K]

/-- **The group projector is idempotent.** -/
theorem proj_idem (ρ : G →* Matrix ι ι K) : proj ρ * proj ρ = proj ρ := by
  unfold proj
  rw [smul_mul_smul_comm, sum_mul_sum, smul_smul]
  have hG : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  congr 1
  field_simp

/-- **Its trace is `dim / |G|`** when the nontrivial elements are traceless. -/
theorem trace_proj (ρ : G →* Matrix ι ι K) (htr : ∀ g, g ≠ 1 → (ρ g).trace = 0) :
    (proj ρ).trace = (Fintype.card ι : K) / Fintype.card G := by
  unfold proj
  rw [trace_smul, trace_sum, Finset.sum_eq_single (1 : G) (fun g _ hg => htr g hg) (by simp),
    map_one, trace_one, smul_eq_mul]
  ring

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The reduction:** a partial trace that keeps exactly the subgroup `H` sends `P_G` to
`(c |H| / |G|) P_H`. -/
theorem reduce_proj (ρ : G →* Matrix ι ι K) (H : Subgroup G) [Fintype H]
    (σ : H →* Matrix κ κ K) (τ : Matrix ι ι K →ₗ[K] Matrix κ κ K) (c : K)
    (hin : ∀ h : H, τ (ρ h) = c • σ h) (hout : ∀ g, g ∉ H → τ (ρ g) = 0) :
    τ (proj ρ) = (c * Fintype.card H / Fintype.card G) • proj σ := by
  classical
  unfold proj
  rw [map_smul, map_sum]
  have hsplit : ∑ g, τ (ρ g) = ∑ h : H, τ (ρ h) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∈ H)))
      (fun g _ hg => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
                        exact hout g hg)]
    rw [Finset.sum_subtype (Finset.univ.filter (· ∈ H)) (p := (· ∈ H)) (fun g => by simp)]
  rw [hsplit, Finset.sum_congr rfl (fun h _ => hin h), ← Finset.smul_sum, smul_smul, smul_smul]
  have hH : (Fintype.card H : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  congr 1
  field_simp

end ObeliskV6.Analysis.Information.StabiliserReduction
