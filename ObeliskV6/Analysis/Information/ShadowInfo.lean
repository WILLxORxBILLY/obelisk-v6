import Mathlib
import ObeliskV6.Bridges.ReadingShadow
import ObeliskV6.Analysis.Information.Shannon

/-!
# The reading's permanent in information terms: the collapse is where the reading carries nothing

Mathlib. Joins the Dynamics lane's `Bridges.ReadingShadow` (the shadow of a flow point `M` in a
reading: entries squared, columns normalised; it collapses exactly when `perm M = 0`, with
`perm M = 1 − 2q² F(e₀) F(e₁)` on the flow) to `Shannon`.

The shadow `T` is a channel from the reading's input direction `j` to its output `i`
(`T i j`, each column a law). For an input law `π`, the joint law is `π j · T i j`.

Proved:
* `sharedInfo_of_product`: a joint law that is a product has zero shared information.
* `collapse_zero_info`: when `perm M = 0` (and `det M ≠ 0`), for **every** input law `π` of
  total one, the joint law of input and output through the shadow has shared information `0`: at the
  collapse the reading carries no information about which direction went in. This is the minimum
  of the reading's mutual information (it is `≥ 0` always, `Shannon.sharedInfo_nonneg`); the
  collapse time is where the channel's capacity reaches zero.
* `rotation_collision`, `rotation_perm`: on a rotation `[[c, −s], [s, c]]` (`c² + s² = 1`) the
  shadow's columns are `(c², s²)` and `(s², c²)`, `perm = c² − s²`, and each column's collision
  probability (its purity, `Σ T²`) is `(1 + perm²)/2`: **the permanent is the purity of the reading,
  centred**: `perm² = 2·purity − 1`. At the collapse the purity is `½` (its minimum) and the column's
  entropy is `log 2` (its maximum, `rotation_collapse_entropy`). So on a rotation the collapse is
  both where the reading's mutual information vanishes and where each column's entropy is largest.
  Off rotations (exterior flows) the columns become equal but need not be uniform: the vanishing of
  the mutual information is the statement that holds in general.
-/

namespace ObeliskV6.Analysis.Information.ShadowInfo

open Real ObeliskV6.Analysis.Information.Shannon

noncomputable section

theorem sharedInfo_of_product {I J : Type*} [Fintype I] [Fintype J] (P : I × J → ℝ)
    (a : I → ℝ) (b : J → ℝ) (h : ∀ z, P z = a z.1 * b z.2) (hg : grand P ≠ 0) :
    sharedInfo P = 0 := by
  have hpp : productPart P = P := by
    funext z
    have hr : rowTot P z.1 = a z.1 * ∑ j, b j := by
      simp only [rowTot, h, Finset.mul_sum]
    have hc : colTot P z.2 = (∑ i, a i) * b z.2 := by
      simp only [colTot, h, Finset.sum_mul]
    have hg' : grand P = (∑ i, a i) * ∑ j, b j := by
      simp only [grand, Fintype.sum_prod_type, h, Finset.sum_mul_sum]
    simp only [productPart]
    rw [hr, hc, h z]
    rw [hg'] at hg ⊢
    have ha := left_ne_zero_of_mul hg
    have hb := right_ne_zero_of_mul hg
    field_simp
  unfold sharedInfo relEnt
  rw [hpp]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hz : P z = 0
  · rw [hz, zero_mul]
  · rw [div_self hz, Real.log_one, mul_zero]

open ObeliskV6.Forms.HarmonicQuadruple (M2)
open ObeliskV6.Bridges.FlowShadow (shadowM)
open ObeliskV6.Bridges.ReadingShadow (perm)

/-- The joint law of input direction and output through the shadow. -/
def joint (M : M2 ℚ) (pr : Fin 2 → ℝ) : Fin 2 × Fin 2 → ℝ :=
  fun z => pr z.1 * (shadowM M z.2.val z.1.val : ℝ)

/-- **At the collapse the reading carries no information about the input.** -/
theorem collapse_zero_info (M : M2 ℚ) (hM : ObeliskV6.Forms.HarmonicQuadruple.det M ≠ 0)
    (hp : perm M = 0) (pr : Fin 2 → ℝ) (hπ : ∑ j, pr j = 1) :
    sharedInfo (joint M pr) = 0 := by
  obtain ⟨h0, h1⟩ := ObeliskV6.Bridges.ReadingShadow.shadow_singular_of_perm M hM hp
  have hst := ObeliskV6.Bridges.FlowShadow.shadowM_stochastic M hM
  have hcol : shadowM M 0 0 + shadowM M 1 0 = 1 := by
    have := hst.2 0 (by omega)
    simpa [Obelisk.sumTo] using this
  have hcol' : ((shadowM M 0 0 : ℚ) : ℝ) + ((shadowM M 1 0 : ℚ) : ℝ) = 1 := by
    exact_mod_cast hcol
  have hprod : ∀ z : Fin 2 × Fin 2, joint M pr z = pr z.1 * (shadowM M z.2.val 0 : ℝ) := by
    intro z
    unfold joint
    congr 2
    obtain ⟨j, hj⟩ := z.1
    obtain ⟨i, hi⟩ := z.2
    interval_cases j <;> interval_cases i <;> simp [h0, h1]
  apply sharedInfo_of_product _ pr (fun i => (shadowM M i.val 0 : ℝ)) hprod
  simp only [grand, Fintype.sum_prod_type, hprod, ← Finset.mul_sum, ← Finset.sum_mul,
    Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one]
  rw [hcol', mul_one]
  rw [Fin.sum_univ_two] at hπ
  rw [hπ]; exact one_ne_zero

/-- On a rotation the permanent is `c² − s²`. -/
theorem rotation_perm (c s : ℚ) : perm ⟨c, -s, s, c⟩ = c * c - s * s := by
  simp [perm]; ring

/-- The collision probability (purity) of a column `(c², s²)` is `(1 + perm²)/2`. -/
theorem rotation_collision (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    (c ^ 2) ^ 2 + (s ^ 2) ^ 2 = (1 + (c ^ 2 - s ^ 2) ^ 2) / 2 := by
  have : s ^ 2 = 1 - c ^ 2 := by linarith
  rw [this]; ring

/-- At the collapse (`c² = s²`) the column is `(½, ½)`: purity `½`, entropy `log 2`. -/
theorem rotation_collapse_entropy (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (hp : c ^ 2 - s ^ 2 = 0) :
    (c ^ 2) ^ 2 + (s ^ 2) ^ 2 = 1 / 2 ∧ binEntropy (c ^ 2) = Real.log 2 := by
  have hc : c ^ 2 = 1 / 2 := by linarith
  have hs : s ^ 2 = 1 / 2 := by linarith
  refine ⟨by rw [hc, hs]; norm_num, ?_⟩
  rw [hc, show (1 : ℝ) / 2 = 2⁻¹ by norm_num, binEntropy_two_inv]

end

end ObeliskV6.Analysis.Information.ShadowInfo
