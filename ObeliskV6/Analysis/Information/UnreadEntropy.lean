import Mathlib

/-!
# Entropy of an unread binary output: the deficits from one bit

Mathlib. An unread binary output whose eigenvalues are `(1 ± r)/2`, `|r| ≤ 1` (for a path,
`r = bᵀ R_P a`, the transport's matrix element). Entropies in bits.

* `vn_deficit_le`: **`1 − S₁ ≤ r²`**, i.e. `h₂((1 + r)/2) ≥ (1 − r²)` bits: the von Neumann entropy
  falls short of one bit by at most `r²`. Equality at `r = 0` and `r = ±1`.
* `min_deficit_eq`: `1 − S_∞ = log₂(1 + |r|)`.
* `collision_deficit_eq`: `1 − S₂ = log₂(1 + r²)`.

The proof of the first: `F(r) = h((1 + r)/2) − (1 − r²) log 2` has `F(0) = F(1) = 0` and derivative
`G(r) = ½ log((1 − r)/(1 + r)) + 2r log 2`. `G` is concave on `[0, 1)` (`G' = 2 log 2 − 1/(1 − r²)` is
decreasing) with `G(0) = 0`, so `G` is nonnegative up to some point and negative after it; `F` rises
from `0` and then falls to `0`, so `F ≥ 0`.
-/

namespace ObeliskV6.Analysis.Information.UnreadEntropy

open Real Set

noncomputable section

/-- `F(r) = h((1 + r)/2) − (1 − r²) log 2` (nats). -/
def F (r : ℝ) : ℝ := binEntropy ((1 + r) / 2) - (1 - r ^ 2) * log 2

/-- Its derivative `G(r) = ½ (log(1 − r) − log(1 + r)) + 2 r log 2`. -/
def G (r : ℝ) : ℝ := (log (1 - r) - log (1 + r)) / 2 + 2 * r * log 2

theorem hasDerivAt_F {r : ℝ} (h0 : -1 < r) (h1 : r < 1) : HasDerivAt F (G r) r := by
  have hp0 : (1 + r) / 2 ≠ 0 := by intro h; linarith
  have hp1 : (1 + r) / 2 ≠ 1 := by intro h; linarith
  have hb := hasDerivAt_binEntropy hp0 hp1
  have hlin : HasDerivAt (fun r : ℝ => (1 + r) / 2) (1 / 2) r := by
    have := ((hasDerivAt_id r).const_add 1).div_const 2; simpa using this
  have hcomp := hb.comp r hlin
  have hq : HasDerivAt (fun r : ℝ => (1 - r ^ 2) * log 2) (-(2 * r) * log 2) r := by
    have := ((hasDerivAt_pow 2 r).const_sub 1).mul_const (log 2); simpa using this
  have := hcomp.sub hq
  refine this.congr_deriv ?_
  unfold G
  have e1 : 1 - (1 + r) / 2 = (1 - r) / 2 := by ring
  rw [e1, log_div (by linarith) (by norm_num), log_div (by linarith) (by norm_num)]
  ring

theorem hasDerivAt_G {r : ℝ} (h0 : -1 < r) (h1 : r < 1) :
    HasDerivAt G (2 * log 2 - 1 / (1 - r ^ 2)) r := by
  have ha : HasDerivAt (fun r : ℝ => log (1 - r)) (-1 / (1 - r)) r := by
    have := ((hasDerivAt_id r).const_sub 1).log (by simp; linarith); simpa [neg_div] using this
  have hb : HasDerivAt (fun r : ℝ => log (1 + r)) (1 / (1 + r)) r := by
    have := ((hasDerivAt_id r).const_add 1).log (by simp; linarith); simpa using this
  have hc : HasDerivAt (fun r : ℝ => 2 * r * log 2) (2 * log 2) r := by
    have := ((hasDerivAt_id r).const_mul 2).mul_const (log 2); simpa using this
  have := ((ha.sub hb).div_const 2).add hc
  refine this.congr_deriv ?_
  have h1' : 1 - r ≠ 0 := by linarith
  have h0' : 1 + r ≠ 0 := by linarith
  have : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
  rw [this]; field_simp; ring

theorem G_zero : G 0 = 0 := by simp [G]

/-- `G` is concave on `[0, 1)`. -/
theorem G_concave : ConcaveOn ℝ (Ico 0 1) G := by
  have hD : Convex ℝ (Ico (0 : ℝ) 1) := convex_Ico 0 1
  have hint : interior (Ico (0 : ℝ) 1) = Ioo 0 1 := interior_Ico
  apply AntitoneOn.concaveOn_of_deriv hD
  · intro x hx
    exact (hasDerivAt_G (by linarith [hx.1]) hx.2).continuousAt.continuousWithinAt
  · rw [hint]; intro x hx
    exact (hasDerivAt_G (by linarith [hx.1]) hx.2).differentiableAt.differentiableWithinAt
  · rw [hint]
    intro x hx y hy hxy
    rw [(hasDerivAt_G (by linarith [hx.1]) hx.2).deriv, (hasDerivAt_G (by linarith [hy.1]) hy.2).deriv]
    have hx2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hy2 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have : 1 / (1 - x ^ 2) ≤ 1 / (1 - y ^ 2) :=
      one_div_le_one_div_of_le hy2 (by nlinarith [hx.1, hy.1])
    linarith

/-- Concavity through `G(0) = 0`: for `0 ≤ s ≤ r < 1`, `s G(r) ≤ r G(s)`. -/
theorem G_chord {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r < 1) : s * G r ≤ r * G s := by
  rcases eq_or_lt_of_le (hs.trans hsr) with h | h
  · rw [← h, G_zero]; simp
  have := G_concave.2 (show (0 : ℝ) ∈ Ico 0 1 from ⟨le_refl 0, by norm_num⟩) ⟨h.le, hr⟩
    (show 0 ≤ 1 - s / r by rw [sub_nonneg, div_le_one h]; exact hsr)
    (div_nonneg hs h.le) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, G_zero] at this
  rw [show s / r * r = s by field_simp] at this
  have := mul_le_mul_of_nonneg_left this h.le
  rw [show r * (s / r * G r) = s * G r by field_simp] at this
  linarith

theorem F_zero : F 0 = 0 := by
  simp [F, show (1 : ℝ) / 2 = 2⁻¹ by norm_num, binEntropy_two_inv]

theorem F_one : F 1 = 0 := by simp [F]

theorem F_continuous : Continuous F := by
  unfold F
  exact (binEntropy_continuous.comp (by fun_prop)).sub (by fun_prop)

/-- **`F ≥ 0` on `[0, 1]`.** -/
theorem F_nonneg {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : 0 ≤ F r := by
  rcases eq_or_lt_of_le h0 with rfl | h0'
  · rw [F_zero]
  rcases eq_or_lt_of_le h1 with rfl | h1'
  · rw [F_one]
  rcases le_or_gt 0 (G r) with hG | hG
  · -- `G ≥ 0` on `[0, r]`, so `F` rises on `[0, r]`.
    have mono : MonotoneOn F (Icc 0 r) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r) F_continuous.continuousOn
      · rw [interior_Icc]; intro x hx
        exact (hasDerivAt_F (by linarith [hx.1]) (by linarith [hx.2])).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]; intro x hx
        rw [(hasDerivAt_F (by linarith [hx.1]) (by linarith [hx.2])).deriv]
        have := G_chord hx.1.le hx.2.le h1'
        nlinarith [hx.1]
    have := mono ⟨le_refl 0, h0⟩ ⟨h0, le_refl r⟩ h0
    rw [F_zero] at this; exact this
  · -- `G < 0` on `[r, 1)`, so `F` falls on `[r, 1]`.
    have anti : AntitoneOn F (Icc r 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc r 1) F_continuous.continuousOn
      · rw [interior_Icc]; intro x hx
        exact (hasDerivAt_F (by linarith [hx.1]) hx.2).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]; intro x hx
        rw [(hasDerivAt_F (by linarith [hx.1]) hx.2).deriv]
        have := G_chord h0 hx.1.le hx.2
        nlinarith [hx.1]
    have := anti ⟨le_refl r, h1⟩ ⟨h1, le_refl 1⟩ h1
    rw [F_one] at this; exact this

/-- **`1 − S₁ ≤ r²`** in bits, for `|r| ≤ 1`. -/
theorem vn_deficit_le {r : ℝ} (h : |r| ≤ 1) : 1 - binEntropy ((1 + r) / 2) / log 2 ≤ r ^ 2 := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hF : 0 ≤ F |r| := F_nonneg (abs_nonneg r) h
  have hsym : binEntropy ((1 + r) / 2) = binEntropy ((1 + |r|) / 2) := by
    rcases abs_cases r with ⟨e, _⟩ | ⟨e, _⟩
    · rw [e]
    · rw [e, ← binEntropy_one_sub]; congr 1; ring
  rw [hsym]
  have key : (1 - r ^ 2) * log 2 ≤ binEntropy ((1 + |r|) / 2) := by
    unfold F at hF; rw [sq_abs] at hF; linarith
  have := (le_div_iff₀ hl).mpr key
  linarith

/-- **`1 − S_∞ = log₂(1 + |r|)`**: the min-entropy is `−log₂((1 + |r|)/2)`. -/
theorem min_deficit_eq (r : ℝ) : 1 - (-logb 2 ((1 + |r|) / 2)) = logb 2 (1 + |r|) := by
  have hp : 0 < 1 + |r| := by positivity
  rw [logb_div hp.ne' (by norm_num), logb_self_eq_one (by norm_num)]; ring

/-- **`1 − S₂ = log₂(1 + r²)`**: the collision probability is `(1 + r²)/2`. -/
theorem collision_deficit_eq (r : ℝ) :
    ((1 + r) / 2) ^ 2 + ((1 - r) / 2) ^ 2 = (1 + r ^ 2) / 2 ∧
      1 - (-logb 2 ((1 + r ^ 2) / 2)) = logb 2 (1 + r ^ 2) := by
  have hp : 0 < 1 + r ^ 2 := by positivity
  refine ⟨by ring, ?_⟩
  rw [logb_div hp.ne' (by norm_num), logb_self_eq_one (by norm_num)]; ring

end

end ObeliskV6.Analysis.Information.UnreadEntropy
