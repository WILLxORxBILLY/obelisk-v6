import Mathlib
import ObeliskV6.Analysis.Information.MemoryBisector

/-!
# Which contact shift a saturated polygon takes

Mathlib, over `ℝ`. A reading, on the plane geometry of `Analysis.Information.MemoryPolygon`. In a
fully contact-saturated `k`-gon the damped reflections `A`, `B` send vertex `j` onto edges
`c − j` and `c′ − j`; the two shifts found numerically are `c′ − c = 0` (index placement,
`MemoryContact.index_contact_regular`, threshold `a = cos(π/k)/cos(π/m)`) and `c′ − c = 1`
(bisector placement, `MemoryBisector.bisector_regular_of_one`, threshold
`a = cos(π/k)/cos(π/k − π/m)`).

Proved (`bisector_ge_index_iff`): for `3 ≤ k ≤ m`, the bisector threshold is at least the index
threshold exactly when `2k ≤ m`, with equality exactly at `m = 2k` (`thresholds_eq_iff`). So a
saturated extremal polygon takes the index shift for `m ≤ 2k` and the bisector shift for
`m ≥ 2k`: the ladder value `a_k(m) = cos(π/k)/cos(max(π/m, π/k − π/m))` of `MemoryPolygon`.
-/

namespace ObeliskV6.Analysis.Information.MemoryShift

open Real

theorem angles_mem (k m : ℝ) (hk : 3 ≤ k) (hkm : k ≤ m) :
    π / k - π / m ∈ Set.Icc 0 π ∧ π / m ∈ Set.Icc 0 π := by
  have hk0 : 0 < k := by linarith
  have hm0 : 0 < m := by linarith
  have h1 : π / m ≤ π / k := div_le_div_of_nonneg_left pi_pos.le hk0 hkm
  have h2 : π / k ≤ π := div_le_self pi_pos.le (by linarith)
  have h3 : 0 ≤ π / m := by positivity
  exact ⟨⟨by linarith, by linarith⟩, ⟨h3, by linarith⟩⟩

/-- `cos(π/k − π/m) ≤ cos(π/m)` exactly when `2k ≤ m`. -/
theorem cos_le_iff (k m : ℝ) (hk : 3 ≤ k) (hkm : k ≤ m) :
    cos (π / k - π / m) ≤ cos (π / m) ↔ 2 * k ≤ m := by
  obtain ⟨hx, hy⟩ := angles_mem k m hk hkm
  rw [strictAntiOn_cos.le_iff_ge hx hy]
  have hk0 : 0 < k := by linarith
  have hm0 : 0 < m := by linarith
  rw [le_sub_iff_add_le, ← two_mul, show 2 * (π / m) = π / (m / 2) by field_simp,
    div_le_div_iff_of_pos_left pi_pos (by positivity) hk0]
  constructor <;> intro h <;> linarith

/-- **The bisector threshold is at least the index threshold exactly when `2k ≤ m`.** -/
theorem bisector_ge_index_iff (k m : ℝ) (hk : 3 ≤ k) (hkm : k ≤ m) :
    cos (π / k) / cos (π / m) ≤ cos (π / k) / cos (π / k - π / m) ↔ 2 * k ≤ m := by
  obtain ⟨hx, hy⟩ := angles_mem k m hk hkm
  have hk0 : 0 < k := by linarith
  have hm0 : 0 < m := by linarith
  have hπk : π / k ≤ π / 3 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) hk
  have hck : 0 < cos (π / k) := cos_pos_of_mem_Ioo ⟨by have := pi_pos; linarith [div_pos pi_pos hk0], by linarith [pi_pos]⟩
  have hcm : 0 < cos (π / m) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hy.1, div_pos pi_pos hm0], by
    have : π / m ≤ π / k := div_le_div_of_nonneg_left pi_pos.le hk0 hkm
    linarith [pi_pos]⟩
  have hcb : 0 < cos (π / k - π / m) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hx.1], by
    have : 0 ≤ π / m := hy.1
    linarith [pi_pos]⟩
  rw [div_le_div_iff_of_pos_left hck hcm hcb]
  exact cos_le_iff k m hk hkm

/-- **The two thresholds agree exactly at `m = 2k`.** -/
theorem thresholds_eq_iff (k m : ℝ) (hk : 3 ≤ k) (hkm : k ≤ m) :
    cos (π / k - π / m) = cos (π / m) ↔ m = 2 * k := by
  obtain ⟨hx, hy⟩ := angles_mem k m hk hkm
  rw [injOn_cos.eq_iff hx hy]
  have hk0 : 0 < k := by linarith
  have hm0 : 0 < m := by linarith
  constructor
  · intro h
    have : π / k = 2 * (π / m) := by linarith
    field_simp at this
    nlinarith [pi_pos]
  · intro h; subst h; field_simp; ring

end ObeliskV6.Analysis.Information.MemoryShift
