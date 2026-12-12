import ObeliskV6.Analysis.Memory.HadamardRounding

/-!
# A six-state witness for five response coordinates

The first five rows are cyclic shifts. The last row cancels their common coordinate sum.
The origin weights have zero first moment and scalar second moment, giving ten explicit
preparations. This establishes attainment without any optimality assumption.
-/

namespace ObeliskV6.Analysis.Memory.HadamardSix

open Real

noncomputable section

/-- The smaller root of the six-state candidate polynomial. -/
def contrast : ℝ := 3 - 4 * √3 / 3

theorem contrast_bounds : 69 / 100 < contrast ∧ contrast < 7 / 10 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hn := Real.sqrt_nonneg 3
  unfold contrast
  constructor <;> nlinarith

theorem contrast_pos : 0 < contrast := by linarith [contrast_bounds.1]

theorem contrast_polynomial : 3 * contrast ^ 2 - 18 * contrast + 11 = 0 := by
  unfold contrast
  linarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

private def x : ℝ := 3 - 2 * √3
private def y : ℝ := 2 * √3 / 3 - 1

/-- Six readout vectors in the five-dimensional cube. -/
def V : Fin 6 → Fin 5 → ℝ :=
  ![![-1, 1, 1, x, y],
    ![1, 1, x, y, -1],
    ![1, x, y, -1, 1],
    ![x, y, -1, 1, 1],
    ![y, -1, 1, 1, x],
    ![-1, -1, -1, -1, -1]]

private def mass : Fin 6 → ℝ := ![1, 1, 1, 1, 1, contrast]

/-- The first five origin weights are equal. The sixth is scaled by the contrast. -/
def weight (j : Fin 6) : ℝ := mass j / (5 + contrast)

/-- The endpoint preparation for coordinate `i` and sign `s`. -/
def mixture (i : Fin 5) (s : ℝ) (j : Fin 6) : ℝ :=
  weight j * (1 + s * V j i)

theorem response_bound (j : Fin 6) (i : Fin 5) : |V j i| ≤ 1 := by
  obtain ⟨hl, hu⟩ := contrast_bounds
  unfold contrast at hl hu
  have hx : |x| ≤ 1 := by unfold x; rw [abs_le]; constructor <;> linarith
  have hy : |y| ≤ 1 := by unfold y; rw [abs_le]; constructor <;> linarith
  fin_cases j <;> fin_cases i <;> simp [V, hx, hy]

private theorem denom_pos : 0 < 5 + contrast := by linarith [contrast_pos]

theorem weight_pos (j : Fin 6) : 0 < weight j := by
  apply div_pos _ denom_pos
  fin_cases j <;> simp [mass, contrast_pos]

theorem weight_sum : ∑ j, weight j = 1 := by
  unfold weight
  rw [← Finset.sum_div, div_eq_iff denom_pos.ne']
  simp [Fin.sum_univ_succ, mass]
  ring

theorem mean_zero (i : Fin 5) : ∑ j, weight j * V j i = 0 := by
  simp only [weight, div_mul_eq_mul_div, ← Finset.sum_div]
  suffices ∑ j, mass j * V j i = 0 by rw [this, zero_div]
  fin_cases i <;> simp [Fin.sum_univ_succ, mass, V, x, y, contrast] <;> ring

/-- The three identities for the diagonal, the adjacent shifts and the two-step shifts. -/
private theorem correlations :
    3 + x ^ 2 + y ^ 2 + contrast = contrast * (5 + contrast) ∧
    x + x * y - y + contrast = 0 ∧ -1 + 2 * y + contrast = 0 := by
  unfold x y contrast
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  constructor
  · linarith
  constructor <;> linarith

set_option maxHeartbeats 800000 in
private theorem second_mass (i m : Fin 5) :
    ∑ j, mass j * V j i * V j m = (if m = i then contrast else 0) * (5 + contrast) := by
  obtain ⟨hd, h₁, h₂⟩ := correlations
  fin_cases i <;> fin_cases m <;> norm_num [Fin.sum_univ_succ, mass, V] <;>
    linarith only [hd, h₁, h₂]

theorem covariance (i m : Fin 5) :
    ∑ j, weight j * V j i * V j m = if m = i then contrast else 0 := by
  simp only [weight, div_mul_eq_mul_div, ← Finset.sum_div]
  exact (div_eq_iff denom_pos.ne').mpr (second_mass i m)

theorem mixture_nonneg (i : Fin 5) {s : ℝ} (hs : s = 1 ∨ s = -1) (j : Fin 6) :
    0 ≤ mixture i s j := by
  apply mul_nonneg (weight_pos j).le
  obtain ⟨hl, hu⟩ := abs_le.mp (response_bound j i)
  rcases hs with rfl | rfl <;> linarith

theorem mixture_sum (i : Fin 5) (s : ℝ) : ∑ j, mixture i s j = 1 := by
  calc
    _ = ∑ j, (weight j + s * (weight j * V j i)) :=
      Finset.sum_congr rfl fun j _ => by unfold mixture; ring
    _ = 1 := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, weight_sum, mean_zero]; ring

theorem mixture_mean (i : Fin 5) (s : ℝ) (m : Fin 5) :
    ∑ j, mixture i s j * V j m = if m = i then s * contrast else 0 := by
  calc
    _ = ∑ j, (weight j * V j m + s * (weight j * V j i * V j m)) :=
      Finset.sum_congr rfl fun j _ => by unfold mixture; ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, mean_zero, covariance]
      split <;> ring

/-- All ten signed axis endpoints are attainable with these same six readout vectors. -/
theorem holdsAt : HadamardRounding.HoldsAt (3 - 4 * √3 / 3) V := by
  refine ⟨response_bound, fun i s hs => ?_⟩
  exact ⟨mixture i s, mixture_nonneg i hs, mixture_sum i s, mixture_mean i s⟩

end

end ObeliskV6.Analysis.Memory.HadamardSix
