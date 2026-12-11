import Mathlib
import ObeliskV6.Analysis.Memory.CommonMemorySuff

/-!
# Four states always carry the two gates, so the minimum is three or four

Mathlib, over `ℝ`. Completes the three-state boundary of `CommonMemory` and `CommonMemorySuff`.

The states are the axis diamond `(1, 0), (0, 1), (−1, 0), (0, −1)`. Its convex hull is
`|x| + |z| ≤ 1`, which contains the preparation diamond at every contrast `0 ≤ l ≤ 1`. Each damped
reflection sends a vertex to a point of the same segment: `a S₀` keeps the axis and `b S₁` swaps
the two axes, so the image is an endpoint mixture with weights `(1 ± a)/2` or `(1 ± b)/2`. The
resulting tables are column-stochastic and intertwine the gates on every state,
`W U = gateU a · W` and `W V = gateV b · W`. Nothing about the cone `a⁻² + b⁻² ≥ 4` is used.

**Proved.**
* `four_memory_suff`: for `0 ≤ a, b ≤ 1` and `0 ≤ l ≤ 1`, this square is a common four-state model.
* `diamond_not_one`, `diamond_not_two`: for `l ≠ 0` the four diamond points are not one point and
  not a segment, so fewer than three states cannot hold them.
* `least_common_memory`: for `0 < a, b ≤ 1` and `0 < l ≤ 1/2`, a three-state model exists exactly
  on the cone `a⁻² + b⁻² ≥ 4`, and a four-state model exists everywhere. Off the cone the least
  number of states is four (`minimum_off_cone`); at full strength `a = b = 1` this is the pair of
  undamped reflections.
-/

namespace ObeliskV6.Analysis.Memory.CommonMemoryFour

open ObeliskV6.Analysis.Memory.CommonMemory
open ObeliskV6.Analysis.Memory.CommonMemorySuff

noncomputable section

/-! ## 1. The axis square -/

/-- Response means of the axis diamond: rows `1, x, z`. -/
def sqW : Matrix (Fin 3) (Fin 4) ℝ :=
  !![1, 1, 1, 1; 1, 0, -1, 0; 0, 1, 0, -1]

/-- The top-left three columns, the affine frame of three of the vertices. -/
def leftMinor (W : Matrix (Fin 3) (Fin 4) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => W i (Fin.castLE (by decide : 3 ≤ 4) j)

/-- Column-stochastic table of `a S₀`: each image lies on the segment between `(±1, 0)`. -/
def sqU (a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ (1 + a) / 2, 0, (1 - a) / 2, 0;
      0, (1 - a) / 2, 0, (1 + a) / 2;
      (1 - a) / 2, 0, (1 + a) / 2, 0;
      0, (1 + a) / 2, 0, (1 - a) / 2 ]

/-- Column-stochastic table of `b S₁`: each image lies on the segment between `(0, ±1)`. -/
def sqV (b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ 0, (1 + b) / 2, 0, (1 - b) / 2;
      (1 + b) / 2, 0, (1 - b) / 2, 0;
      0, (1 - b) / 2, 0, (1 + b) / 2;
      (1 - b) / 2, 0, (1 + b) / 2, 0 ]

theorem sq_carries_U (a : ℝ) : sqW * sqU a = gateU a * sqW := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sqW, sqU, gateU, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four] <;> ring

theorem sq_carries_V (b : ℝ) : sqW * sqV b = gateV b * sqW := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sqW, sqV, gateV, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four] <;> ring

theorem sqU_nonneg (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (i j : Fin 4) : 0 ≤ sqU a i j := by
  fin_cases i <;> fin_cases j <;> simp [sqU] <;> linarith

theorem sqV_nonneg (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (i j : Fin 4) : 0 ≤ sqV b i j := by
  fin_cases i <;> fin_cases j <;> simp [sqV] <;> linarith

theorem sqU_col (a : ℝ) (j : Fin 4) : ∑ i : Fin 4, sqU a i j = 1 := by
  fin_cases j <;> simp [sqU, Fin.sum_univ_four] <;> ring

theorem sqV_col (b : ℝ) (j : Fin 4) : ∑ i : Fin 4, sqV b i j = 1 := by
  fin_cases j <;> simp [sqV, Fin.sum_univ_four] <;> ring

theorem sq_minor_det : (leftMinor sqW).det = 2 := by
  have h : leftMinor sqW = !![1, 1, 1; 1, 0, -1; 0, 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h, Matrix.det_fin_three]
  norm_num

theorem sq_means (j : Fin 4) : sqW 0 j = 1 ∧ |sqW 1 j| ≤ 1 ∧ |sqW 2 j| ≤ 1 := by
  fin_cases j <;> norm_num [sqW]

/-! ## 2. Four states suffice for every strength -/

/-- **A common four-state model** of the two gates at preparation contrast `l`. The same clauses
as `CommonModel`, on four states: the rows `1, x, z` span the affine plane, the tables are
column-stochastic and carry the gates, the means lie in the square, and the diamond is prepared
by mixtures. -/
def FourModel (a b l : ℝ) : Prop :=
  ∃ W : Matrix (Fin 3) (Fin 4) ℝ, ∃ U V : Matrix (Fin 4) (Fin 4) ℝ,
    (leftMinor W).det ≠ 0 ∧
    W * U = gateU a * W ∧ W * V = gateV b * W ∧
    (∀ i j, 0 ≤ U i j) ∧ (∀ i j, 0 ≤ V i j) ∧
    (∀ j, ∑ i : Fin 4, U i j = 1) ∧ (∀ j, ∑ i : Fin 4, V i j = 1) ∧
    (∀ j, W 0 j = 1 ∧ |W 1 j| ≤ 1 ∧ |W 2 j| ≤ 1) ∧
    (∀ p1 p2 : ℝ, ((p1 = l ∨ p1 = -l) ∧ p2 = 0) ∨ (p1 = 0 ∧ (p2 = l ∨ p2 = -l)) →
      ∃ w : Fin 4 → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j : Fin 4, w j = 1) ∧
        (∑ j : Fin 4, w j * W 1 j = p1) ∧ (∑ j : Fin 4, w j * W 2 j = p2))

/-- Weights of `(s l, 0)` on the axis diamond. -/
def diaX (l s : ℝ) : Fin 4 → ℝ
  | 0 => (1 + s * l) / 2
  | 1 => 0
  | 2 => (1 - s * l) / 2
  | 3 => 0

/-- Weights of `(0, s l)` on the axis diamond. -/
def diaZ (l s : ℝ) : Fin 4 → ℝ
  | 0 => 0
  | 1 => (1 + s * l) / 2
  | 2 => 0
  | 3 => (1 - s * l) / 2

theorem diaX_nonneg (l s : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hs : s = 1 ∨ s = -1) (j : Fin 4) :
    0 ≤ diaX l s j := by
  fin_cases j <;> simp [diaX] <;> rcases hs with rfl | rfl <;> linarith

theorem diaZ_nonneg (l s : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hs : s = 1 ∨ s = -1) (j : Fin 4) :
    0 ≤ diaZ l s j := by
  fin_cases j <;> simp [diaZ] <;> rcases hs with rfl | rfl <;> linarith

theorem diaX_sum (l s : ℝ) : ∑ j : Fin 4, diaX l s j = 1 := by
  simp [diaX, Fin.sum_univ_four]; ring

theorem diaZ_sum (l s : ℝ) : ∑ j : Fin 4, diaZ l s j = 1 := by
  simp [diaZ, Fin.sum_univ_four]; ring

theorem diaX_mean (l s : ℝ) :
    (∑ j : Fin 4, diaX l s j * sqW 1 j = s * l) ∧ (∑ j : Fin 4, diaX l s j * sqW 2 j = 0) := by
  refine ⟨?_, ?_⟩
  · simp [diaX, sqW, Fin.sum_univ_four]; ring
  · simp [diaX, sqW, Fin.sum_univ_four]

theorem diaZ_mean (l s : ℝ) :
    (∑ j : Fin 4, diaZ l s j * sqW 1 j = 0) ∧ (∑ j : Fin 4, diaZ l s j * sqW 2 j = s * l) := by
  refine ⟨?_, ?_⟩
  · simp [diaZ, sqW, Fin.sum_univ_four]
  · simp [diaZ, sqW, Fin.sum_univ_four]; ring

/-- **Four states always suffice.** For every `0 ≤ a, b ≤ 1` and every preparation contrast
`0 ≤ l ≤ 1`, the axis diamond carries both gates. -/
theorem four_memory_suff (a b l : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) : FourModel a b l := by
  refine ⟨sqW, sqU a, sqV b, ?_, sq_carries_U a, sq_carries_V b,
    sqU_nonneg a ha0 ha1, sqV_nonneg b hb0 hb1, sqU_col a, sqV_col b, sq_means, ?_⟩
  · rw [sq_minor_det]; norm_num
  · intro p1 p2 hp
    rcases hp with ⟨h1 | h1, rfl⟩ | ⟨rfl, h2 | h2⟩
    · rw [h1]
      exact ⟨diaX l 1, diaX_nonneg l 1 hl0 hl1 (Or.inl rfl), diaX_sum l 1,
        by simpa [one_mul] using (diaX_mean l 1).1, (diaX_mean l 1).2⟩
    · rw [h1]
      exact ⟨diaX l (-1), diaX_nonneg l (-1) hl0 hl1 (Or.inr rfl), diaX_sum l (-1),
        by simpa [neg_one_mul] using (diaX_mean l (-1)).1, (diaX_mean l (-1)).2⟩
    · rw [h2]
      exact ⟨diaZ l 1, diaZ_nonneg l 1 hl0 hl1 (Or.inl rfl), diaZ_sum l 1,
        (diaZ_mean l 1).1, by simpa [one_mul] using (diaZ_mean l 1).2⟩
    · rw [h2]
      exact ⟨diaZ l (-1), diaZ_nonneg l (-1) hl0 hl1 (Or.inr rfl), diaZ_sum l (-1),
        (diaZ_mean l (-1)).1, by simpa [neg_one_mul] using (diaZ_mean l (-1)).2⟩

/-! ## 3. Fewer than three states cannot hold the diamond -/

/-- **One state cannot hold the diamond** at contrast `l ≠ 0`: `(l, 0)` and `(−l, 0)` are distinct. -/
theorem diamond_not_one (l x z : ℝ) (hl : l ≠ 0) :
    ¬ ((x = l ∧ z = 0) ∧ (x = -l ∧ z = 0) ∧ (x = 0 ∧ z = l)) := by
  rintro ⟨⟨rfl, _⟩, ⟨hl', _⟩, _⟩
  exact hl (by linear_combination hl' / 2)

/-- **Two states cannot hold the diamond** at contrast `l ≠ 0`. The four points would lie on the
segment joining the two means, so `(l, 0) − (−l, 0)` and `(0, l) − (0, −l)` would be parallel. -/
theorem diamond_not_two (l : ℝ) (hl : l ≠ 0) (x z : Fin 2 → ℝ) :
    ¬ (∀ p1 p2 : ℝ, ((p1 = l ∨ p1 = -l) ∧ p2 = 0) ∨ (p1 = 0 ∧ (p2 = l ∨ p2 = -l)) →
        ∃ w : Fin 2 → ℝ, (∀ j, 0 ≤ w j) ∧ w 0 + w 1 = 1 ∧
          w 0 * x 0 + w 1 * x 1 = p1 ∧ w 0 * z 0 + w 1 * z 1 = p2) := by
  intro h
  obtain ⟨w, -, hw, hx, hz⟩ := h l 0 (Or.inl ⟨Or.inl rfl, rfl⟩)
  obtain ⟨w', -, hw', hx', hz'⟩ := h (-l) 0 (Or.inl ⟨Or.inr rfl, rfl⟩)
  obtain ⟨u, -, hu, -, uz⟩ := h 0 l (Or.inr ⟨rfl, Or.inl rfl⟩)
  have e1 : (w 1 - w' 1) * (x 1 - x 0) = 2 * l := by
    linear_combination hx - hx' - x 0 * hw + x 0 * hw'
  have e2 : (w 1 - w' 1) * (z 1 - z 0) = 0 := by
    linear_combination hz - hz' - z 0 * hw + z 0 * hw'
  by_cases hst : w 1 - w' 1 = 0
  · rw [hst, zero_mul] at e1
    exact hl (by linarith)
  · have hE : z 1 - z 0 = 0 := (mul_eq_zero.mp e2).resolve_left hst
    have hz0 : z 0 = 0 := by
      have hdiff : z 0 - z 1 = 0 := by linarith
      have : (w 0 + w 1) * z 0 = 0 := by linear_combination hz + w 1 * hdiff
      rw [hw, one_mul] at this
      exact this
    have hlz : z 0 + u 1 * (z 1 - z 0) = l := by linear_combination uz - z 0 * hu
    rw [hE, mul_zero, add_zero, hz0] at hlz
    exact hl hlz.symm

/-! ## 4. The minimum is three on the cone and four off it -/

/-- **The least common memory.** For `0 < a, b ≤ 1` and `0 < l ≤ 1/2`, four states always carry
both gates, three states do so exactly when `a⁻² + b⁻² ≥ 4`, and one or two states cannot even
hold the diamond. -/
theorem least_common_memory (a b l : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1)
    (hl : 0 < l) (hl1 : l ≤ 1 / 2) :
    FourModel a b l ∧
      (CommonModel a b l ↔ 4 ≤ 1 / a ^ 2 + 1 / b ^ 2) ∧
      (∀ x z : ℝ, ¬ ((x = l ∧ z = 0) ∧ (x = -l ∧ z = 0) ∧ (x = 0 ∧ z = l))) ∧
      (∀ x z : Fin 2 → ℝ,
        ¬ (∀ p1 p2 : ℝ, ((p1 = l ∨ p1 = -l) ∧ p2 = 0) ∨ (p1 = 0 ∧ (p2 = l ∨ p2 = -l)) →
            ∃ w : Fin 2 → ℝ, (∀ j, 0 ≤ w j) ∧ w 0 + w 1 = 1 ∧
              w 0 * x 0 + w 1 * x 1 = p1 ∧ w 0 * z 0 + w 1 * z 1 = p2)) := by
  refine ⟨four_memory_suff a b l ha.le ha1 hb.le hb1 hl.le (hl1.trans (by norm_num)),
    common_memory_iff a b l ha ha1 hb hb1 hl.le hl1,
    fun x z => diamond_not_one l x z hl.ne', fun x z => diamond_not_two l hl.ne' x z⟩

/-- **Off the cone the minimum is four.** Three states do not exist, four do. -/
theorem minimum_off_cone (a b l : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1)
    (hl : 0 < l) (hl1 : l ≤ 1 / 2) (h : 1 / a ^ 2 + 1 / b ^ 2 < 4) :
    ¬ CommonModel a b l ∧ FourModel a b l := by
  obtain ⟨h4, hiff, -, -⟩ := least_common_memory a b l ha ha1 hb hb1 hl hl1
  refine ⟨fun hC => ?_, h4⟩
  exact not_le.mpr h (hiff.mp hC)

/-- **Full strength needs four states.** The undamped pair `S₀`, `S₁` is off the cone
(`1⁻² + 1⁻² = 2 < 4`), so three states fail and the axis square carries it. -/
theorem full_strength_needs_four (l : ℝ) (hl : 0 < l) (hl1 : l ≤ 1 / 2) :
    ¬ CommonModel 1 1 l ∧ FourModel 1 1 l := by
  apply minimum_off_cone 1 1 l (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl hl1
  norm_num

end

end ObeliskV6.Analysis.Memory.CommonMemoryFour
