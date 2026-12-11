import Mathlib

/-!
# The quotient Gram matrix of two three-state gates has an eigenvalue at most one half

Mathlib, over `ℝ`. Branch-gaps item 80, the general inequality. The traceless quotient block of a
row-stochastic `3 × 3` gate has a symmetric coefficient vector in the fixed regular triangle with
vertices `n₃ = (1, 0)`, `n₁ = (−1/2, √3/2)`, `n₂ = (−1/2, −√3/2)` (barycentric weights
`tr (Pᵢ T)/3`, `Pᵢ` the transpositions; `CommonMemory` uses the same triangle) and a twist `z`. For
two gates with coefficient vectors `x`, `y` and twists `z₁, z₂`, the quotient Gram matrix is
`G = [[|x|² − z₁², x·y − z₁z₂], [x·y − z₁z₂, |y|² − z₂²]]`.

**Proved.**
* `vertex_direction`: for `x`, `y` in the triangle, along the vertex direction `nᵢ` where the summed
  weights `wᵢ + vᵢ` are smallest, `(nᵢ·x)² + (nᵢ·y)² ≤ 1/2`, since `nᵢ·x = (3wᵢ − 1)/2` and
  `wᵢ + vᵢ ≤ 2/3`.
* `gram_half`: **`λ_min(G) ≤ 1/2`.** No `g > 1/2` has `cᵀ G c ≥ g |c|²` for every `c`. The twists
  only lower `G`; the Gram matrix of `x, y` in gate coordinates has the same trace and determinant as
  the one in plane coordinates, and in plane coordinates the vertex direction has Rayleigh quotient
  at most `1/2`. So `G − ½ I` positive definite excludes three states, as `CommonMemory` uses.
-/

namespace ObeliskV6.Analysis.Memory.GramHalf

noncomputable section

/-- A point of the triangle with barycentric weights `w₁, w₂, w₃` on `n₁, n₂, n₃`. -/
def px (w1 w2 w3 : ℝ) : ℝ := w3 - w1 / 2 - w2 / 2
def py (w1 w2 : ℝ) : ℝ := Real.sqrt 3 / 2 * (w1 - w2)

theorem s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- A symmetric `2 × 2` form with nonnegative trace and determinant is nonnegative. -/
theorem form_nonneg (p q r u1 u2 : ℝ) (ht : 0 ≤ p + r) (hd : q ^ 2 ≤ p * r) :
    0 ≤ p * u1 ^ 2 + 2 * q * u1 * u2 + r * u2 ^ 2 := by
  have hp : 0 ≤ p := by nlinarith [sq_nonneg q]
  have hr : 0 ≤ r := by nlinarith [sq_nonneg q]
  rcases hp.lt_or_eq with hp | hp
  · have : 0 ≤ p * (p * u1 ^ 2 + 2 * q * u1 * u2 + r * u2 ^ 2) := by
      nlinarith [sq_nonneg (p * u1 + q * u2), mul_nonneg (sub_nonneg.2 hd) (sq_nonneg u2)]
    exact (mul_nonneg_iff_of_pos_left hp).1 this
  · subst hp
    have : q = 0 := by nlinarith [sq_nonneg q]
    subst this; nlinarith [sq_nonneg u2]

/-- A nonnegative form has nonnegative diagonal and determinant. -/
theorem form_trace_det (p q r : ℝ)
    (h : ∀ c1 c2 : ℝ, 0 ≤ p * c1 ^ 2 + 2 * q * c1 * c2 + r * c2 ^ 2) :
    0 ≤ p ∧ 0 ≤ r ∧ q ^ 2 ≤ p * r := by
  have hp : 0 ≤ p := by simpa using h 1 0
  have hr : 0 ≤ r := by simpa using h 0 1
  refine ⟨hp, hr, ?_⟩
  rcases hp.lt_or_eq with hp' | hp'
  · have := h q (-p)
    nlinarith
  · subst hp'
    have := h (-(r + 1) / 2) q
    nlinarith [sq_nonneg q]

theorem dot3 (w1 w2 w3 : ℝ) (hw : w1 + w2 + w3 = 1) :
    1 * px w1 w2 w3 + 0 * py w1 w2 = (3 * w3 - 1) / 2 := by
  simp only [px, py]; linear_combination (-1 / 2) * hw

theorem dot1 (w1 w2 w3 : ℝ) (hw : w1 + w2 + w3 = 1) :
    -1 / 2 * px w1 w2 w3 + Real.sqrt 3 / 2 * py w1 w2 = (3 * w1 - 1) / 2 := by
  simp only [px, py]; linear_combination ((w1 - w2) / 4) * s3 + (-1 / 2) * hw

theorem dot2 (w1 w2 w3 : ℝ) (hw : w1 + w2 + w3 = 1) :
    -1 / 2 * px w1 w2 w3 + -(Real.sqrt 3 / 2) * py w1 w2 = (3 * w2 - 1) / 2 := by
  simp only [px, py]; linear_combination (-(w1 - w2) / 4) * s3 + (-1 / 2) * hw

/-- **The vertex direction.** -/
theorem vertex_direction (w1 w2 w3 v1 v2 v3 : ℝ) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3)
    (hw : w1 + w2 + w3 = 1) (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2) (hv3 : 0 ≤ v3) (hv : v1 + v2 + v3 = 1) :
    ∃ u1 u2 : ℝ, u1 ^ 2 + u2 ^ 2 = 1 ∧
      (u1 * px w1 w2 w3 + u2 * py w1 w2) ^ 2 + (u1 * px v1 v2 v3 + u2 * py v1 v2) ^ 2 ≤ 1 / 2 := by
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ 2 / 3 →
      ((3 * a - 1) / 2) ^ 2 + ((3 * b - 1) / 2) ^ 2 ≤ 1 / 2 := by
    intro a b ha hb hab; nlinarith
  have h3 := s3
  rcases le_total (w3 + v3) (w1 + v1) with h31 | h13
  · rcases le_total (w3 + v3) (w2 + v2) with h32 | h23
    · refine ⟨1, 0, by norm_num, ?_⟩
      rw [dot3 _ _ _ hw, dot3 _ _ _ hv]; exact key w3 v3 hw3 hv3 (by linarith)
    · refine ⟨-1 / 2, -(Real.sqrt 3 / 2), by nlinarith, ?_⟩
      rw [dot2 _ _ _ hw, dot2 _ _ _ hv]; exact key w2 v2 hw2 hv2 (by linarith)
  · rcases le_total (w1 + v1) (w2 + v2) with h12 | h21
    · refine ⟨-1 / 2, Real.sqrt 3 / 2, by nlinarith, ?_⟩
      rw [dot1 _ _ _ hw, dot1 _ _ _ hv]; exact key w1 v1 hw1 hv1 (by linarith)
    · refine ⟨-1 / 2, -(Real.sqrt 3 / 2), by nlinarith, ?_⟩
      rw [dot2 _ _ _ hw, dot2 _ _ _ hv]; exact key w2 v2 hw2 hv2 (by linarith)

/-- **`λ_min(G) ≤ 1/2`** for the quotient Gram matrix of any two coefficient vectors in the
triangle, whatever the twists. -/
theorem gram_half (w1 w2 w3 v1 v2 v3 z1 z2 g : ℝ) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3)
    (hw : w1 + w2 + w3 = 1) (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2) (hv3 : 0 ≤ v3) (hv : v1 + v2 + v3 = 1)
    (hg : 1 / 2 < g) :
    ¬ ∀ c1 c2 : ℝ,
      g * (c1 ^ 2 + c2 ^ 2) ≤ (c1 * px w1 w2 w3 + c2 * px v1 v2 v3) ^ 2 +
        (c1 * py w1 w2 + c2 * py v1 v2) ^ 2 - (c1 * z1 + c2 * z2) ^ 2 := by
  intro h
  set x1 := px w1 w2 w3; set x2 := py w1 w2; set y1 := px v1 v2 v3; set y2 := py v1 v2
  -- the gate-coordinate Gram form minus `g` is nonnegative
  have hM : ∀ c1 c2 : ℝ, 0 ≤ (x1 ^ 2 + x2 ^ 2 - g) * c1 ^ 2 + 2 * (x1 * y1 + x2 * y2) * c1 * c2 +
      (y1 ^ 2 + y2 ^ 2 - g) * c2 ^ 2 := by
    intro c1 c2
    have := h c1 c2
    nlinarith [sq_nonneg (c1 * z1 + c2 * z2)]
  obtain ⟨ha, hb, hd⟩ := form_trace_det _ _ _ hM
  -- the plane-coordinate form has the same trace and determinant
  have hN : ∀ u1 u2 : ℝ, 0 ≤ (x1 ^ 2 + y1 ^ 2 - g) * u1 ^ 2 + 2 * (x1 * x2 + y1 * y2) * u1 * u2 +
      (x2 ^ 2 + y2 ^ 2 - g) * u2 ^ 2 := fun u1 u2 =>
    form_nonneg _ _ _ u1 u2 (by linarith) (by nlinarith)
  obtain ⟨u1, u2, hu, hle⟩ := vertex_direction w1 w2 w3 v1 v2 v3 hw1 hw2 hw3 hw hv1 hv2 hv3 hv
  have := hN u1 u2
  have e : (x1 ^ 2 + y1 ^ 2 - g) * u1 ^ 2 + 2 * (x1 * x2 + y1 * y2) * u1 * u2 +
      (x2 ^ 2 + y2 ^ 2 - g) * u2 ^ 2 =
      (u1 * x1 + u2 * x2) ^ 2 + (u1 * y1 + u2 * y2) ^ 2 - g * (u1 ^ 2 + u2 ^ 2) := by ring
  rw [e, hu] at this
  linarith

end

end ObeliskV6.Analysis.Memory.GramHalf
