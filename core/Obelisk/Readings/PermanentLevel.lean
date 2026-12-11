import Obelisk.Geometry

/-! **Carried into v6** from obelisk-v5 `Obelisk/Bridges/PermanentCone.lean`, branch `claude/project-thread-m20e8n` (no PR). Proofs unchanged; only imports changed, and names that v6 had already defined are taken from v6. Adds `2 × 2` and `3 × 3` matrix permanents and second elementary symmetric polynomials `σ₂` near the all-ones matrix `J`: level sets of the permanent. It shares the 2×2 identity with `Readings.PermanentCone` and adds the `n = 3` expansion, the `σ₂` identity for `n = 3`, the real level-space bound and the complex centred line. Its "45°" wording is v5's; here the cone is `det = 0` of the block (`Readings.MatrixChart`). -/

/-!
# The permanent's level cone at the all-ones matrix

Source: `reviews/research-frontiers/permanent-cone/README.md` (6 December 2026). The question
is L-gct-086 on pequalnp.com: linear spaces `L` of `n × n` matrices with
`perm(J + t) = n!` for every `t ∈ L`.

**Expansion.** `perm(J + s t) = Σ_k (n-k)! σ_k(t) s^k`, where `σ_k(t)` is the sum of the
permanents of the `k × k` submatrices of `t`. A level space kills every `σ_k`. Lean checks the
expansion at `n = 2` and `n = 3` (`perm2_expand`, `perm3_expand`); the general `n` is the
paper proof in the source.

**Size 2: the determinant face.** On the balanced plane (entries sum to zero) a `2 × 2`
perturbation is `D εεᵀ + u ε1ᵀ + v 1εᵀ`, with `ε = (1, -1)`. Its `σ₂` is `2 (D² - u² - v²)`,
which is twice the determinant of the block `[[D + u, v], [v, D - u]]` (`balanced_sigma2`).
So `perm(J + s t) = 2 + 2 s² det` for every `s` (`balanced_level_expansion`). The level lines
of the permanent through `J` are exactly the null rays `D² = u² + v²` of that block: the round
cone of slope 1 (`balanced_level_iff`). The slope is not chosen. It is the ratio of two
combinatorial weights, and both are 1.

**Size 3: the real ceiling.** `2 σ₂ = S² - Σ R_i² - Σ C_j² + Σ t_ij²`, with `S` the entry sum,
`R` the row sums and `C` the column sums (`sigma2_three_identity`). When every row and column
sum is zero, `2 σ₂` is the sum of the squares of the entries, so over an ordered ring a level
direction with zero line sums is zero (`real_centered_level_zero`). That is the step that caps
real level spaces at `2n - 2` (paper, every `n`). Over a ring with `i * i = -1` the same step
fails: `complex_centered_line` is a centered line on which the permanent stays 6.
-/
namespace Obelisk
namespace PermanentCone

open Lean.Grind

section Ring
variable {α : Type} [CommRing α]

/-- Permanent of `[[a, b], [c, d]]`. -/
def perm2 (a b c d : α) : α := a * d + b * c

/-- Permanent of a `3 × 3` matrix, rows `(a, b, c)`, `(d, e, f)`, `(g, h, k)`. -/
def perm3 (a b c d e f g h k : α) : α :=
  a * e * k + a * f * h + b * d * k + b * f * g + c * d * h + c * e * g

/-- `σ₂` of a `3 × 3` matrix: the sum of the permanents of its nine `2 × 2` submatrices. -/
def sigma2_3 (a b c d e f g h k : α) : α :=
  perm2 a b d e + perm2 a c d f + perm2 b c e f +
  perm2 a b g h + perm2 a c g k + perm2 b c h k +
  perm2 d e g h + perm2 d f g k + perm2 e f h k

/-- `perm(J + s t) = 2 + s σ₁ + s² σ₂` at size 2. -/
theorem perm2_expand (s a b c d : α) :
    perm2 (1 + s * a) (1 + s * b) (1 + s * c) (1 + s * d) =
      2 + s * (a + b + c + d) + s ^ 2 * perm2 a b c d := by
  unfold perm2; grind

/-- `perm(J + s t) = 3! + 2! s σ₁ + 1! s² σ₂ + 0! s³ σ₃` at size 3. -/
theorem perm3_expand (s a b c d e f g h k : α) :
    perm3 (1 + s * a) (1 + s * b) (1 + s * c) (1 + s * d) (1 + s * e) (1 + s * f)
        (1 + s * g) (1 + s * h) (1 + s * k) =
      6 + 2 * s * (a + b + c + d + e + f + g + h + k) +
        s ^ 2 * sigma2_3 a b c d e f g h k + s ^ 3 * perm3 a b c d e f g h k := by
  unfold perm3 sigma2_3 perm2; grind

/-- Balanced coordinates: `t = D εεᵀ + u ε1ᵀ + v 1εᵀ` with `ε = (1, -1)`, as
`(t₁₁, t₁₂, t₂₁, t₂₂)`. -/
def balanced (D u v : α) : α × α × α × α :=
  (D + u + v, -D + u - v, -D - u + v, D - u - v)

/-- Determinant of the determinant-face block `[[D + u, v], [v, D - u]]`. -/
def blockDet (D u v : α) : α := (D + u) * (D - u) - v * v

/-- Balanced perturbations have entry sum zero. -/
theorem balanced_sum (D u v : α) :
    let t := balanced D u v
    t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = 0 := by
  simp only [balanced]; grind

/-- On the balanced plane, `σ₂` is twice the determinant of the determinant-face block. -/
theorem balanced_sigma2 (D u v : α) :
    let t := balanced D u v
    perm2 t.1 t.2.1 t.2.2.1 t.2.2.2 = 2 * blockDet D u v ∧
      blockDet D u v = D ^ 2 - (u ^ 2 + v ^ 2) := by
  simp only [balanced, perm2, blockDet]; constructor <;> grind

/-- Along a balanced direction, `perm(J + s t) = 2 + 2 s² det` for every `s`. -/
theorem balanced_level_expansion (s D u v : α) :
    let t := balanced D u v
    perm2 (1 + s * t.1) (1 + s * t.2.1) (1 + s * t.2.2.1) (1 + s * t.2.2.2) =
      2 + 2 * s ^ 2 * blockDet D u v := by
  simp only [balanced, perm2, blockDet]; grind

/-- The traceless part of the block squares to `(u² + v²) I`: the off-diagonal entry vanishes
and both diagonal entries equal `u² + v²`. -/
theorem traceless_block_square (u v : α) :
    u * u + v * v = u ^ 2 + v ^ 2 ∧ u * v + v * (-u) = 0 ∧ v * v + (-u) * (-u) = u ^ 2 + v ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- `2 σ₂ = S² - Σ R_i² - Σ C_j² + Σ t_ij²` at size 3. -/
theorem sigma2_three_identity (a b c d e f g h k : α) :
    2 * sigma2_3 a b c d e f g h k =
      (a + b + c + d + e + f + g + h + k) ^ 2
        - ((a + b + c) ^ 2 + (d + e + f) ^ 2 + (g + h + k) ^ 2)
        - ((a + d + g) ^ 2 + (b + e + h) ^ 2 + (c + f + k) ^ 2)
        + (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 + g ^ 2 + h ^ 2 + k ^ 2) := by
  unfold sigma2_3 perm2; grind

/-- With every row and column sum zero, `2 σ₂` is the sum of the squares of the entries. -/
theorem centered_sigma2 (a b c d e f g h k : α)
    (r1 : a + b + c = 0) (r2 : d + e + f = 0) (r3 : g + h + k = 0)
    (c1 : a + d + g = 0) (c2 : b + e + h = 0) (_c3 : c + f + k = 0) :
    2 * sigma2_3 a b c d e f g h k =
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 + g ^ 2 + h ^ 2 + k ^ 2 := by
  rw [sigma2_three_identity]; grind

end Ring

section Ordered
variable {α : Type} [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [OrderedRing α]

private theorem sq_eq_zero {x : α} (h : x ^ 2 = 0) : x = 0 := by
  rcases Std.lt_trichotomy x 0 with hx | hx | hx
  · have := OrderedRing.mul_pos_of_neg_of_neg hx hx; grind
  · exact hx
  · have := OrderedRing.mul_pos hx hx; grind

/-- At size 2 a balanced direction is a level line (`perm(J + s t) = 2` for every `s`) exactly
when it lies on the round cone `D² = u² + v²`. -/
theorem balanced_level_iff (D u v : α) :
    (∀ s : α, (let t := balanced D u v
      perm2 (1 + s * t.1) (1 + s * t.2.1) (1 + s * t.2.2.1) (1 + s * t.2.2.2) = 2)) ↔
      D ^ 2 = u ^ 2 + v ^ 2 := by
  have two : (2 : α) ≠ 0 := by
    have := OrderedRing.zero_lt_one (R := α); grind
  constructor
  · intro h
    have h1 := h 1
    simp only [balanced, perm2] at h1
    grind
  · intro h s
    simp only [balanced, perm2]; grind

/-- Over an ordered ring, a `3 × 3` direction with every row and column sum zero and `σ₂ = 0`
is zero. This is the step that caps real level spaces at `2n - 2`. -/
theorem real_centered_level_zero (a b c d e f g h k : α)
    (r1 : a + b + c = 0) (r2 : d + e + f = 0) (r3 : g + h + k = 0)
    (c1 : a + d + g = 0) (c2 : b + e + h = 0) (c3 : c + f + k = 0)
    (q : sigma2_3 a b c d e f g h k = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 ∧ k = 0 := by
  have hs := centered_sigma2 a b c d e f g h k r1 r2 r3 c1 c2 c3
  rw [q] at hs
  have pa := OrderedRing.sq_nonneg (a := a)
  have pb := OrderedRing.sq_nonneg (a := b)
  have pc := OrderedRing.sq_nonneg (a := c)
  have pd := OrderedRing.sq_nonneg (a := d)
  have pe := OrderedRing.sq_nonneg (a := e)
  have pf := OrderedRing.sq_nonneg (a := f)
  have pg := OrderedRing.sq_nonneg (a := g)
  have ph := OrderedRing.sq_nonneg (a := h)
  have pk := OrderedRing.sq_nonneg (a := k)
  refine ⟨sq_eq_zero ?_, sq_eq_zero ?_, sq_eq_zero ?_, sq_eq_zero ?_, sq_eq_zero ?_,
    sq_eq_zero ?_, sq_eq_zero ?_, sq_eq_zero ?_, sq_eq_zero ?_⟩ <;> grind

end Ordered

section Imaginary
variable {α : Type} [CommRing α]

/-- With `i * i = -1`, the centered direction
`[[0, 1+i, -1-i], [1-i, -1, i], [-1+i, -i, 1]]` keeps `perm(J + s t) = 6` for every `s`.
The real step `real_centered_level_zero` has no complex analogue. -/
theorem complex_centered_line (i s : α) (hi : i * i = -1) :
    perm3 (1 + s * 0) (1 + s * (1 + i)) (1 + s * (-1 - i))
      (1 + s * (1 - i)) (1 + s * (-1)) (1 + s * i)
      (1 + s * (-1 + i)) (1 + s * (-i)) (1 + s * 1) = 6 := by
  unfold perm3; grind

end Imaginary

end PermanentCone
end Obelisk
