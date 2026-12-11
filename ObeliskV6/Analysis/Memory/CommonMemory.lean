import Mathlib
import Obelisk.Readings.Dynamics.MemoryCost
import ObeliskV6.Bridges.Information.MemoryInvariant

/-!
# The sharp three-state boundary for two gates: `a⁻² + b⁻² ≥ 4`

Mathlib, over `ℝ`. The reading of `Obelisk.Readings.Dynamics.MemoryCost` and
`ObeliskV6.Analysis.Memory.TriangleDiamond`, with two gates instead of one: the damped reflections
`A = a S₀`, `S₀ = diag(1, −1)`, and `B = b S₁`, `S₁ = [[0, 1], [1, 0]]`, acting on the pair of response
means. A common classical model with three states gives each state its means (the rows `1, x, z`
of `W`, invertible once the preparation diamond is held) and carries each gate by one stochastic
table (`W U = gateU a · W`, `W V = gateV b · W`); each table is the same at every use, so the model is
a time-homogeneous chain, a semigroup.

**Proved.**
* `common_memory_bound`: such a model exists only when `a⁻² + b⁻² ≥ 4`.
* `stochastic_bound`, the matrix form: nonnegative row-stochastic `3 × 3` `U, V` with
  `tr U = tr V = tr UV = 1` and `𝒜 = (tr U² − 1)/2 > 0`, `ℬ = (tr V² − 1)/2 > 0` have
  `1/𝒜 + 1/ℬ ≥ 4`, with no common stationary law assumed. In a model, `U` and `V` are similar to
  `gateU a`, `gateV b`, so `tr U = tr V = tr UV = 1`, `𝒜 = a²`, `ℬ = b²`.
* `boundary_attained`: the inequality is sharp along the whole boundary arc: the transposition
  mixtures `x P₁ + (1 − x) P₂`, `y P₁ + (1 − y) P₂`, `1/3 ≤ t ≤ 1`, meet every condition with
  `1/𝒜 + 1/ℬ = 4`.

**The proof.** Write a row-stochastic trace-one `T` on the plane `1^⊥` as `[[X, Y + Z], [Y − Z, −X]]`
in an orthonormal basis: `s_T = (X, Y)` its symmetric part, `Z` its twist. Then
`(tr T² − 1)/2 = |s_T|² − Z²` and `(tr UV − 1)/2 = s_U · s_V − Z_U Z_V` (`stochastic_bound`'s
`linear_combination`s, coefficients found by polynomial division). The traces of `T` against the
three transpositions are nonnegative weights `w` summing to one with `s_T = Σ wᵢ nᵢ`, `nᵢ` the
vertices `(1/2, ±√3/2), (−1, 0)` of one regular triangle of circumradius one. With
`a = √𝒜`, `b = √ℬ`, the matrix `R = [s_U/a, s_V/b]` has `RᵀR = I + ττᵀ`, `τ = (Z_U/a, Z_V/b)`
(`quotient_bound`), so `R` is invertible and expanding: the triangle `kᵢ = R⁻¹ nᵢ` has vertices
summing to zero, inside the unit disk, and contains `(a, 0)` and `(0, b)`. Every edge line of a
triangle centred at the origin with vertices in the unit disk is within `1/2` of the origin (its
edge midpoint is `−kᵢ/2`), so each outward normal `ν = (x, y)` has `2a x ≤ |ν|` and `2b y ≤ |ν|`
(`edge`). If `a⁻² + b⁻² < 4`, both functionals `√(1 − u²) x + u y` and `√(1 − v²) y + v x`
(`u = 1/(2a)`, `v = 1/(2b)`) are `≤ 0` on such normals (`normal_neg`), and they vanish together only
at `0`; three normals summing to zero then all vanish (`no_three`), which is impossible.

The matrix theorem and the triangle lemma are those of the frontier conversation's turn 28 (FR 28 in
`branch-gaps.md`, item 79); the transposition coordinates, the contraction `R` and the normal-cone
argument are its route, written out here and checked by the kernel. Sufficiency at the model level
is `CommonMemorySuff` (`common_memory_iff`).

**Source.** The theorem `common classical minimum = 3 iff a⁻² + b⁻² ≥ 4, else 4` for
`0 < a, b ≤ 1`, `0 < λ ≤ 1/2` is the main result of the boundary-memory checkpoint BM-004 ("The exact
boundary for a reusable classical memory", 10 December 2026), proved there by hand and self-reviewed
only. This module and `CommonMemorySuff` are the kernel verification of the three-state boundary.
`CommonMemoryFour` is the other half: the axis square carries both gates at every strength, so off
the cone the minimum is four.
-/

namespace ObeliskV6.Analysis.Memory.CommonMemory

open Real

/-! ## 1. Normals of a centred triangle cannot all point into a narrow cone -/

/-- `uv < st` with `s = √(1 − u²)`, `t = √(1 − v²)`, when `u² + v² < 1`. -/
theorem uv_lt (u v : ℝ) (huv : u ^ 2 + v ^ 2 < 1) :
    u * v < √(1 - u ^ 2) * √(1 - v ^ 2) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - u ^ 2 by nlinarith)
  have ht := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - v ^ 2 by nlinarith)
  have s0 := Real.sqrt_nonneg (1 - u ^ 2)
  have t0 := Real.sqrt_nonneg (1 - v ^ 2)
  by_contra h
  rw [not_lt] at h
  have h2 : (√(1 - u ^ 2) * √(1 - v ^ 2)) ^ 2 ≤ (u * v) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg s0 t0) h 2
  rw [mul_pow, hs, ht] at h2
  nlinarith

/-- **One normal.** If `ν = (x, y)` has `x ≤ 2uh`, `y ≤ 2vh` with `4h² ≤ x² + y²`, `h > 0`, and
`u² + v² < 1`, then `√(1 − u²) x + u y ≤ 0`. -/
theorem normal_neg (u v x y h : ℝ) (hu : 0 < u) (hv : 0 < v) (huv : u ^ 2 + v ^ 2 < 1)
    (hh : 0 < h) (hr : 4 * h ^ 2 ≤ x ^ 2 + y ^ 2) (hx : x ≤ 2 * u * h) (hy : y ≤ 2 * v * h) :
    √(1 - u ^ 2) * x + u * y ≤ 0 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - u ^ 2 by nlinarith)
  have ht := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - v ^ 2 by nlinarith)
  have s0 : 0 < √(1 - u ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have t0 : 0 < √(1 - v ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have key := uv_lt u v huv
  set s := √(1 - u ^ 2)
  set t := √(1 - v ^ 2)
  rcases lt_or_ge 0 x with hx0 | hx0
  · -- `x > 0` forces `y < 0`, and then `s x ≤ u (−y)`
    have hx2 : x ^ 2 ≤ 4 * u ^ 2 * h ^ 2 := by nlinarith
    have hy0 : y < 0 := by
      by_contra hy0; rw [not_lt] at hy0
      have : y ^ 2 ≤ 4 * v ^ 2 * h ^ 2 := by nlinarith
      have := mul_pos (by positivity : (0 : ℝ) < h ^ 2) (by linarith : (0 : ℝ) < 1 - u ^ 2 - v ^ 2)
      nlinarith
    have hsq : (s * x) ^ 2 ≤ (u * (-y)) ^ 2 := by
      rw [mul_pow, mul_pow, hs]; nlinarith
    have : s * x ≤ u * (-y) :=
      (pow_le_pow_iff_left₀ (by positivity) (by nlinarith) (by norm_num : (2 : ℕ) ≠ 0)).1 hsq
    linarith
  · rcases le_or_gt y 0 with hy0 | hy0
    · nlinarith
    · -- `y > 0` forces `t y ≤ v (−x)`, and then `t (s x + u y) ≤ (−x)(uv − st) ≤ 0`
      have hy2 : y ^ 2 ≤ 4 * v ^ 2 * h ^ 2 := by nlinarith
      have hsq : (t * y) ^ 2 ≤ (v * (-x)) ^ 2 := by
        rw [mul_pow, mul_pow, ht]; nlinarith
      have hty : t * y ≤ v * (-x) :=
        (pow_le_pow_iff_left₀ (by positivity) (by nlinarith) (by norm_num : (2 : ℕ) ≠ 0)).1 hsq
      have : t * (s * x + u * y) ≤ 0 := by nlinarith
      by_contra hc; rw [not_le] at hc
      nlinarith

/-- **Three such normals cannot sum to zero.** -/
theorem no_three (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (huv : u ^ 2 + v ^ 2 < 1)
    (x y h : Fin 3 → ℝ) (hh : ∀ j, 0 < h j) (hr : ∀ j, 4 * h j ^ 2 ≤ x j ^ 2 + y j ^ 2)
    (hx : ∀ j, x j ≤ 2 * u * h j) (hy : ∀ j, y j ≤ 2 * v * h j)
    (sx : x 0 + x 1 + x 2 = 0) (sy : y 0 + y 1 + y 2 = 0) : False := by
  have key := uv_lt u v huv
  have f := fun j => normal_neg u v (x j) (y j) (h j) hu hv huv (hh j) (hr j) (hx j) (hy j)
  have g := fun j => normal_neg v u (y j) (x j) (h j) hv hu (by linarith) (hh j)
    (by linarith [hr j]) (hy j) (hx j)
  have f0 := f 0; have f1 := f 1; have f2 := f 2
  have g0 := g 0; have g1 := g 1; have g2 := g 2
  have ef : √(1 - u ^ 2) * x 0 + u * y 0 + (√(1 - u ^ 2) * x 1 + u * y 1) +
      (√(1 - u ^ 2) * x 2 + u * y 2) = 0 := by linear_combination √(1 - u ^ 2) * sx + u * sy
  have eg : √(1 - v ^ 2) * y 0 + v * x 0 + (√(1 - v ^ 2) * y 1 + v * x 1) +
      (√(1 - v ^ 2) * y 2 + v * x 2) = 0 := by linear_combination √(1 - v ^ 2) * sy + v * sx
  have e0 : √(1 - u ^ 2) * x 0 + u * y 0 = 0 := by linarith
  have e0' : √(1 - v ^ 2) * y 0 + v * x 0 = 0 := by linarith
  -- `(st − uv) x₀ = 0`
  have hx0 : (√(1 - u ^ 2) * √(1 - v ^ 2) - u * v) * x 0 = 0 := by
    linear_combination √(1 - v ^ 2) * e0 - u * e0'
  have x0 : x 0 = 0 := by
    rcases mul_eq_zero.1 hx0 with h | h
    · linarith
    · exact h
  have y0 : y 0 = 0 := by
    rw [x0, mul_zero, zero_add] at e0
    rcases mul_eq_zero.1 e0 with h | h
    · linarith
    · exact h
  have := hr 0; have := hh 0
  rw [x0, y0] at *
  nlinarith

/-! ## 2. A centred triangle in the unit disk -/

/-- **One edge.** For the triangle `k₀, k₁, k₂` (counter-clockwise, vertices summing to zero, `k₀`
in the unit disk) and points `(a, 0)`, `(0, b)` inside it, the outward normal `ν = (x, y)` of the
edge opposite `k₀` and its height `h = ν · k₁` satisfy `h > 0`, `4h² ≤ |ν|²`, `a x ≤ h`, `b y ≤ h`. -/
theorem edge (P0 Q0 P1 Q1 P2 Q2 a b : ℝ) (s1 : P0 + P1 + P2 = 0) (s2 : Q0 + Q1 + Q2 = 0)
    (n0 : P0 ^ 2 + Q0 ^ 2 ≤ 1)
    (hΔ : 0 < (P1 - P0) * (Q2 - Q0) - (Q1 - Q0) * (P2 - P0))
    (α0 α1 α2 : ℝ) (ha0 : 0 ≤ α0) (hα : α0 + α1 + α2 = 1)
    (hax : a = α0 * P0 + α1 * P1 + α2 * P2) (hay : 0 = α0 * Q0 + α1 * Q1 + α2 * Q2)
    (β0 β1 β2 : ℝ) (hb0 : 0 ≤ β0) (hβ : β0 + β1 + β2 = 1)
    (hbx : 0 = β0 * P0 + β1 * P1 + β2 * P2) (hby : b = β0 * Q0 + β1 * Q1 + β2 * Q2) :
    0 < (Q2 - Q1) * P1 + (-(P2 - P1)) * Q1 ∧
    4 * ((Q2 - Q1) * P1 + (-(P2 - P1)) * Q1) ^ 2 ≤ (Q2 - Q1) ^ 2 + (-(P2 - P1)) ^ 2 ∧
    a * (Q2 - Q1) ≤ (Q2 - Q1) * P1 + (-(P2 - P1)) * Q1 ∧
    b * (-(P2 - P1)) ≤ (Q2 - Q1) * P1 + (-(P2 - P1)) * Q1 := by
  set Δ := (P1 - P0) * (Q2 - Q0) - (Q1 - Q0) * (P2 - P0)
  set x := Q2 - Q1
  set y := -(P2 - P1)
  set h := x * P1 + y * Q1
  have hP2 : P2 = -P0 - P1 := by linarith
  have hQ2 : Q2 = -Q0 - Q1 := by linarith
  -- `ν · k₀ = h − Δ`, `ν · k₂ = h`, and `3h = Δ`
  have e0 : x * P0 + y * Q0 = h - Δ := by simp only [x, y, h, Δ]; rw [hP2, hQ2]; ring
  have e2 : x * P2 + y * Q2 = h := by simp only [x, y, h]; rw [hP2, hQ2]; ring
  have e3 : 3 * h = Δ := by simp only [h, x, y, Δ]; rw [hP2, hQ2]; ring
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · -- `2h = −ν · k₀`, Cauchy–Schwarz, and `|k₀| ≤ 1`
    have cs : (x * P0 + y * Q0) ^ 2 ≤ (x ^ 2 + y ^ 2) * (P0 ^ 2 + Q0 ^ 2) := by
      nlinarith [sq_nonneg (x * Q0 - y * P0)]
    have : (x * P0 + y * Q0) ^ 2 = 4 * h ^ 2 := by rw [e0, ← e3]; ring
    calc 4 * h ^ 2 = (x * P0 + y * Q0) ^ 2 := this.symm
      _ ≤ (x ^ 2 + y ^ 2) * (P0 ^ 2 + Q0 ^ 2) := cs
      _ ≤ x ^ 2 + y ^ 2 := mul_le_of_le_one_right (by positivity) n0
  · have : a * x = α0 * (x * P0 + y * Q0) + α1 * (x * P1 + y * Q1) + α2 * (x * P2 + y * Q2) := by
      linear_combination x * hax + y * hay
    rw [this, e0, e2]
    have : 0 ≤ α0 * Δ := mul_nonneg ha0 hΔ.le
    nlinarith
  · have : b * y = β0 * (x * P0 + y * Q0) + β1 * (x * P1 + y * Q1) + β2 * (x * P2 + y * Q2) := by
      linear_combination x * hbx + y * hby
    rw [this, e0, e2]
    have : 0 ≤ β0 * Δ := mul_nonneg hb0 hΔ.le
    nlinarith

/-- **A centred triangle in the unit disk containing `(a, 0)` and `(0, b)` has
`a⁻² + b⁻² ≥ 4`** (counter-clockwise case). -/
theorem centred_ccw (P0 Q0 P1 Q1 P2 Q2 a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (s1 : P0 + P1 + P2 = 0) (s2 : Q0 + Q1 + Q2 = 0)
    (n0 : P0 ^ 2 + Q0 ^ 2 ≤ 1) (n1 : P1 ^ 2 + Q1 ^ 2 ≤ 1) (n2 : P2 ^ 2 + Q2 ^ 2 ≤ 1)
    (hΔ : 0 < (P1 - P0) * (Q2 - Q0) - (Q1 - Q0) * (P2 - P0))
    (α0 α1 α2 : ℝ) (ha0 : 0 ≤ α0) (ha1 : 0 ≤ α1) (ha2 : 0 ≤ α2) (hα : α0 + α1 + α2 = 1)
    (hax : a = α0 * P0 + α1 * P1 + α2 * P2) (hay : 0 = α0 * Q0 + α1 * Q1 + α2 * Q2)
    (β0 β1 β2 : ℝ) (hb0 : 0 ≤ β0) (hb1 : 0 ≤ β1) (hb2 : 0 ≤ β2) (hβ : β0 + β1 + β2 = 1)
    (hbx : 0 = β0 * P0 + β1 * P1 + β2 * P2) (hby : b = β0 * Q0 + β1 * Q1 + β2 * Q2) :
    4 ≤ 1 / a ^ 2 + 1 / b ^ 2 := by
  have E0 := edge P0 Q0 P1 Q1 P2 Q2 a b s1 s2 n0 hΔ α0 α1 α2 ha0 hα hax hay β0 β1 β2 hb0 hβ hbx hby
  have E1 := edge P1 Q1 P2 Q2 P0 Q0 a b (by linarith) (by linarith) n1 (by nlinarith)
    α1 α2 α0 ha1 (by linarith) (by linarith) (by linarith) β1 β2 β0 hb1 (by linarith)
    (by linarith) (by linarith)
  have E2 := edge P2 Q2 P0 Q0 P1 Q1 a b (by linarith) (by linarith) n2 (by nlinarith)
    α2 α0 α1 ha2 (by linarith) (by linarith) (by linarith) β2 β0 β1 hb2 (by linarith)
    (by linarith) (by linarith)
  by_contra hlt
  rw [not_le] at hlt
  set u := 1 / (2 * a)
  set v := 1 / (2 * b)
  have hu : 0 < u := by positivity
  have hv : 0 < v := by positivity
  have huv : u ^ 2 + v ^ 2 < 1 := by
    have e : u ^ 2 + v ^ 2 = (1 / a ^ 2 + 1 / b ^ 2) / 4 := by simp only [u, v]; field_simp; ring
    rw [e]; linarith
  -- the three normals and heights
  let X : Fin 3 → ℝ := ![Q2 - Q1, Q0 - Q2, Q1 - Q0]
  let Y : Fin 3 → ℝ := ![-(P2 - P1), -(P0 - P2), -(P1 - P0)]
  let H : Fin 3 → ℝ := ![(Q2 - Q1) * P1 + (-(P2 - P1)) * Q1, (Q0 - Q2) * P2 + (-(P0 - P2)) * Q2,
    (Q1 - Q0) * P0 + (-(P1 - P0)) * Q0]
  have scale : ∀ (c z k : ℝ), 0 < c → c * z ≤ k → z ≤ 2 * (1 / (2 * c)) * k := by
    intro c z k hc hk
    rw [show 2 * (1 / (2 * c)) * k = k / c by field_simp]
    rw [le_div_iff₀ hc]; linarith
  apply no_three u v hu hv huv X Y H
  · intro j; fin_cases j
    exacts [E0.1, E1.1, E2.1]
  · intro j; fin_cases j
    exacts [E0.2.1, E1.2.1, E2.2.1]
  · intro j; fin_cases j
    exacts [scale a _ _ ha E0.2.2.1, scale a _ _ ha E1.2.2.1, scale a _ _ ha E2.2.2.1]
  · intro j; fin_cases j
    exacts [scale b _ _ hb E0.2.2.2, scale b _ _ hb E1.2.2.2, scale b _ _ hb E2.2.2.2]
  · simp only [X, Matrix.cons_val]; ring
  · simp only [Y, Matrix.cons_val]; ring

/-- Either orientation. -/
theorem centred (P0 Q0 P1 Q1 P2 Q2 a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (s1 : P0 + P1 + P2 = 0) (s2 : Q0 + Q1 + Q2 = 0)
    (n0 : P0 ^ 2 + Q0 ^ 2 ≤ 1) (n1 : P1 ^ 2 + Q1 ^ 2 ≤ 1) (n2 : P2 ^ 2 + Q2 ^ 2 ≤ 1)
    (hΔ : (P1 - P0) * (Q2 - Q0) - (Q1 - Q0) * (P2 - P0) ≠ 0)
    (α0 α1 α2 : ℝ) (ha0 : 0 ≤ α0) (ha1 : 0 ≤ α1) (ha2 : 0 ≤ α2) (hα : α0 + α1 + α2 = 1)
    (hax : a = α0 * P0 + α1 * P1 + α2 * P2) (hay : 0 = α0 * Q0 + α1 * Q1 + α2 * Q2)
    (β0 β1 β2 : ℝ) (hb0 : 0 ≤ β0) (hb1 : 0 ≤ β1) (hb2 : 0 ≤ β2) (hβ : β0 + β1 + β2 = 1)
    (hbx : 0 = β0 * P0 + β1 * P1 + β2 * P2) (hby : b = β0 * Q0 + β1 * Q1 + β2 * Q2) :
    4 ≤ 1 / a ^ 2 + 1 / b ^ 2 := by
  rcases lt_or_gt_of_ne hΔ with h | h
  · exact centred_ccw P0 Q0 P2 Q2 P1 Q1 a b ha hb (by linarith) (by linarith) n0 n2 n1
      (by nlinarith) α0 α2 α1 ha0 ha2 ha1 (by linarith) (by linarith) (by linarith)
      β0 β2 β1 hb0 hb2 hb1 (by linarith) (by linarith) (by linarith)
  · exact centred_ccw P0 Q0 P1 Q1 P2 Q2 a b ha hb s1 s2 n0 n1 n2 h α0 α1 α2 ha0 ha1 ha2 hα hax hay
      β0 β1 β2 hb0 hb1 hb2 hβ hbx hby

/-! ## 3. From the quotient data to a centred triangle -/

set_option maxHeartbeats 2000000 in
/-- **The quotient inequality.** Two vectors `s_U = (x₁, y₁)`, `s_V = (x₂, y₂)` in the regular
triangle with vertices `(1/2, ±√3/2)`, `(−1, 0)` (weights `w`, `w'`), with twists `z₁, z₂`,
`𝒜 = |s_U|² − z₁² > 0`, `ℬ = |s_V|² − z₂² > 0` and `s_U · s_V = z₁ z₂`, have
`1/𝒜 + 1/ℬ ≥ 4`. -/
theorem quotient_bound (x1 y1 z1 x2 y2 z2 : ℝ)
    (hA : 0 < x1 ^ 2 + y1 ^ 2 - z1 ^ 2) (hB : 0 < x2 ^ 2 + y2 ^ 2 - z2 ^ 2)
    (horth : x1 * x2 + y1 * y2 = z1 * z2)
    (w0 w1 w2 : ℝ) (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw : w0 + w1 + w2 = 1)
    (hx1 : x1 = w0 * (1 / 2) + w1 * (1 / 2) + w2 * (-1))
    (hy1 : y1 = w0 * (√3 / 2) + w1 * (-(√3 / 2)) + w2 * 0)
    (v0 v1 v2 : ℝ) (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2) (hv : v0 + v1 + v2 = 1)
    (hx2 : x2 = v0 * (1 / 2) + v1 * (1 / 2) + v2 * (-1))
    (hy2 : y2 = v0 * (√3 / 2) + v1 * (-(√3 / 2)) + v2 * 0) :
    4 ≤ 1 / (x1 ^ 2 + y1 ^ 2 - z1 ^ 2) + 1 / (x2 ^ 2 + y2 ^ 2 - z2 ^ 2) := by
  set A := x1 ^ 2 + y1 ^ 2 - z1 ^ 2
  set B := x2 ^ 2 + y2 ^ 2 - z2 ^ 2
  have r3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set a := √A
  set b := √B
  have ha : 0 < a := Real.sqrt_pos.2 hA
  have hb : 0 < b := Real.sqrt_pos.2 hB
  have ha2 : a ^ 2 = A := Real.sq_sqrt hA.le
  have hb2 : b ^ 2 = B := Real.sq_sqrt hB.le
  -- the columns `c₁ = s_U / a`, `c₂ = s_V / b`, the twist `τ = (z₁/a, z₂/b)` and `D = det [c₁ c₂]`
  set c1x := x1 / a
  set c1y := y1 / a
  set c2x := x2 / b
  set c2y := y2 / b
  set t1 := z1 / a
  set t2 := z2 / b
  have g11 : c1x ^ 2 + c1y ^ 2 = 1 + t1 ^ 2 := by
    simp only [c1x, c1y, t1]; field_simp; rw [ha2]; simp only [A]; ring
  have g22 : c2x ^ 2 + c2y ^ 2 = 1 + t2 ^ 2 := by
    simp only [c2x, c2y, t2]; field_simp; rw [hb2]; simp only [B]; ring
  have g12 : c1x * c2x + c1y * c2y = t1 * t2 := by
    simp only [c1x, c1y, c2x, c2y, t1, t2]; field_simp; linear_combination horth
  set D := c1x * c2y - c2x * c1y
  have hD2 : D ^ 2 = 1 + t1 ^ 2 + t2 ^ 2 := by
    have : D ^ 2 = (c1x ^ 2 + c1y ^ 2) * (c2x ^ 2 + c2y ^ 2) - (c1x * c2x + c1y * c2y) ^ 2 := by
      simp only [D]; ring
    rw [this, g11, g22, g12]; ring
  have hD : D ≠ 0 := by
    intro h0; rw [h0] at hD2; nlinarith [sq_nonneg t1, sq_nonneg t2]
  -- `k = R⁻¹ n` for the three vertices `n`
  let K1 : ℝ → ℝ → ℝ := fun nx ny => (c2y * nx - c2x * ny) / D
  let K2 : ℝ → ℝ → ℝ := fun nx ny => (c1x * ny - c1y * nx) / D
  -- `|k|² = |n|² − (τ · k)²`
  have norm_k : ∀ nx ny : ℝ, K1 nx ny ^ 2 + K2 nx ny ^ 2 =
      nx ^ 2 + ny ^ 2 - (t1 * K1 nx ny + t2 * K2 nx ny) ^ 2 := by
    intro nx ny
    have Rk1 : c1x * K1 nx ny + c2x * K2 nx ny = nx := by
      simp only [K1, K2]; field_simp; simp only [D]; ring
    have Rk2 : c1y * K1 nx ny + c2y * K2 nx ny = ny := by
      simp only [K1, K2]; field_simp; simp only [D]; ring
    linear_combination (-(K1 nx ny) ^ 2) * g11 - (K2 nx ny) ^ 2 * g22 -
      2 * K1 nx ny * K2 nx ny * g12 + (c1x * K1 nx ny + c2x * K2 nx ny + nx) * Rk1 +
      (c1y * K1 nx ny + c2y * K2 nx ny + ny) * Rk2
  have unit : ∀ nx ny : ℝ, nx ^ 2 + ny ^ 2 = 1 → K1 nx ny ^ 2 + K2 nx ny ^ 2 ≤ 1 := by
    intro nx ny hn
    rw [norm_k, hn]; nlinarith [sq_nonneg (t1 * K1 nx ny + t2 * K2 nx ny)]
  have q3 : (√3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, r3]; norm_num
  have hn1 : (1 / 2 : ℝ) ^ 2 + (√3 / 2) ^ 2 = 1 := by rw [q3]; norm_num
  have hn2 : (1 / 2 : ℝ) ^ 2 + (-(√3 / 2)) ^ 2 = 1 := by rw [neg_sq, q3]; norm_num
  have hn3 : (-1 : ℝ) ^ 2 + 0 ^ 2 = 1 := by norm_num
  have xa : x1 = a * c1x := by simp only [c1x]; field_simp
  have ya : y1 = a * c1y := by simp only [c1y]; field_simp
  have xb : x2 = b * c2x := by simp only [c2x]; field_simp
  have yb : y2 = b * c2y := by simp only [c2y]; field_simp
  -- the weights carry over by linearity: `Σ w k = R⁻¹ s_U = R⁻¹ (a c₁) = (a, 0)`
  have e1x : w0 * K1 (1 / 2) (√3 / 2) + w1 * K1 (1 / 2) (-(√3 / 2)) + w2 * K1 (-1) 0 = K1 x1 y1 := by
    simp only [K1]; rw [hx1, hy1]; field_simp; ring
  have e1y : w0 * K2 (1 / 2) (√3 / 2) + w1 * K2 (1 / 2) (-(√3 / 2)) + w2 * K2 (-1) 0 = K2 x1 y1 := by
    simp only [K2]; rw [hx1, hy1]; field_simp; ring
  have e2x : v0 * K1 (1 / 2) (√3 / 2) + v1 * K1 (1 / 2) (-(√3 / 2)) + v2 * K1 (-1) 0 = K1 x2 y2 := by
    simp only [K1]; rw [hx2, hy2]; field_simp; ring
  have e2y : v0 * K2 (1 / 2) (√3 / 2) + v1 * K2 (1 / 2) (-(√3 / 2)) + v2 * K2 (-1) 0 = K2 x2 y2 := by
    simp only [K2]; rw [hx2, hy2]; field_simp; ring
  have k1a : K1 x1 y1 = a := by
    simp only [K1]; rw [xa, ya, div_eq_iff hD]; simp only [D]; ring
  have k2a : K2 x1 y1 = 0 := by
    simp only [K2]; rw [xa, ya]; simp only [D]; field_simp; ring
  have k1b : K1 x2 y2 = 0 := by
    simp only [K1]; rw [xb, yb]; simp only [D]; field_simp; ring
  have k2b : K2 x2 y2 = b := by
    simp only [K2]; rw [xb, yb, div_eq_iff hD]; simp only [D]; ring
  -- the vertices `k` are not collinear
  have hΔ : (K1 (1 / 2) (-(√3 / 2)) - K1 (1 / 2) (√3 / 2)) * (K2 (-1) 0 - K2 (1 / 2) (√3 / 2)) -
      (K2 (1 / 2) (-(√3 / 2)) - K2 (1 / 2) (√3 / 2)) * (K1 (-1) 0 - K1 (1 / 2) (√3 / 2)) ≠ 0 := by
    have e : (K1 (1 / 2) (-(√3 / 2)) - K1 (1 / 2) (√3 / 2)) * (K2 (-1) 0 - K2 (1 / 2) (√3 / 2)) -
        (K2 (1 / 2) (-(√3 / 2)) - K2 (1 / 2) (√3 / 2)) * (K1 (-1) 0 - K1 (1 / 2) (√3 / 2)) =
        -(3 * √3 / 2) / D := by
      simp only [K1, K2]; field_simp; simp only [D]; ring
    rw [e]
    have : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
    exact div_ne_zero (by linarith) hD
  have := centred (K1 (1 / 2) (√3 / 2)) (K2 (1 / 2) (√3 / 2)) (K1 (1 / 2) (-(√3 / 2)))
    (K2 (1 / 2) (-(√3 / 2))) (K1 (-1) 0) (K2 (-1) 0) a b ha hb
    (by simp only [K1]; field_simp; ring) (by simp only [K2]; field_simp; ring)
    (unit _ _ hn1) (unit _ _ hn2) (unit _ _ hn3) hΔ
    w0 w1 w2 hw0 hw1 hw2 hw (by rw [e1x, k1a]) (by rw [e1y, k2a])
    v0 v1 v2 hv0 hv1 hv2 hv (by rw [e2x, k1b]) (by rw [e2y, k2b])
  rwa [ha2, hb2] at this


/-! ## 4. Stochastic matrices -/

/-- **The matrix inequality.** Nonnegative row-stochastic `3 × 3` matrices `U = (uᵢⱼ)`,
`V = (vᵢⱼ)` with `tr U = tr V = tr UV = 1`, `𝒜 = (tr U² − 1)/2 > 0` and `ℬ = (tr V² − 1)/2 > 0`
have `1/𝒜 + 1/ℬ ≥ 4`. No common stationary law is assumed. -/
theorem stochastic_bound (u00 u01 u02 u10 u11 u12 u20 u21 u22 v00 v01 v02 v10 v11 v12 v20 v21 v22 : ℝ)
    (hu : 0 ≤ u00 ∧ 0 ≤ u01 ∧ 0 ≤ u02 ∧ 0 ≤ u10 ∧ 0 ≤ u11 ∧ 0 ≤ u12 ∧ 0 ≤ u20 ∧ 0 ≤ u21 ∧ 0 ≤ u22)
    (hv : 0 ≤ v00 ∧ 0 ≤ v01 ∧ 0 ≤ v02 ∧ 0 ≤ v10 ∧ 0 ≤ v11 ∧ 0 ≤ v12 ∧ 0 ≤ v20 ∧ 0 ≤ v21 ∧ 0 ≤ v22)
    (ru0 : u00 + u01 + u02 = 1) (ru1 : u10 + u11 + u12 = 1) (ru2 : u20 + u21 + u22 = 1)
    (rv0 : v00 + v01 + v02 = 1) (rv1 : v10 + v11 + v12 = 1) (rv2 : v20 + v21 + v22 = 1)
    (tU : u00 + u11 + u22 = 1) (tV : v00 + v11 + v22 = 1)
    (tUV : (u00 * v00 + u01 * v10 + u02 * v20 + u10 * v01 + u11 * v11 + u12 * v21 + u20 * v02 + u21 * v12 + u22 * v22) = 1)
    (hA : 0 < ((u00 * u00 + u11 * u11 + u22 * u22 + 2 * (u01 * u10 + u02 * u20 + u12 * u21)) - 1) / 2) (hB : 0 < ((v00 * v00 + v11 * v11 + v22 * v22 + 2 * (v01 * v10 + v02 * v20 + v12 * v21)) - 1) / 2) :
    4 ≤ 1 / (((u00 * u00 + u11 * u11 + u22 * u22 + 2 * (u01 * u10 + u02 * u20 + u12 * u21)) - 1) / 2) + 1 / (((v00 * v00 + v11 * v11 + v22 * v22 + 2 * (v01 * v10 + v02 * v20 + v12 * v21)) - 1) / 2) := by
  obtain ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22⟩ := hu
  obtain ⟨b00, b01, b02, b10, b11, b12, b20, b21, b22⟩ := hv
  have r3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  -- the quotient coordinates `s = (X, √3 Y)` and twist `√3 Z`
  have f1 : ((u00 * u00 + u11 * u11 + u22 * u22 + 2 * (u01 * u10 + u02 * u20 + u12 * u21)) - 1) / 2 = ((u00 - 2 * u01 + u02 - 2 * u10 + u11 + u12 + u20 + u21 - 2 * u22) / 6) ^ 2 + (√3 * ((u00 - u02 - u11 + u12 - u20 + u21) / 6)) ^ 2 - (√3 * ((u01 - u02 - u10 + u12 + u20 - u21) / 6)) ^ 2 := by
    rw [mul_pow, mul_pow, r3]
    linear_combination ((5*u00 - u01 - u02 + 10*u10 - 8*u11 - 2*u12 + 22*u20 + 10*u21 + 4*u22 - 1)/18) / 2 * ru0 + (-(6*u00 - 12*u01 + u10 - 5*u11 + u12 - 10*u20 - 22*u21 - 4*u22 + 3)/18) / 2 * ru1 + (-(18*u00 + 12*u01 + 12*u10 + 18*u11 + u20 + u21 - 5*u22 - 31)/18) / 2 * ru2 + ((u00 + u11 + u22 - 1)/2) / 2 * tU
  have f1v : ((v00 * v00 + v11 * v11 + v22 * v22 + 2 * (v01 * v10 + v02 * v20 + v12 * v21)) - 1) / 2 = ((v00 - 2 * v01 + v02 - 2 * v10 + v11 + v12 + v20 + v21 - 2 * v22) / 6) ^ 2 + (√3 * ((v00 - v02 - v11 + v12 - v20 + v21) / 6)) ^ 2 - (√3 * ((v01 - v02 - v10 + v12 + v20 - v21) / 6)) ^ 2 := by
    rw [mul_pow, mul_pow, r3]
    linear_combination ((5*v00 - v01 - v02 + 10*v10 - 8*v11 - 2*v12 + 22*v20 + 10*v21 + 4*v22 - 1)/18) / 2 * rv0 + (-(6*v00 - 12*v01 + v10 - 5*v11 + v12 - 10*v20 - 22*v21 - 4*v22 + 3)/18) / 2 * rv1 + (-(18*v00 + 12*v01 + 12*v10 + 18*v11 + v20 + v21 - 5*v22 - 31)/18) / 2 * rv2 + ((v00 + v11 + v22 - 1)/2) / 2 * tV
  have f2 : ((u00 - 2 * u01 + u02 - 2 * u10 + u11 + u12 + u20 + u21 - 2 * u22) / 6) * ((v00 - 2 * v01 + v02 - 2 * v10 + v11 + v12 + v20 + v21 - 2 * v22) / 6) + (√3 * ((u00 - u02 - u11 + u12 - u20 + u21) / 6)) * (√3 * ((v00 - v02 - v11 + v12 - v20 + v21) / 6)) =
      (√3 * ((u01 - u02 - u10 + u12 + u20 - u21) / 6)) * (√3 * ((v01 - v02 - v10 + v12 + v20 - v21) / 6)) := by
    have e : (√3 * ((u00 - u02 - u11 + u12 - u20 + u21) / 6)) * (√3 * ((v00 - v02 - v11 + v12 - v20 + v21) / 6)) - (√3 * ((u01 - u02 - u10 + u12 + u20 - u21) / 6)) * (√3 * ((v01 - v02 - v10 + v12 + v20 - v21) / 6)) =
        3 * (((u00 - u02 - u11 + u12 - u20 + u21) / 6) * ((v00 - v02 - v11 + v12 - v20 + v21) / 6) - ((u01 - u02 - u10 + u12 + u20 - u21) / 6) * ((v01 - v02 - v10 + v12 + v20 - v21) / 6)) := by
      rw [show (√3 * ((u00 - u02 - u11 + u12 - u20 + u21) / 6)) * (√3 * ((v00 - v02 - v11 + v12 - v20 + v21) / 6)) - (√3 * ((u01 - u02 - u10 + u12 + u20 - u21) / 6)) * (√3 * ((v01 - v02 - v10 + v12 + v20 - v21) / 6)) =
        √3 ^ 2 * (((u00 - u02 - u11 + u12 - u20 + u21) / 6) * ((v00 - v02 - v11 + v12 - v20 + v21) / 6) - ((u01 - u02 - u10 + u12 + u20 - u21) / 6) * ((v01 - v02 - v10 + v12 + v20 - v21) / 6)) by ring, r3]
    have g : (u00 * v00 + u01 * v10 + u02 * v20 + u10 * v01 + u11 * v11 + u12 * v21 + u20 * v02 + u21 * v12 + u22 * v22) - 1 = 2 * (((u00 - 2 * u01 + u02 - 2 * u10 + u11 + u12 + u20 + u21 - 2 * u22) / 6) * ((v00 - 2 * v01 + v02 - 2 * v10 + v11 + v12 + v20 + v21 - 2 * v22) / 6) + 3 * (((u00 - u02 - u11 + u12 - u20 + u21) / 6) * ((v00 - v02 - v11 + v12 - v20 + v21) / 6) - ((u01 - u02 - u10 + u12 + u20 - u21) / 6) * ((v01 - v02 - v10 + v12 + v20 - v21) / 6))) := by
      linear_combination ((2*v00 - v01 - v02 + 5*v10 - 4*v11 - v12 + 11*v20 + 5*v21 + 2*v22)/18) * ru0 + (-(4*v00 - 5*v01 + v02 + v10 - 2*v11 + v12 - 5*v20 - 11*v21 - 2*v22)/18) * ru1 + (-(4*v00 + v01 - 5*v02 - 5*v10 - 2*v11 - 11*v12 + v20 + v21 - 2*v22)/18) * ru2 + ((2*v00 - v01 - v02 - 3*v10 - 3*v12 + v20 + v21 + 4*v22)/6) * tU +
        ((u00 + u10 + u20)/3) * rv0 + ((u00 + u01 + 2*u11 - u20)/3) * rv1 + (-(2*u00 + u01 + u10 + 2*u11 - 3)/3) * rv2
    linarith
  rw [f1, f1v]
  rw [f1] at hA; rw [f1v] at hB
  apply quotient_bound _ _ _ _ _ _ hA hB f2
    ((u00 + u12 + u21) / 3) ((u02 + u11 + u20) / 3) ((u01 + u10 + u22) / 3)
    (by positivity) (by positivity) (by positivity) (by linarith) (by ring)
    (by ring)
    ((v00 + v12 + v21) / 3) ((v02 + v11 + v20) / 3) ((v01 + v10 + v22) / 3)
    (by positivity) (by positivity) (by positivity) (by linarith) (by ring) (by ring)

/-! ## 5. The common three-state memory of the two gates -/

/-- The gates on the rows `1, x, z` of the response means: `U` keeps the constant, multiplies `x`
by `a` and `z` by `−a`; `V` keeps the constant and sends `x ↦ b z`, `z ↦ b x`. -/
def gateU (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, a, 0; 0, 0, -a]
def gateV (b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, b; 0, b, 0]

private theorem trace_conj (W M N : Matrix (Fin 3) (Fin 3) ℝ) (hW : IsUnit W.det)
    (h : W * M = N * W) : M = W⁻¹ * N * W := by
  calc M = W⁻¹ * (W * M) := (Matrix.nonsing_inv_mul_cancel_left W M hW).symm
    _ = W⁻¹ * N * W := by rw [h, Matrix.mul_assoc]

/-- **The sharp three-state boundary, necessity.** A common three-state model of the two gates
`a S₀`, `b S₁`: states with response means whose rows `1, x, z` form an invertible `W`, and column
stochastic `U, V` (`Uᵢⱼ` the chance of state `i` after state `j`) carrying the gates,
`W U = gateU a · W` and `W V = gateV b · W`. Then `a⁻² + b⁻² ≥ 4`. -/
theorem common_memory_bound (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (W U V : Matrix (Fin 3) (Fin 3) ℝ)
    (hW : W.det ≠ 0) (hU : W * U = gateU a * W) (hV : W * V = gateV b * W)
    (hU0 : ∀ i j, 0 ≤ U i j) (hV0 : ∀ i j, 0 ≤ V i j)
    (hU1 : ∀ j, U 0 j + U 1 j + U 2 j = 1) (hV1 : ∀ j, V 0 j + V 1 j + V 2 j = 1) :
    4 ≤ 1 / a ^ 2 + 1 / b ^ 2 := by
  have hWu : IsUnit W.det := isUnit_iff_ne_zero.2 hW
  have eU := trace_conj W U _ hWu hU
  have eV := trace_conj W V _ hWu hV
  -- traces are those of the gates
  have cyc : ∀ N : Matrix (Fin 3) (Fin 3) ℝ, (W⁻¹ * N * W).trace = N.trace := by
    intro N
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hWu, Matrix.one_mul]
  have tU : U.trace = 1 := by
    rw [eU, cyc]; simp [gateU, Matrix.trace, Fin.sum_univ_three]
  have tV : V.trace = 1 := by
    rw [eV, cyc]; simp [gateV, Matrix.trace, Fin.sum_univ_three]
  have tUU : (U * U).trace = 1 + 2 * a ^ 2 := by
    have : U * U = W⁻¹ * (gateU a * gateU a) * W := by
      rw [eU]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc W, Matrix.mul_nonsing_inv _ hWu, Matrix.one_mul]
    rw [this, cyc]; simp [gateU, Matrix.trace, Fin.sum_univ_three]; ring
  have tVV : (V * V).trace = 1 + 2 * b ^ 2 := by
    have : V * V = W⁻¹ * (gateV b * gateV b) * W := by
      rw [eV]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc W, Matrix.mul_nonsing_inv _ hWu, Matrix.one_mul]
    rw [this, cyc]; simp [gateV, Matrix.trace, Fin.sum_univ_three]; ring
  have tUV : (U * V).trace = 1 := by
    have : U * V = W⁻¹ * (gateU a * gateV b) * W := by
      rw [eU, eV]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc W, Matrix.mul_nonsing_inv _ hWu, Matrix.one_mul]
    rw [this, cyc]; simp [gateU, gateV, Matrix.trace, Fin.sum_univ_three]
  -- the transposes are row stochastic; apply the matrix inequality
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply] at tU tV tUU tVV tUV
  have key := stochastic_bound (U 0 0) (U 1 0) (U 2 0) (U 0 1) (U 1 1) (U 2 1) (U 0 2) (U 1 2) (U 2 2)
    (V 0 0) (V 1 0) (V 2 0) (V 0 1) (V 1 1) (V 2 1) (V 0 2) (V 1 2) (V 2 2)
    ⟨hU0 0 0, hU0 1 0, hU0 2 0, hU0 0 1, hU0 1 1, hU0 2 1, hU0 0 2, hU0 1 2, hU0 2 2⟩
    ⟨hV0 0 0, hV0 1 0, hV0 2 0, hV0 0 1, hV0 1 1, hV0 2 1, hV0 0 2, hV0 1 2, hV0 2 2⟩
    (hU1 0) (hU1 1) (hU1 2) (hV1 0) (hV1 1) (hV1 2) (by linarith) (by linarith)
    (by linarith) (by nlinarith) (by nlinarith)
  have eA : ((U 0 0 * U 0 0 + U 1 1 * U 1 1 + U 2 2 * U 2 2 +
      2 * (U 1 0 * U 0 1 + U 2 0 * U 0 2 + U 2 1 * U 1 2)) - 1) / 2 = a ^ 2 := by linarith
  have eB : ((V 0 0 * V 0 0 + V 1 1 * V 1 1 + V 2 2 * V 2 2 +
      2 * (V 1 0 * V 0 1 + V 2 0 * V 0 2 + V 2 1 * V 1 2)) - 1) / 2 = b ^ 2 := by linarith
  rw [eA, eB] at key
  exact key

/-! ## 6. Sharpness -/

/-- **The boundary is attained.** For `1/3 ≤ t ≤ 1` the transposition mixtures
`U = x P₁ + (1 − x) P₂`, `V = y P₁ + (1 − y) P₂` with `x = (1 + t)/2`, `y = (1 − 1/(3t))/2` are
nonnegative row-stochastic with `tr U = tr V = tr UV = 1`, `𝒜 = (1 + 3t²)/4`,
`ℬ = (1 + 1/(3t²))/4`, and `1/𝒜 + 1/ℬ = 4`; `𝒜` runs over `[1/3, 1]`. -/
theorem boundary_attained (t : ℝ) (h1 : 1 / 3 ≤ t) (h2 : t ≤ 1) :
    let x := (1 + t) / 2
    let y := (1 - 1 / (3 * t)) / 2
    (0 ≤ x ∧ 0 ≤ 1 - x ∧ 0 ≤ y ∧ 0 ≤ 1 - y) ∧
    x * y + (1 - x) * (1 - y) = 1 / 3 ∧
    ((3 * (x ^ 2 + (1 - x) ^ 2) - 1) / 2 = (1 + 3 * t ^ 2) / 4) ∧
    ((3 * (y ^ 2 + (1 - y) ^ 2) - 1) / 2 = (1 + 1 / (3 * t ^ 2)) / 4) ∧
    1 / ((1 + 3 * t ^ 2) / 4) + 1 / ((1 + 1 / (3 * t ^ 2)) / 4) = 4 := by
  intro x y
  have ht : 0 < t := by linarith
  have h3t : 1 / (3 * t) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  refine ⟨⟨by positivity, by simp only [x]; linarith, by simp only [y]; linarith,
    by simp only [y]; have : 0 < 1 / (3 * t) := by positivity
       linarith⟩, ?_, ?_, ?_, ?_⟩
  · simp only [x, y]; field_simp; ring
  · simp only [x]; ring
  · simp only [y]; field_simp; ring
  · field_simp; ring

/-! ## 7. Join to `Readings.Dynamics.MemoryCost` -/

/-- The composite gate `gateV b * gateU a` acts on affine mean coordinates `(1, x, z)` as the
noisy quarter-turn `MemoryCost.turn (a * b)` of strength `a b`. -/
theorem gateV_mul_gateU_turn (a b x z : ℚ) :
    (gateV (b : ℝ) * gateU (a : ℝ)).mulVec ![1, (x : ℝ), (z : ℝ)] =
      ![1, ((Obelisk.Readings.Dynamics.MemoryCost.turn (a * b) (x, z)).1 : ℝ),
        ((Obelisk.Readings.Dynamics.MemoryCost.turn (a * b) (x, z)).2 : ℝ)] := by
  ext i
  fin_cases i
  · simp [gateU, gateV, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three]
  · simp only [gateU, gateV, Obelisk.Readings.Dynamics.MemoryCost.turn, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val']
    push_cast
    ring
  · simp only [gateU, gateV, Obelisk.Readings.Dynamics.MemoryCost.turn, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val']
    push_cast
    ring

/-- Any common three-state model at equal rational strength `r > 0` forces `2 r² ≤ 1` and
therefore inhabits a rational three-state `MemoryCost.TurnModel` for the composite turn of
strength `r²` at diamond contrast `1 / 2`. -/
theorem common_equal_implies_turnModel (r : ℚ) (hr : 0 < r)
    (W U V : Matrix (Fin 3) (Fin 3) ℝ)
    (hW : W.det ≠ 0) (hU : W * U = gateU (r : ℝ) * W) (hV : W * V = gateV (r : ℝ) * W)
    (hU0 : ∀ i j, 0 ≤ U i j) (hV0 : ∀ i j, 0 ≤ V i j)
    (hU1 : ∀ j, U 0 j + U 1 j + U 2 j = 1) (hV1 : ∀ j, V 0 j + V 1 j + V 2 j = 1) :
    2 * (r * r) ≤ 1 ∧
      ∃ x z P, Obelisk.Readings.Dynamics.MemoryCost.TurnModel 3 (r * r) (1 / 2) x z P := by
  have hrR : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr
  have hb := common_memory_bound (r : ℝ) (r : ℝ) hrR hrR W U V hW hU hV hU0 hV0 hU1 hV1
  have hr2 : (0 : ℝ) < (r : ℝ) ^ 2 := sq_pos_of_pos hrR
  have h2R : 2 * ((r : ℝ) * (r : ℝ)) ≤ 1 := by
    have h4 : 4 * (r : ℝ) ^ 2 ≤ (1 / (r : ℝ) ^ 2 + 1 / (r : ℝ) ^ 2) * (r : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hb hr2.le
    have hsimp : (1 / (r : ℝ) ^ 2 + 1 / (r : ℝ) ^ 2) * (r : ℝ) ^ 2 = 2 := by
      field_simp [hr2.ne']
      ring
    rw [hsimp] at h4
    nlinarith
  have h2Q : 2 * (r * r) ≤ 1 := by exact_mod_cast h2R
  have hrr0 : (0 : ℚ) ≤ r * r := mul_nonneg hr.le hr.le
  have h3Q : 3 * ((r * r) * (r * r)) ≤ 1 := by nlinarith
  exact ⟨h2Q, (Obelisk.Readings.Dynamics.MemoryCost.three_states_iff (r * r) hrr0).mpr h3Q⟩

end ObeliskV6.Analysis.Memory.CommonMemory
