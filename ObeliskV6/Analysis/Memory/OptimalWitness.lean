import Mathlib
import ObeliskV6.Analysis.Memory.GramHalf
import ObeliskV6.Analysis.Memory.DesignGap

/-!
# The exact distance of the witness table from every three-state model: the lower bound

Mathlib, over `ℝ`. Branch-gaps item 80, after BM-005 ("An exact robustness threshold for common
three-state memory", sections 3–5). The table is the one of `BoundaryMemory` with equal retentions
`a = b = s`: preparations `λ u_i`, gates `s S₀`, `s S₁`, probes `X, Z`. A competitor is any
admissible `BoundaryMemory.Model`: row-stochastic preparations `P`, nonnegative row-stochastic gates
`U, V` (stochastic, nothing about divisibility), responses in `[−1, 1]`; no stationarity, symmetry
or ideal relation is assumed.

**Proved.**
* `gq_expand`, `gram_stochastic`: **the stochastic Gram theorem in trace form.** With
  `G(S, T) = (tr ST − 1)/2 − (tr S − 1)(tr T − 1)/4`, for any two nonnegative row-stochastic `3 × 3`
  matrices the form `c ↦ c₁² G(U, U) + 2c₁c₂ G(U, V) + c₂² G(V, V)` has no lower bound `g |c|²` with
  `g > 1/2`. The trace form equals the quotient Gram matrix in the coordinates of `GramHalf`
  (weights `tr (Pᵢ T)/3` on the transpositions, twist `tw`), so this is `GramHalf.gram_half`.
* `det_bound`: for `0 ≤ r ≤ s/4` and contrasts within `r` of `sS₀`, `sS₁` entrywise,
  `−det (u C_A + v C_B) ≥ (s − 2r)² (u² + v²)` (`prod_far`, `prod_near`: products of two numbers
  near a common centre).
* `contrast_factor`, `q2_comb`: the normalised contrasts `C_g` of any model factor as `Φ B_g Y` through
  the matrix `B_g` of the gate on zero-sum rows, and `(tr X)²/4 − det X` at `X = u B_U + v B_V` is the
  trace-form Gram of `U, V` at `(u, v)`.
* `lower_bound`, `dist_ge`: **for `0 < s ≤ 1` and `λ > 0`, every model misses some entry by at least
  `λ r_s / 2`**, `r_s = (4s + 1 − √(4s² + 8s + 7))/6`, so `dist s s λ ≥ λ r_s / 2`. An error `ε`
  gives contrasts within `r = 2ε/λ`; the Gram form then dominates `(s − 2r)²/((1 + r)² + r²)`, which
  the stochastic Gram theorem caps at `1/2`, and `2(s − 2r)² ≤ (1 + r)² + r²` forces `r ≥ r_s`.
* `witness_lower`: at `s = 3/4`, `dist ≥ λ (8 − √61)/24`; at `λ = 1/2` that is `(8 − √61)/48`.
* `robust_three_quarters`: BM-004's robust corollary, now with the sharp constant: at
  `a = b = 3/4` no three-state model matches all 24 probabilities within `λ/375`.

Not built here: BM-005's matching construction (section 6, the equal-error model with `√3` and
`r_s`), which makes the bound an equality at `s = 3/4` for `0 < λ ≤ 1/2`.
-/

namespace ObeliskV6.Analysis.Memory.OptimalWitness

open ObeliskV6.Analysis.Memory.BoundaryMemory ObeliskV6.Analysis.Memory.GramHalf

noncomputable section

/-! ## 1. The stochastic Gram theorem in trace form -/


/-- `tr T`. -/
def tr1 (T : Fin 3 → Fin 3 → ℝ) : ℝ := T 0 0 + T 1 1 + T 2 2
/-- `tr (S T)`. -/
def tr2 (S T : Fin 3 → Fin 3 → ℝ) : ℝ := ∑ i, ∑ j, S i j * T j i

/-- The Gram form of two gates in trace form:
`G(S, T) = (tr ST − 1)/2 − (tr S − 1)(tr T − 1)/4`. -/
def gq (S T : Fin 3 → Fin 3 → ℝ) : ℝ := (tr2 S T - 1) / 2 - (tr1 S - 1) * (tr1 T - 1) / 4

/-- The barycentric weights `tr (Pᵢ T)/3` on the three transpositions. -/
def wt0 (T : Fin 3 → Fin 3 → ℝ) : ℝ := (T 0 0 + T 1 2 + T 2 1) / 3
def wt1 (T : Fin 3 → Fin 3 → ℝ) : ℝ := (T 0 2 + T 1 1 + T 2 0) / 3
def wt2 (T : Fin 3 → Fin 3 → ℝ) : ℝ := (T 0 1 + T 1 0 + T 2 2) / 3

/-- The twist, the antisymmetric part of the quotient block. -/
def tw (T : Fin 3 → Fin 3 → ℝ) : ℝ :=
  Real.sqrt 3 / 6 * (T 0 0 + 2 * T 0 1 - 2 * T 1 0 - T 1 1 + T 2 0 - T 2 1)

theorem gq_expand (S T : Fin 3 → Fin 3 → ℝ) (hS : ∀ i, ∑ j, S i j = 1) (hT : ∀ i, ∑ j, T i j = 1) :
    gq S T = px (wt0 S) (wt1 S) (wt2 S) * px (wt0 T) (wt1 T) (wt2 T) +
      py (wt0 S) (wt1 S) * py (wt0 T) (wt1 T) - tw S * tw T := by
  have hS0 := hS 0; have hS1 := hS 1; have hS2 := hS 2
  have hT0 := hT 0; have hT1 := hT 1; have hT2 := hT 2
  simp only [Fin.sum_univ_three] at hS0 hS1 hS2 hT0 hT1 hT2
  have e1 : S 0 2 = 1 - S 0 0 - S 0 1 := by linarith
  have e2 : S 1 2 = 1 - S 1 0 - S 1 1 := by linarith
  have e3 : S 2 2 = 1 - S 2 0 - S 2 1 := by linarith
  have e4 : T 0 2 = 1 - T 0 0 - T 0 1 := by linarith
  have e5 : T 1 2 = 1 - T 1 0 - T 1 1 := by linarith
  have e6 : T 2 2 = 1 - T 2 0 - T 2 1 := by linarith
  simp only [gq, tr1, tr2, Fin.sum_univ_three, px, py, wt0, wt1, wt2, tw, e1, e2, e3, e4, e5, e6]
  ring_nf
  rw [s3]
  ring

/-- Nonnegative rows summing to one. -/
def Stoch (T : Fin 3 → Fin 3 → ℝ) : Prop := (∀ i j, 0 ≤ T i j) ∧ ∀ i, ∑ j, T i j = 1

/-- **The stochastic Gram theorem**: for any two nonnegative row-stochastic `3 × 3` matrices, the
Gram form in trace form has no lower bound `g (c₁² + c₂²)` with `g > 1/2`; `λ_min (G) ≤ 1/2`. -/
theorem gram_stochastic (U V : Fin 3 → Fin 3 → ℝ) (hU : Stoch U) (hV : Stoch V) (g : ℝ)
    (hg : 1 / 2 < g) :
    ¬ ∀ c1 c2 : ℝ, g * (c1 ^ 2 + c2 ^ 2) ≤
      c1 ^ 2 * gq U U + 2 * c1 * c2 * gq U V + c2 ^ 2 * gq V V := by
  intro h
  have sum3 : ∀ T : Fin 3 → Fin 3 → ℝ, (∀ i, ∑ j, T i j = 1) → wt0 T + wt1 T + wt2 T = 1 := by
    intro T hT
    have h0 := hT 0; have h1 := hT 1; have h2 := hT 2
    simp only [Fin.sum_univ_three] at h0 h1 h2
    simp only [wt0, wt1, wt2]; linarith
  have nn : ∀ T : Fin 3 → Fin 3 → ℝ, (∀ i j, 0 ≤ T i j) → 0 ≤ wt0 T ∧ 0 ≤ wt1 T ∧ 0 ≤ wt2 T := by
    intro T hT
    refine ⟨?_, ?_, ?_⟩ <;> simp only [wt0, wt1, wt2] <;> have := hT 0 0 <;> have := hT 0 1 <;>
      have := hT 0 2 <;> have := hT 1 0 <;> have := hT 1 1 <;> have := hT 1 2 <;> have := hT 2 0 <;>
      have := hT 2 1 <;> have := hT 2 2 <;> positivity
  obtain ⟨a0, a1, a2⟩ := nn U hU.1
  obtain ⟨b0, b1, b2⟩ := nn V hV.1
  apply gram_half (wt0 U) (wt1 U) (wt2 U) (wt0 V) (wt1 V) (wt2 V) (tw U) (tw V) g a0 a1 a2
    (sum3 U hU.2) b0 b1 b2 (sum3 V hV.2) hg
  intro c1 c2
  have := h c1 c2
  rw [gq_expand U U hU.2 hU.2, gq_expand U V hU.2 hV.2, gq_expand V V hV.2 hV.2] at this
  linarith [this]


/-! ## 2. The determinant bound -/


/-- Two numbers within `h` of the same centre `X`: their product is at least `(|X| − h)²` when
`|X| ≥ h`. -/
theorem prod_far (a b X h : ℝ) (ha : |a - X| ≤ h) (hb : |b - X| ≤ h) (hX : h ≤ |X|) :
    (|X| - h) ^ 2 ≤ a * b := by
  rcases abs_le.1 ha with ⟨a1, a2⟩
  rcases abs_le.1 hb with ⟨b1, b2⟩
  rcases le_total 0 X with hx | hx
  · rw [abs_of_nonneg hx] at hX ⊢
    have : 0 ≤ X - h := by linarith
    nlinarith [mul_nonneg (show 0 ≤ a - (X - h) by linarith) (show 0 ≤ b - (X - h) by linarith)]
  · rw [abs_of_nonpos hx] at hX ⊢
    nlinarith [mul_nonneg (show 0 ≤ (X + h) - a by linarith) (show 0 ≤ (X + h) - b by linarith)]

/-- Their product is at least `X² − h²` when `|X| ≤ h`. -/
theorem prod_near (a b X h : ℝ) (ha : |a - X| ≤ h) (hb : |b - X| ≤ h) (hX : |X| ≤ h) :
    X ^ 2 - h ^ 2 ≤ a * b := by
  rcases abs_le.1 ha with ⟨a1, a2⟩
  rcases abs_le.1 hb with ⟨b1, b2⟩
  rcases abs_le.1 hX with ⟨x1, x2⟩
  have hh : 0 ≤ h := le_trans (abs_nonneg _) hX
  -- `2h (ab − X² + h²) = (X + h)(h + p)(h + q) + (h − X)(h − p)(h − q)`, `p = a − X`, `q = b − X`
  have key : 2 * h * (a * b - X ^ 2 + h ^ 2) =
      (X + h) * (h + (a - X)) * (h + (b - X)) + (h - X) * (h - (a - X)) * (h - (b - X)) := by ring
  have t1 : 0 ≤ (X + h) * (h + (a - X)) * (h + (b - X)) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have t2 : 0 ≤ (h - X) * (h - (a - X)) * (h - (b - X)) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  rcases hh.lt_or_eq with hpos | hzero
  · have : 0 ≤ 2 * h * (a * b - X ^ 2 + h ^ 2) := by rw [key]; linarith
    have := (mul_nonneg_iff_of_pos_left (by linarith : (0:ℝ) < 2 * h)).1 this
    linarith
  · subst hzero
    have : a = X := by linarith
    have : b = X := by linarith
    subst_vars; nlinarith

/-- **The determinant bound.** For `0 ≤ r ≤ s/4`, contrasts of the two gates within `r` of
`s S₀`, `s S₁` entrywise, and any `u, v`: `−det (u C_A + v C_B) ≥ (s − 2r)² (u² + v²)`. -/
theorem det_bound (s r u v : ℝ) (hs0 : 0 < s) (hr : 0 ≤ r) (hrs : 4 * r ≤ s)
    (A B : Fin 2 → Fin 2 → ℝ)
    (hA : |A 0 0 - s| ≤ r ∧ |A 0 1| ≤ r ∧ |A 1 0| ≤ r ∧ |A 1 1 + s| ≤ r)
    (hB : |B 0 0| ≤ r ∧ |B 0 1 - s| ≤ r ∧ |B 1 0 - s| ≤ r ∧ |B 1 1| ≤ r) :
    (s - 2 * r) ^ 2 * (u ^ 2 + v ^ 2) ≤
      -((u * A 0 0 + v * B 0 0) * (u * A 1 1 + v * B 1 1) -
        (u * A 0 1 + v * B 0 1) * (u * A 1 0 + v * B 1 0)) := by
  obtain ⟨a1, a2, a3, a4⟩ := hA
  obtain ⟨b1, b2, b3, b4⟩ := hB
  set h := r * (|u| + |v|) with hh
  -- the four entries of `N` and their centres
  have k1 : |(u * A 0 0 + v * B 0 0) - s * u| ≤ h := by
    have : (u * A 0 0 + v * B 0 0) - s * u = u * (A 0 0 - s) + v * B 0 0 := by ring
    rw [this]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, hh]
    nlinarith [abs_nonneg u, abs_nonneg v]
  have k2 : |-(u * A 1 1 + v * B 1 1) - s * u| ≤ h := by
    have : -(u * A 1 1 + v * B 1 1) - s * u = -(u * (A 1 1 + s) + v * B 1 1) := by ring
    rw [this, abs_neg]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, hh]
    nlinarith [abs_nonneg u, abs_nonneg v]
  have k3 : |(u * A 0 1 + v * B 0 1) - s * v| ≤ h := by
    have : (u * A 0 1 + v * B 0 1) - s * v = u * A 0 1 + v * (B 0 1 - s) := by ring
    rw [this]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, hh]
    nlinarith [abs_nonneg u, abs_nonneg v]
  have k4 : |(u * A 1 0 + v * B 1 0) - s * v| ≤ h := by
    have : (u * A 1 0 + v * B 1 0) - s * v = u * A 1 0 + v * (B 1 0 - s) := by ring
    rw [this]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, hh]
    nlinarith [abs_nonneg u, abs_nonneg v]
  have e : -((u * A 0 0 + v * B 0 0) * (u * A 1 1 + v * B 1 1) -
      (u * A 0 1 + v * B 0 1) * (u * A 1 0 + v * B 1 0)) =
      (u * A 0 0 + v * B 0 0) * (-(u * A 1 1 + v * B 1 1)) +
        (u * A 0 1 + v * B 0 1) * (u * A 1 0 + v * B 1 0) := by ring
  rw [e]
  have hs : 0 ≤ s := by linarith
  have hu : |s * u| = s * |u| := by rw [abs_mul, abs_of_nonneg hs]
  have hv : |s * v| = s * |v| := by rw [abs_mul, abs_of_nonneg hs]
  have uu : |u| ^ 2 = u ^ 2 := sq_abs u
  have vv : |v| ^ 2 = v ^ 2 := sq_abs v
  have au := abs_nonneg u; have av := abs_nonneg v
  have huv : |u| * |v| ≤ (u ^ 2 + v ^ 2) / 2 := by nlinarith [sq_nonneg (|u| - |v|)]
  have hL2 : (|u| + |v|) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (|u| - |v|)]
  have hsr : 0 ≤ s - r := by linarith
  have rsr : 0 ≤ r * (s - r) := mul_nonneg hr hsr
  rcases le_total h |s * u| with h1 | h1 <;> rcases le_total h |s * v| with h2 | h2
  · have p1 := prod_far _ _ _ _ k1 k2 h1
    have p2 := prod_far _ _ _ _ k3 k4 h2
    rw [hu] at p1; rw [hv] at p2
    have ex : (s * |u| - h) ^ 2 + (s * |v| - h) ^ 2 - (s - 2 * r) ^ 2 * (u ^ 2 + v ^ 2) =
        2 * (r * (s - r)) * (2 * (u ^ 2 + v ^ 2) - (|u| + |v|) ^ 2) := by
      rw [hh]; linear_combination s ^ 2 * uu + s ^ 2 * vv
    have : 0 ≤ 2 * (r * (s - r)) * (2 * (u ^ 2 + v ^ 2) - (|u| + |v|) ^ 2) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · have p1 := prod_far _ _ _ _ k1 k2 h1
    have p2 := prod_near _ _ _ _ k3 k4 h2
    rw [hu] at p1
    have hLu : (|u| + |v|) * |u| ≤ 3 / 2 * (u ^ 2 + v ^ 2) := by
      have : (|u| + |v|) * |u| = |u| ^ 2 + |u| * |v| := by ring
      rw [this, uu]; linarith [huv, sq_nonneg v]
    have ex : (s * |u| - h) ^ 2 + ((s * v) ^ 2 - h ^ 2) - (s - 2 * r) ^ 2 * (u ^ 2 + v ^ 2) =
        2 * r * ((s / 2 - 2 * r) * (u ^ 2 + v ^ 2) + s * (3 / 2 * (u ^ 2 + v ^ 2) - (|u| + |v|) * |u|)) := by
      rw [hh]; linear_combination s ^ 2 * uu
    have : 0 ≤ 2 * r * ((s / 2 - 2 * r) * (u ^ 2 + v ^ 2) + s * (3 / 2 * (u ^ 2 + v ^ 2) - (|u| + |v|) * |u|)) :=
      mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith) (by positivity))
        (mul_nonneg hs (by linarith)))
    linarith
  · have p1 := prod_near _ _ _ _ k1 k2 h1
    have p2 := prod_far _ _ _ _ k3 k4 h2
    rw [hv] at p2
    have hLv : (|u| + |v|) * |v| ≤ 3 / 2 * (u ^ 2 + v ^ 2) := by
      have : (|u| + |v|) * |v| = |v| ^ 2 + |u| * |v| := by ring
      rw [this, vv]; linarith [huv, sq_nonneg u]
    have ex : ((s * u) ^ 2 - h ^ 2) + (s * |v| - h) ^ 2 - (s - 2 * r) ^ 2 * (u ^ 2 + v ^ 2) =
        2 * r * ((s / 2 - 2 * r) * (u ^ 2 + v ^ 2) + s * (3 / 2 * (u ^ 2 + v ^ 2) - (|u| + |v|) * |v|)) := by
      rw [hh]; linear_combination s ^ 2 * vv
    have : 0 ≤ 2 * r * ((s / 2 - 2 * r) * (u ^ 2 + v ^ 2) + s * (3 / 2 * (u ^ 2 + v ^ 2) - (|u| + |v|) * |v|)) :=
      mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith) (by positivity))
        (mul_nonneg hs (by linarith)))
    linarith
  · rw [hu] at h1; rw [hv] at h2
    have hsum : s * (|u| + |v|) ≤ (2 * r) * (|u| + |v|) := by rw [hh] at h1 h2; linarith
    have hz : |u| + |v| = 0 := by
      by_contra hne
      have hp : 0 < |u| + |v| := lt_of_le_of_ne (by positivity) (Ne.symm hne)
      have := le_of_mul_le_mul_right hsum hp
      linarith
    have hu0 : u = 0 := abs_eq_zero.1 (by linarith)
    have hv0 : v = 0 := abs_eq_zero.1 (by linarith)
    subst hu0; subst hv0; simp



/-! ## 3. The contrasts factor through the quotient block -/


/-- A `2 × 2` matrix as a function, with its product and determinant written out. -/
def mul2 (X Y : Fin 2 → Fin 2 → ℝ) : Fin 2 → Fin 2 → ℝ := fun i j => X i 0 * Y 0 j + X i 1 * Y 1 j
def det2 (X : Fin 2 → Fin 2 → ℝ) : ℝ := X 0 0 * X 1 1 - X 0 1 * X 1 0

theorem det2_mul (X Y : Fin 2 → Fin 2 → ℝ) : det2 (mul2 X Y) = det2 X * det2 Y := by
  simp only [det2, mul2]; ring

/-- The matrix of `v ↦ vT` on zero-sum rows, in the basis `(1, −1, 0)`, `(0, 1, −1)`. -/
def blk (T : Fin 3 → Fin 3 → ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![T 0 0 - T 1 0, T 0 0 + T 0 1 - T 1 0 - T 1 1],
    ![T 1 0 - T 2 0, T 1 0 + T 1 1 - T 2 0 - T 2 1]]

/-- The preparation differences `F` (rows `+X − −X`, `+Z − −Z`) in the same basis. -/
def phi (M : Model) : Fin 2 → Fin 2 → ℝ :=
  ![![M.P 0 0 - M.P 1 0, M.P 0 0 + M.P 0 1 - M.P 1 0 - M.P 1 1],
    ![M.P 2 0 - M.P 3 0, M.P 2 0 + M.P 2 1 - M.P 3 0 - M.P 3 1]]

/-- The responses of the basis rows, divided by `2λ`. -/
def ymat (M : Model) (l : ℝ) : Fin 2 → Fin 2 → ℝ :=
  fun b c => (![![M.Q 0 c - M.Q 1 c], ![M.Q 1 c - M.Q 2 c]] b 0) / (2 * l)

/-- The `+` and `−` preparation of axis `i` (`X`, `Z`). -/
def pl : Fin 2 → Fin 4 := ![0, 2]
def mi : Fin 2 → Fin 4 := ![1, 3]

/-- The normalised contrast of gate `g`: `(p(+i) − p(−i))/λ` at probe `c`. -/
def contrast (M : Model) (l : ℝ) (g : Fin 3) : Fin 2 → Fin 2 → ℝ :=
  fun i c => (pred M (pl i) g c - pred M (mi i) g c) / l

theorem row3 (T : Fin 3 → Fin 3 → ℝ) (h : ∀ i, ∑ j, T i j = 1) (i : Fin 3) :
    T i 2 = 1 - T i 0 - T i 1 := by
  have := h i; simp only [Fin.sum_univ_three] at this; linarith

theorem row3P (M : Model) (h : ∀ i, ∑ j, M.P i j = 1) (i : Fin 4) :
    M.P i 2 = 1 - M.P i 0 - M.P i 1 := by
  have := h i; simp only [Fin.sum_univ_three] at this; linarith

/-- **The contrasts factor through the quotient block**: `C_g = Φ B_g Y`, `C_I = Φ Y`. -/
theorem contrast_factor (M : Model) (hM : Admissible M) (l : ℝ) (hl : l ≠ 0) (g : Fin 3) :
    contrast M l g = mul2 (phi M) (mul2 (if g = 0 then ![![1, 0], ![0, 1]] else blk (gate M g))
      (ymat M l)) := by
  obtain ⟨⟨-, hP⟩, ⟨-, hU⟩, ⟨-, hV⟩, -⟩ := hM
  funext i c
  have p0 := row3P M hP 0; have p1 := row3P M hP 1; have p2 := row3P M hP 2
  have p3 := row3P M hP 3
  fin_cases g
  · fin_cases i <;> fin_cases c <;>
      simp [contrast, pl, mi, pred, gate, mul2, phi, ymat, Fin.sum_univ_three, p0, p1, p2, p3] <;>
      field_simp <;> ring
  · have u0 := row3 _ hU 0; have u1 := row3 _ hU 1; have u2 := row3 _ hU 2
    fin_cases i <;> fin_cases c <;>
      simp [contrast, pl, mi, pred, gate, mul2, phi, ymat, blk, Fin.sum_univ_three, p0, p1, p2, p3, u0, u1,
        u2] <;> field_simp <;> ring
  · have v0 := row3 _ hV 0; have v1 := row3 _ hV 1; have v2 := row3 _ hV 2
    fin_cases i <;> fin_cases c <;>
      simp [contrast, pl, mi, pred, gate, mul2, phi, ymat, blk, Fin.sum_univ_three, p0, p1, p2, p3, v0, v1,
        v2] <;> field_simp <;> ring

theorem mul2_id (Y : Fin 2 → Fin 2 → ℝ) : mul2 ![![1, 0], ![0, 1]] Y = Y := by
  funext i j; fin_cases i <;> simp [mul2]

/-- The quadratic form `q(X) = (tr X)²/4 − det X`. -/
def q2 (X : Fin 2 → Fin 2 → ℝ) : ℝ := (X 0 0 + X 1 1) ^ 2 / 4 - det2 X

/-- `u B_U + v B_V`. -/
def comb (u v : ℝ) (X Y : Fin 2 → Fin 2 → ℝ) : Fin 2 → Fin 2 → ℝ := fun i j => u * X i j + v * Y i j

/-- **The block form is the trace form**: `q(u B_U + v B_V)` is the Gram form of `U, V` at `(u, v)`. -/
theorem q2_comb (U V : Fin 3 → Fin 3 → ℝ) (hU : ∀ i, ∑ j, U i j = 1) (hV : ∀ i, ∑ j, V i j = 1)
    (u v : ℝ) :
    q2 (comb u v (blk U) (blk V)) = u ^ 2 * gq U U + 2 * u * v * gq U V + v ^ 2 * gq V V := by
  have u0 := row3 _ hU 0; have u1 := row3 _ hU 1; have u2 := row3 _ hU 2
  have v0 := row3 _ hV 0; have v1 := row3 _ hV 1; have v2 := row3 _ hV 2
  simp only [q2, det2, comb, blk, gq, tr1, tr2, Fin.sum_univ_three, u0, u1, u2, v0, v1, v2]
  simp
  ring

/-- The smaller root `r_s = (4s + 1 − √(4s² + 8s + 7))/6` of `6r² − (8s + 2) r + 2s² − 1`. -/
def rs (s : ℝ) : ℝ := (4 * s + 1 - Real.sqrt (4 * s ^ 2 + 8 * s + 7)) / 6

theorem rs_le (s r : ℝ) (h : 2 * (s - 2 * r) ^ 2 ≤ (1 + r) ^ 2 + r ^ 2) : rs s ≤ r := by
  have hd : 0 ≤ 4 * s ^ 2 + 8 * s + 7 := by nlinarith [sq_nonneg (s + 1)]
  set d := Real.sqrt (4 * s ^ 2 + 8 * s + 7)
  have hd2 : d ^ 2 = 4 * s ^ 2 + 8 * s + 7 := Real.sq_sqrt hd
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  by_contra hlt
  push Not at hlt
  simp only [rs] at hlt
  -- `6 (r − r_s)(r − r_s') = 6r² − (8s + 2) r + 2s² − 1 ≤ 0`, and both factors are negative
  have h1 : r - (4 * s + 1 - d) / 6 < 0 := by linarith
  have h2 : r - (4 * s + 1 + d) / 6 < 0 := by linarith
  have : 0 < (r - (4 * s + 1 - d) / 6) * (r - (4 * s + 1 + d) / 6) := mul_pos_of_neg_of_neg h1 h2
  nlinarith

theorem rs_lt (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) : rs s < s / 4 := by
  simp only [rs]
  have : 5 * s / 2 + 1 < Real.sqrt (4 * s ^ 2 + 8 * s + 7) := by
    rw [show 5 * s / 2 + 1 = Real.sqrt ((5 * s / 2 + 1) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  linarith

/-- The contrasts of a model within `ε` of the table are within `2ε/λ` of `I, sS₀, sS₁`. -/
theorem contrast_close (s l e : ℝ) (hl : 0 < l) (M : Model)
    (h : ∀ i g c, |pred M i g c - target s s l i g c| ≤ e) (g : Fin 3) (i c : Fin 2) :
    |contrast M l g i c - Ltarget s s g i c| ≤ 2 * e / l := by
  have h1 := h (pl i) g c
  have h2 := h (mi i) g c
  have ht : target s s l (pl i) g c - target s s l (mi i) g c = l * Ltarget s s g i c := by
    fin_cases i <;> fin_cases g <;> fin_cases c <;>
      simp [pl, mi, target, u, Ltarget, Fin.sum_univ_two] <;> ring
  have e1 : contrast M l g i c - Ltarget s s g i c =
      ((pred M (pl i) g c - target s s l (pl i) g c) -
        (pred M (mi i) g c - target s s l (mi i) g c)) / l := by
    rw [contrast, eq_div_iff hl.ne', sub_mul, div_mul_cancel₀ _ hl.ne']; linarith
  rw [e1, abs_div, abs_of_pos hl, div_le_div_iff_of_pos_right hl]
  exact (abs_sub _ _).trans (by linarith)

/-- **BM-005's lower bound.** For `0 < s ≤ 1` and `λ > 0`, every common three-state model misses
some entry of the table of `I, sS₀, sS₁` by at least `λ r_s / 2`. -/
theorem lower_bound (s l : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (hl : 0 < l) (M : Model)
    (hM : Admissible M) : l * rs s / 2 ≤ err s s l M := by
  set e := err s s l M
  set r := 2 * e / l
  have he : 0 ≤ e := err_nonneg s s l M
  have hr : 0 ≤ r := by positivity
  by_contra hlt
  push Not at hlt
  have hrrs : r < rs s := by
    simp only [r]; rw [div_lt_iff₀ hl]; linarith
  have hr4 : 4 * r ≤ s := by linarith [rs_lt s hs hs1]
  have hall : ∀ i g c, |pred M i g c - target s s l i g c| ≤ e :=
    (ObeliskV6.Analysis.Memory.DesignGap.err_le_iff s s l e M).1 le_rfl
  have cl := contrast_close s l e hl M hall
  -- contrast bounds in the form `det_bound` reads
  have c0 := cl 0; have cA := cl 1; have cB := cl 2
  simp only [Ltarget] at c0 cA cB
  -- the identity contrast: `0 < det C_I ≤ (1 + r)² + r²`
  have hC := contrast_factor M hM l hl.ne'
  set C0 := contrast M l 0
  have d00 := c0 0 0; have d01 := c0 0 1; have d10 := c0 1 0; have d11 := c0 1 1
  simp at d00 d01 d10 d11
  rcases abs_le.1 d00 with ⟨x1, x2⟩; rcases abs_le.1 d11 with ⟨y1, y2⟩
  rcases abs_le.1 d01 with ⟨z1, z2⟩; rcases abs_le.1 d10 with ⟨w1, w2⟩
  have hr2 : r < 1 / 2 := by linarith
  have hdet0 : 0 < det2 C0 := by
    simp only [det2]
    nlinarith [mul_nonneg (show 0 ≤ C0 0 0 - (1 - r) by linarith) (show 0 ≤ C0 1 1 - (1 - r) by linarith),
      abs_mul_abs_self (C0 0 1), mul_le_mul (abs_le.2 ⟨z1, z2⟩) (abs_le.2 ⟨w1, w2⟩) (abs_nonneg _) hr,
      abs_mul (C0 0 1) (C0 1 0), le_abs_self (C0 0 1 * C0 1 0), neg_abs_le (C0 0 1 * C0 1 0)]
  have hdetD : det2 C0 ≤ (1 + r) ^ 2 + r ^ 2 := by
    simp only [det2]
    nlinarith [mul_nonneg (show 0 ≤ (1 + r) - C0 0 0 by linarith) (show 0 ≤ C0 1 1 - (1 - r) by linarith),
      mul_nonneg (show 0 ≤ (1 + r) - C0 1 1 by linarith) (show 0 ≤ C0 0 0 - (1 - r) by linarith),
      mul_le_mul (abs_le.2 ⟨z1, z2⟩) (abs_le.2 ⟨w1, w2⟩) (abs_nonneg _) hr,
      abs_mul (C0 0 1) (C0 1 0), neg_abs_le (C0 0 1 * C0 1 0)]
  -- the Gram form dominates `ρ = (s − 2r)² / D`
  obtain ⟨⟨hPn, hP⟩, ⟨hUn, hU⟩, ⟨hVn, hV⟩, -⟩ := hM
  set ρ := (s - 2 * r) ^ 2 / ((1 + r) ^ 2 + r ^ 2)
  have hD : 0 < (1 + r) ^ 2 + r ^ 2 := by positivity
  have dom : ∀ c1 c2 : ℝ, ρ * (c1 ^ 2 + c2 ^ 2) ≤
      c1 ^ 2 * gq M.U M.U + 2 * c1 * c2 * gq M.U M.V + c2 ^ 2 * gq M.V M.V := by
    intro c1 c2
    rw [← q2_comb M.U M.V hU hV c1 c2]
    set X := comb c1 c2 (blk M.U) (blk M.V)
    -- `det N = det Φ · det X · det Y` and `det C_I = det Φ · det Y`
    have hN : det2 (fun i j => c1 * contrast M l 1 i j + c2 * contrast M l 2 i j) =
        det2 X * det2 C0 := by
      have e1 : contrast M l 1 = mul2 (phi M) (mul2 (blk M.U) (ymat M l)) := hC 1
      have e2 : contrast M l 2 = mul2 (phi M) (mul2 (blk M.V) (ymat M l)) := hC 2
      have e0 : C0 = mul2 (phi M) (ymat M l) := by
        rw [show C0 = contrast M l 0 from rfl, hC 0]; simp only [↓reduceIte, mul2_id]
      have : (fun i j => c1 * contrast M l 1 i j + c2 * contrast M l 2 i j) =
          mul2 (phi M) (mul2 X (ymat M l)) := by
        funext i j; rw [e1, e2]; simp only [mul2, X, comb]; ring
      rw [this, e0, det2_mul, det2_mul, det2_mul]
      ring
    have hdb := det_bound s r c1 c2 hs hr hr4 (contrast M l 1) (contrast M l 2)
      ⟨by simpa using cA 0 0, by simpa using cA 0 1, by simpa using cA 1 0,
        by simpa [sub_neg_eq_add] using cA 1 1⟩
      ⟨by simpa using cB 0 0, by simpa using cB 0 1, by simpa using cB 1 0, by simpa using cB 1 1⟩
    have hN' : (s - 2 * r) ^ 2 * (c1 ^ 2 + c2 ^ 2) ≤ -(det2 X * det2 C0) := by
      rw [← hN]; simpa [det2] using hdb
    have hq : -det2 X ≤ q2 X := by simp only [q2]; nlinarith [sq_nonneg (X 0 0 + X 1 1)]
    have hX : (s - 2 * r) ^ 2 * (c1 ^ 2 + c2 ^ 2) / det2 C0 ≤ -det2 X := by
      rw [div_le_iff₀ hdet0]; linarith
    have hmono : ρ * (c1 ^ 2 + c2 ^ 2) ≤ (s - 2 * r) ^ 2 * (c1 ^ 2 + c2 ^ 2) / det2 C0 := by
      simp only [ρ]
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) hdet0 hdetD
    linarith
  have hρ : ρ ≤ 1 / 2 := by
    by_contra hρ; push Not at hρ
    exact gram_stochastic M.U M.V ⟨hUn, hU⟩ ⟨hVn, hV⟩ ρ hρ dom
  have : 2 * (s - 2 * r) ^ 2 ≤ (1 + r) ^ 2 + r ^ 2 := by
    simp only [ρ] at hρ; rw [div_le_iff₀ hD] at hρ; linarith
  linarith [rs_le s r this]

/-- **The distance of the table from every common three-state model is at least `λ r_s / 2`.** -/
theorem dist_ge (s l : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (hl : 0 < l) : l * rs s / 2 ≤ dist s s l :=
  le_csInf (nonempty s s l) (by rintro _ ⟨M, hM, rfl⟩; exact lower_bound s l hs hs1 hl M hM)

/-- At `s = 3/4`: `δ* (3/4, λ) ≥ λ (8 − √61)/24`. -/
theorem rs_three_quarters : rs (3 / 4) = (8 - Real.sqrt 61) / 12 := by
  simp only [rs]
  have : Real.sqrt (4 * (3 / 4) ^ 2 + 8 * (3 / 4) + 7) = Real.sqrt 61 / 2 := by
    rw [show (4 * (3 / 4 : ℝ) ^ 2 + 8 * (3 / 4) + 7) = 61 / 4 by norm_num, Real.sqrt_div' _ (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [this]; ring

theorem witness_lower (l : ℝ) (hl : 0 < l) : l * (8 - Real.sqrt 61) / 24 ≤ dist (3 / 4) (3 / 4) l := by
  have := dist_ge (3 / 4) l (by norm_num) (by norm_num) hl
  rw [rs_three_quarters] at this
  linarith


/-- **BM-004's robust corollary with the sharp constant.** -/
theorem robust_three_quarters (l : ℝ) (hl : 0 < l) (M : Model) (hM : Admissible M) :
    l / 375 < err (3 / 4) (3 / 4) l M := by
  have h := lower_bound (3 / 4) l (by norm_num) (by norm_num) hl M hM
  rw [rs_three_quarters] at h
  have : Real.sqrt 61 < 7.9 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  nlinarith

end

end ObeliskV6.Analysis.Memory.OptimalWitness
