import Mathlib

/-!
# Four directions and their supporting lines

This analysis uses the Euclidean response plane. A reverse cyclic matching of vertices to
supporting lines balances the two reflection tests. The product of the four matched gains
is bounded below by 9/16, and the product of the radii and inverse support heights by 4.
The hypotheses on angles are derived from a stochastic model in the subsequent modules.
-/

namespace ObeliskV6.Analysis.Memory.FourStateAngular
open Real Finset
open scoped Fin.CommRing

/-- Add the one-step upper bounds on a forward arc. -/
private lemma arc_le (f : ℤ → ℝ) (hf : ∀ i, f (i+1) - f i ≤ 5*Real.pi/9)
    (i j : ℤ) (h : i ≤ j) :
    f j - f i ≤ ((j : ℝ) - i) * (5*Real.pi/9) := by
  have aux (n : ℕ) : f (i + n) - f i ≤ (n : ℝ) * (5*Real.pi/9) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc, Nat.cast_succ, add_mul, one_mul]
      linarith only [ih, hf (i + n)]
  have a := aux (j-i).toNat
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr h), add_sub_cancel, ← Int.cast_natCast,
    Int.toNat_of_nonneg (sub_nonneg.mpr h), Int.cast_sub] at a
  exact a

/-- Advancing a cyclic matching once adds one full turn to its total error. -/
private lemma choose_turn (s : ℤ → ℝ)
    (step : ∀ k, s (k+1) = s k + 2*Real.pi) : ∃ k, |s k| ≤ Real.pi := by
  have affine (k : ℤ) : s k = s 0 + (k : ℝ) * (2*Real.pi) := by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [step, ih]
      push_cast
      ring
    | pred n ih =>
      have a := step (-(n : ℤ) - 1)
      rw [sub_add_cancel, ih] at a
      push_cast at a ⊢
      linarith only [a]
  let k := round (-s 0 / (2*Real.pi))
  have hpos : 0 < 2*Real.pi := by positivity
  have h : |-s 0 / (2*Real.pi) - (k : ℝ)| ≤ 1 / 2 := abs_sub_round _
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have hl' := (le_div_iff₀ hpos).mp (le_sub_iff_add_le.mp hl)
  have hu' := (div_le_iff₀ hpos).mp (sub_le_iff_le_add.mp hu)
  refine ⟨k, ?_⟩
  rw [affine, abs_le]
  constructor <;> linarith only [hl', hu']

/-- Match the two four-point angle lists in reverse cyclic order. The mean
error is in ±π/4. Two errors differ by at most four gap bounds minus 2π. -/
theorem matching (θ φ : ℤ → ℝ)
    (ht : ∀ i, θ (i+4) = θ i + 2*Real.pi)
    (hp : ∀ i, φ (i+4) = φ i + 2*Real.pi)
    (htg : ∀ i, θ (i+1) - θ i ≤ 5*Real.pi/9)
    (hpg : ∀ i, φ (i+1) - φ i ≤ 5*Real.pi/9) :
    ∃ k : ℤ, let e := fun i : Fin 4 => θ (i.val : ℤ) + φ (k - (i.val : ℤ)) - Real.pi/6
             |∑ i, e i| ≤ Real.pi ∧ ∀ i j, e i - e j ≤ 2*Real.pi/9 := by
  let s := fun k : ℤ =>
    ∑ i : Fin 4, (θ (i.val : ℤ) + φ (k - (i.val : ℤ)) - Real.pi/6)
  have step (k : ℤ) : s (k+1) = s k + 2*Real.pi := by
    have a := hp (k-3)
    rw [show k-3+4 = k+1 by ring] at a
    simp [s, Fin.sum_univ_four]
    rw [show k+1-2 = k-1 by ring, show k+1-3 = k-2 by ring]
    linarith only [a]
  obtain ⟨k, hk⟩ := choose_turn s step
  refine ⟨k, hk, ?_⟩
  intro i j
  dsimp
  let u : ℤ := i.val
  let v : ℤ := j.val
  change θ u + φ (k-u) - Real.pi/6 - (θ v + φ (k-v) - Real.pi/6) ≤ 2*Real.pi/9
  have hu : 0 ≤ u ∧ u < 4 := by unfold u; omega
  have hv : 0 ≤ v ∧ v < 4 := by unfold v; omega
  rcases le_total v u with h | h
  · have a := arc_le θ htg v u h
    have b := arc_le φ hpg (k-v) (k-u+4) (by omega)
    rw [hp] at b
    push_cast at b
    linarith only [a, b]
  · have a := arc_le θ htg v (u+4) (by omega)
    have b := arc_le φ hpg (k-v) (k-u) (by omega)
    rw [ht] at a
    push_cast at a b
    linarith only [a, b]


/-!
# Incidence bound for four vertices and their polar edges

The offsets on either side of each edge normal are signed and measured in radians.
The incidence equations and their total angle are hypotheses. The argument uses
three rounds of cosine averaging and does not require a regular polygon.
-/

private lemma cos_pair_average (a b : ℝ) :
    cos a * cos b ≤ cos ((a + b) / 2) ^ 2 := by
  have h := Real.cos_two_mul ((a + b) / 2)
  rw [show 2 * ((a + b) / 2) = a + b by ring] at h
  linarith [Real.cos_add a b, Real.cos_sub a b, Real.cos_le_one (a - b)]

private lemma four_cosines (z : Fin 4 → ℝ)
    (hz : ∀ i, 0 ≤ cos (z i)) (hsum : (∑ i, z i) = π) :
    (∏ i, cos (z i)) ≤ 1 / 4 := by
  let a := (z 0 + z 1) / 2
  let b := (z 2 + z 3) / 2
  have hab : a + b = π / 2 := by
    rw [Fin.sum_univ_four] at hsum
    dsimp [a, b]
    linarith
  have hcos : cos a * cos b = cos (a - b) / 2 := by
    have h := Real.cos_add a b
    rw [hab, Real.cos_pi_div_two] at h
    linarith [Real.cos_sub a b]
  calc
    (∏ i, cos (z i)) = (cos (z 0) * cos (z 1)) * (cos (z 2) * cos (z 3)) := by
      rw [Fin.prod_univ_four]
      ring
    _ ≤ cos a ^ 2 * cos b ^ 2 :=
      mul_le_mul (cos_pair_average _ _) (cos_pair_average _ _)
        (mul_nonneg (hz 2) (hz 3)) (sq_nonneg _)
    _ = (cos (a - b) / 2) ^ 2 := by rw [← mul_pow, hcos]
    _ ≤ 1 / 4 := by
      nlinarith [Real.sin_sq_add_cos_sq (a - b), sq_nonneg (sin (a - b))]

/-- Eight signed offsets in the principal semicircle with total angle 2π. -/
theorem eight_cosines (x y : Fin 4 → ℝ)
    (hx : ∀ i, |x i| ≤ π / 2) (hy : ∀ i, |y i| ≤ π / 2)
    (hsum : (∑ i, (x i + y i)) = 2 * π) :
    (∏ i, (cos (x i) * cos (y i))) ≤ 1 / 16 := by
  let z := fun i => (x i + y i) / 2
  have hz : ∀ i, 0 ≤ cos (z i) := by
    intro i
    apply Real.cos_nonneg_of_mem_Icc
    dsimp [z]
    constructor <;> linarith [(abs_le.mp (hx i)).1, (abs_le.mp (hx i)).2,
      (abs_le.mp (hy i)).1, (abs_le.mp (hy i)).2]
  have hzsum : (∑ i, z i) = π := by
    dsimp [z]
    rw [← Finset.sum_div, hsum]
    ring
  calc
    (∏ i, (cos (x i) * cos (y i))) ≤ ∏ i, cos (z i) ^ 2 := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact mul_nonneg (Real.cos_nonneg_of_mem_Icc (abs_le.mp (hx i)))
          (Real.cos_nonneg_of_mem_Icc (abs_le.mp (hy i)))
      · intro i _
        exact cos_pair_average _ _
    _ = (∏ i, cos (z i)) ^ 2 := by rw [Finset.prod_pow]
    _ ≤ (1 / 4 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Finset.prod_nonneg (fun i _ => hz i)) (four_cosines z hz hzsum) 2
    _ = 1 / 16 := by norm_num

/-- For an edge with polar radius pᵢ, its endpoints have radii rᵢ and r_{σ(i)}.
Only bijectivity of the successor map σ is used in this product bound. -/
theorem incidence_bound (r p x y : Fin 4 → ℝ) (σ : Equiv.Perm (Fin 4))
    (hr : ∀ i, 0 ≤ r i) (hp : ∀ i, 0 ≤ p i)
    (hx : ∀ i, |x i| ≤ π / 2) (hy : ∀ i, |y i| ≤ π / 2)
    (hsum : (∑ i, (x i + y i)) = 2 * π)
    (h₁ : ∀ i, r i * p i * cos (x i) = 1)
    (h₂ : ∀ i, r (σ i) * p i * cos (y i) = 1) :
    4 ≤ ∏ i, (r i * p i) := by
  have hid : (∏ i, (r i * p i)) ^ 2 * (∏ i, (cos (x i) * cos (y i))) = 1 := by
    calc
      _ = ∏ i, ((r i * p i * cos (x i)) * (r (σ i) * p i * cos (y i))) := by
        simp only [Finset.prod_mul_distrib, Equiv.prod_comp σ r]
        ring
      _ = 1 := by simp only [h₁, h₂, one_mul, Finset.prod_const_one]
  have hn : 0 ≤ ∏ i, (r i * p i) :=
    Finset.prod_nonneg (fun i _ => mul_nonneg (hr i) (hp i))
  have hb := mul_le_mul_of_nonneg_left (eight_cosines x y hx hy hsum)
    (sq_nonneg (∏ i, (r i * p i)))
  rw [hid] at hb
  nlinarith

/-! Four vertices versus four supporting lines. Angles are in radians.
The hypotheses on the four errors are the output of matching. -/
noncomputable def gain (x : ℝ) : ℝ := max (cos (x - π / 6)) (cos (x + π / 6))

theorem gain_neg (x : ℝ) : gain (-x) = gain x := by
  unfold gain
  rw [show -x - π / 6 = -(x + π / 6) by ring,
      show -x + π / 6 = -(x - π / 6) by ring, cos_neg, cos_neg, max_comm]

private theorem small_gain {x : ℝ} (h : |x| ≤ π / 3) : √3 / 2 ≤ gain x := by
  have aux {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ π / 3) : √3 / 2 ≤ gain y := by
    apply le_trans _ (le_max_left _ _)
    rw [← cos_pi_div_six, ← Real.cos_abs (y - π / 6)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
      (abs_le.mpr ⟨by linarith, by linarith⟩)
  rcases le_total 0 x with hx | hx
  · exact aux hx ((le_abs_self _).trans h)
  · rw [← gain_neg]
    exact aux (by linarith) (by rwa [abs_of_nonpos hx] at h)

private theorem quadratic_sum (e : Fin 4 → ℝ) (hs : |∑ i, e i| ≤ π)
    (hd : ∀ i j, e i - e j ≤ 2 * π / 9) (h : ∃ i, π / 3 < e i) :
    ∑ i, (e i - π / 6) ^ 2 / 2 < 7 / 16 := by
  let m := (∑ i, e i) / 4
  obtain ⟨j, hj⟩ := h
  have hlo : π / 6 ≤ m := by
    unfold m
    rw [Fin.sum_univ_four]
    fin_cases j <;> simp only [Fin.zero_eta, Fin.reduceFinMk] at hj <;>
      linarith [hd 0 1, hd 0 2, hd 0 3, hd 1 0, hd 1 2, hd 1 3, hd 2 0, hd 2 1,
        hd 2 3, hd 3 0, hd 3 1, hd 3 2]
  have hhi : m ≤ π / 4 := by unfold m; linarith [(abs_le.mp hs).2]
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image univ e univ_nonempty
  let b := e j + π / 9
  have hv : ∑ i, (e i - b)^2 ≤ 4 * (π / 9)^2 := by
    calc
      _ ≤ ∑ _i : Fin 4, (π / 9)^2 := by
        apply Finset.sum_le_sum
        intro i _
        have h₁ : -(π / 9) ≤ e i - b := by unfold b; linarith [hj i (mem_univ _)]
        have h₂ : e i - b ≤ π / 9 := by unfold b; linarith [hd i j]
        nlinarith
      _ = _ := by simp
  have hshift : (m - π / 6)^2 ≤ (π / 12)^2 := by nlinarith [Real.pi_pos]
  have hid : 2 * (∑ i, (e i - π / 6)^2 / 2) =
      (∑ i, (e i - b)^2) + 4 * (m - π / 6)^2 - 4 * (m - b)^2 := by
    simp only [m, Fin.sum_univ_four]
    ring
  have hp : π ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  linarith [sq_nonneg (m - b)]

private theorem product_lower (g u : Fin 4 → ℝ) (hn : ∀ i, 0 ≤ g i)
    (hu : ∀ i, 0 ≤ u i) (h1 : ∀ i, g i ≤ 1) (hh : ∀ i, 1 - u i ≤ g i)
    (s : Finset (Fin 4)) : 1 - ∑ i ∈ s, u i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have hs : 0 ≤ ∑ j ∈ s, u j := sum_nonneg fun j _ => hu j
    linarith [mul_le_mul_of_nonneg_left ih (hn i),
      mul_le_mul_of_nonneg_right (h1 i) hs, hh i]

private theorem outlier (e : Fin 4 → ℝ) (hs : |∑ i, e i| ≤ π)
    (hd : ∀ i j, e i - e j ≤ 2 * π / 9) (h : ∃ i, π / 3 < e i) :
    (∀ i, 0 ≤ gain (e i)) ∧ 9 / 16 < ∏ i, gain (e i) := by
  let u := fun i => (e i - π / 6)^2 / 2
  have hsum : ∑ i, u i < 7 / 16 := quadratic_sum e hs hd h
  have hu (i) : 0 ≤ u i := by unfold u; positivity
  have hh (i) : 1 - u i ≤ gain (e i) :=
    Real.one_sub_sq_div_two_le_cos.trans (le_max_left _ _)
  have hn (i) : 0 ≤ gain (e i) := by
    have : u i ≤ ∑ j, u j := single_le_sum (fun j _ => hu j) (mem_univ _)
    linarith [hh i]
  have h1 (i) : gain (e i) ≤ 1 := max_le (cos_le_one _) (cos_le_one _)
  exact ⟨hn, lt_of_lt_of_le (by linarith) (product_lower _ _ hn hu h1 hh univ)⟩

theorem angular_product (e : Fin 4 → ℝ) (hs : |∑ i, e i| ≤ π)
    (hd : ∀ i j, e i - e j ≤ 2 * π / 9) :
    (∀ i, 0 ≤ gain (e i)) ∧ 9 / 16 ≤ ∏ i, gain (e i) := by
  by_cases h : ∀ i, |e i| ≤ π / 3
  · have hp : 0 ≤ √3 / 2 := by positivity
    refine ⟨fun i => hp.trans (small_gain (h i)), ?_⟩
    calc
      (9:ℝ) / 16 = ∏ _i : Fin 4, √3 / 2 := by
        rw [prod_const, card_univ, Fintype.card_fin, show (4:ℕ) = 2*2 by decide, pow_mul,
          div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
        norm_num
      _ ≤ _ := prod_le_prod₀ (fun _ _ => hp) (fun i _ => small_gain (h i))
  push Not at h
  obtain ⟨i, hi⟩ := h
  rcases lt_abs.mp hi with hpos | hneg
  · obtain ⟨hn, hp⟩ := outlier e hs hd ⟨i,hpos⟩
    exact ⟨hn, hp.le⟩
  · have hs' : |∑ j, -e j| ≤ π := by simpa [sum_neg_distrib] using hs
    obtain ⟨hn,hp⟩ := outlier (fun j => -e j) hs'
      (fun i j => by linarith [hd j i]) ⟨i, by linarith⟩
    simp only [gain_neg] at hn hp
    exact ⟨hn,hp.le⟩

/-- Multiply the four matched gate tests. The weights are the products of
the vertex radii and their matched polar radii. -/
theorem matched_bound {a : ℝ} (ha : 0 ≤ a) (w e : Fin 4 → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hprod : 4 ≤ ∏ i, w i)
    (hs : |∑ i, e i| ≤ π) (hd : ∀ i j, e i - e j ≤ 2 * π / 9)
    (htest : ∀ i, a * w i * gain (e i) ≤ 1) : 3 * a ^ 2 ≤ 2 := by
  obtain ⟨hn,hg⟩ := angular_product e hs hd
  have hmul : ∏ i, a * w i * gain (e i) ≤ ∏ _i : Fin 4, (1:ℝ) :=
    prod_le_prod₀ (fun i _ => mul_nonneg (mul_nonneg ha (hw i)) (hn i)) (fun i _ => htest i)
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_const_one] at hmul
  have hp := mul_le_mul hprod hg (by norm_num) (by linarith)
  have hlast : 9 * a ^ 4 ≤ 4 := by
    linarith [mul_le_mul_of_nonneg_left hp (pow_nonneg ha 4)]
  nlinarith [sq_nonneg (3 * a^2 - 2)]

/-- The sharp upper bound for polar-coordinate data. θ, φ are lifts of the
vertex and normal angles. The two incidence offsets at each edge are x, y.
All gate and gap inequalities are explicit hypotheses. -/
theorem angular_bound {a : ℝ} (ha : 0 ≤ a)
    (θ φ : ℤ → ℝ) (r p x y : Fin 4 → ℝ) (σ : Equiv.Perm (Fin 4))
    (ht : ∀ i, θ (i+4) = θ i + 2*π) (hp : ∀ i, φ (i+4) = φ i + 2*π)
    (hθ : ∀ i, θ (i+1) - θ i ≤ 5*π/9) (hφ : ∀ i, φ (i+1) - φ i ≤ 5*π/9)
    (hr : ∀ i, 0 ≤ r i) (hp₀ : ∀ i, 0 ≤ p i)
    (hx : ∀ i, |x i| ≤ π / 2) (hy : ∀ i, |y i| ≤ π / 2)
    (hsum : (∑ i, (x i + y i)) = 2 * π)
    (h₁ : ∀ i, r i * p i * cos (x i) = 1)
    (h₂ : ∀ i, r (σ i) * p i * cos (y i) = 1)
    (tests : ∀ (i : Fin 4) (j : ℤ),
      let s := θ (i.val : ℤ) + φ j
      let b := a * (r i * p (j : Fin 4))
      b * cos s ≤ 1 ∧ b * cos (s - π/3) ≤ 1) :
    3 * a^2 ≤ 2 := by
  obtain ⟨k, hs, hd⟩ := matching θ φ ht hp hθ hφ
  let τ := Equiv.subLeft (k : Fin 4)
  have hpw : 4 ≤ ∏ i, (r i * p (τ i)) := by
    have hh := incidence_bound r p x y σ hr hp₀ hx hy hsum h₁ h₂
    rw [prod_mul_distrib, Equiv.prod_comp τ p, ← prod_mul_distrib]
    exact hh
  refine matched_bound ha (fun i => r i * p (τ i))
    (fun i => θ (i.val : ℤ) + φ (k - (i.val : ℤ)) - π/6)
    (fun i => mul_nonneg (hr i) (hp₀ _)) hpw hs hd ?_
  intro i
  have t := tests i (k - (i.val : ℤ))
  have heq : ((k - (i.val : ℤ) : ℤ) : Fin 4) = τ i := by
    rw [Int.cast_sub, Int.cast_natCast]
    have hii : (i.val : Fin 4) = i := by fin_cases i <;> rfl
    rw [hii]
    rfl
  dsimp only at t
  rw [heq] at t
  unfold gain
  rw [sub_add_cancel, show θ (i.val : ℤ) + φ (k - (i.val : ℤ)) - π/6 - π/6 =
       θ (i.val : ℤ) + φ (k - (i.val : ℤ)) - π/3 by ring]
  rcases le_total (cos (θ (i.val : ℤ) + φ (k - (i.val : ℤ)) - π/3))
      (cos (θ (i.val : ℤ) + φ (k - (i.val : ℤ)))) with hle | hle
  · rw [max_eq_right hle]; exact t.1
  · rw [max_eq_left hle]; exact t.2

end ObeliskV6.Analysis.Memory.FourStateAngular
