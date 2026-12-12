import ObeliskV6.Analysis.Substrate.CliffordSignLaw

/-!
# The retention hierarchy of Clifford sign laws

Mathlib (`ObeliskV6.Analysis.Substrate`). CLASSICAL, on the finite sign laws of
`CliffordSignLaw`.

`RetentionFeasible d k p` asks for a sign law on `d` bits with every first moment equal to `p` and
every moment of degree above `k` equal to `0`. Its largest `p` is `p_{d,k}`.

The law is read on the binomial sign-sum grid `t = Σ_i sign s_i ∈ {-d, -d + 2, …, d}`:
`levelSum r x = Σ_{deg y = r} χ_y(x)` depends only on `t(x)` for `r ≤ 2` (`levelSum_one`,
`levelSum_two`: `t` and `(t² − d)/2`), it is invariant under permuting the bits
(`levelSum_perm`), and the total mass of a law on the level `deg s = w` is
`2^{-d} N_w (1 + p t_w + q (t_w² − d)/2)` with `q` the mean pair moment (`level_mass`).

**Proved.**
* `p_one`: `p_{d,1} = 1 / d` (`d ≥ 1`).
* `p_two`: `p_{d,2} = (a + b) / (d + a b)` whenever `a, b = a + 2` are nonnegative grid points
  with `a² ≤ d ≤ b²` and `b ≤ d`; attained by the density `F(t) = (t + a)(t + b) / (d + a b)` on
  the grid (`two_attained`), and no feasible law does better (`two_upper`).
* `p_top_sub_one`: `p_{d,d−1} = 1 − 1/d` (`d ≥ 1`): the fair-parity obstruction
  `Σ_i sign s_i ≤ (d − 1) + Π_i sign s_i` (`parity_bound`) and the law with mass `1/2` on the
  empty word and `1/(2d)` on each singleton.
* `p_top`: `p_{d,d} = 1`.
-/

namespace Obelisk.Substrate.CliffordSign

open scoped BigOperators

noncomputable section

/-! ## Degree -/

theorem degree_eq_sum {d : Nat} (a : Mask d) :
    degree a = ∑ i, if a i = true then 1 else 0 := by
  unfold degree
  rw [Finset.card_filter]

theorem degree_cons {d : Nat} (c : Bool) (a : Mask d) :
    degree (Fin.cons c a : Mask (d + 1)) = (if c then 1 else 0) + degree a := by
  rw [degree_eq_sum, degree_eq_sum, Fin.sum_univ_succ]
  simp

@[simp] theorem degree_zeroMask (d : Nat) : degree (zeroMask d) = 0 := by
  simp [degree, zeroMask]

theorem degree_le {d : Nat} (a : Mask d) : degree a ≤ d := by
  unfold degree
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem degree_eq_zero_iff {d : Nat} (a : Mask d) : degree a = 0 ↔ a = zeroMask d := by
  constructor
  · intro h
    unfold degree at h
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
    funext i
    simpa [zeroMask] using h (Finset.mem_univ i)
  · rintro rfl
    exact degree_zeroMask d

@[simp] theorem degree_singleton {d : Nat} (i : Fin d) : degree (singletonMask i) = 1 := by
  unfold degree
  rw [Finset.card_eq_one]
  exact ⟨i, by ext j; simp [singletonMask]⟩

theorem degree_eq_one_iff {d : Nat} (a : Mask d) :
    degree a = 1 ↔ ∃ i, a = singletonMask i := by
  constructor
  · intro h
    unfold degree at h
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
    refine ⟨i, funext fun j => ?_⟩
    have hj := congrArg (fun S => j ∈ S) hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hj
    by_cases hji : j = i
    · subst hji
      simp [singletonMask, hj]
    · have : a j ≠ true := fun h => hji (hj.mp h)
      simp [singletonMask, hji] at this ⊢
      exact this
  · rintro ⟨i, rfl⟩
    exact degree_singleton i

theorem higher_iff_degree {d : Nat} (a : Mask d) : Higher a ↔ 1 < degree a := by
  constructor
  · rintro ⟨h0, h1⟩
    by_contra h
    push Not at h
    interval_cases hd : degree a
    · exact h0 ((degree_eq_zero_iff a).mp hd)
    · obtain ⟨i, hi⟩ := (degree_eq_one_iff a).mp hd
      exact h1 i hi
  · intro h
    refine ⟨fun h0 => ?_, fun i hi => ?_⟩
    · rw [h0, degree_zeroMask] at h
      omega
    · rw [hi, degree_singleton] at h
      omega

@[simp] theorem degree_fullMask (d : Nat) : degree (fullMask d) = d := by
  simp [degree, fullMask]

theorem degree_eq_top_iff {d : Nat} (a : Mask d) : degree a = d ↔ a = fullMask d := by
  constructor
  · intro h
    unfold degree at h
    have h' : (Finset.univ.filter fun i => a i = true) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using h)
    funext i
    have := congrArg (fun S => i ∈ S) h'
    simpa [fullMask] using this
  · rintro rfl
    exact degree_fullMask d

/-! ## The sign sum -/

/-- The sign sum `t(x) = Σ_i sign x_i`, the coordinate of the binomial grid. -/
def signSum {d : Nat} (x : Mask d) : ℝ := ∑ i, sign (x i)

theorem signSum_eq {d : Nat} (x : Mask d) : signSum x = d - 2 * degree x := by
  unfold signSum
  rw [degree_eq_sum]
  push_cast
  rw [Finset.mul_sum]
  have h : ∀ i, sign (x i) = 1 - 2 * (if x i = true then (1 : ℝ) else 0) := by
    intro i
    cases x i <;> norm_num [sign]
  simp_rw [h, Finset.sum_sub_distrib]
  simp

theorem signSum_cons {d : Nat} (b : Bool) (x : Mask d) :
    signSum (Fin.cons b x : Mask (d + 1)) = sign b + signSum x := by
  unfold signSum
  rw [Fin.sum_univ_succ]
  simp

/-! ## Level sums -/

/-- `levelSum r x = Σ_{deg y = r} χ_y(x)`. -/
def levelSum {d : Nat} (r : Nat) (x : Mask d) : ℝ :=
  ∑ y, if degree y = r then chi y x else 0

theorem chi_cons_cons {d : Nat} (c b : Bool) (y x : Mask d) :
    chi (Fin.cons c y : Mask (d + 1)) (Fin.cons b x) = (if c then sign b else 1) * chi y x := by
  rw [chi_cons_right]
  simp

theorem levelSum_cons {d : Nat} (r : Nat) (b : Bool) (x : Mask d) :
    levelSum r (Fin.cons b x : Mask (d + 1)) =
      levelSum r x + (if r = 0 then 0 else sign b * levelSum (r - 1) x) := by
  classical
  unfold levelSum
  rw [sum_masks_succ]
  simp only [degree_cons, chi_cons_cons, Bool.false_eq_true, ↓reduceIte, zero_add, one_mul]
  congr 1
  split_ifs with hr
  · apply Finset.sum_eq_zero
    intro y _
    rw [ite_eq_right (by omega)]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : degree y = r - 1
    · rw [ite_eq_left (by omega), ite_eq_left hy]
    · rw [ite_eq_right (by omega), ite_eq_right hy, mul_zero]

theorem levelSum_nil (r : Nat) (x : Mask 0) :
    levelSum r x = if r = 0 then 1 else 0 := by
  classical
  unfold levelSum
  have h0 : ∀ y : Mask 0, degree y = 0 := fun y => by simp [degree]
  rw [Fintype.sum_unique, h0 _]
  by_cases hr : r = 0
  · subst hr
    simp [chi]
  · rw [ite_eq_right (Ne.symm hr), ite_eq_right hr]

theorem levelSum_zero {d : Nat} (x : Mask d) : levelSum 0 x = 1 := by
  induction d with
  | zero => simp [levelSum_nil]
  | succ d ih =>
    rw [← Fin.cons_self_tail x, levelSum_cons, ih]
    simp

/-- `Σ_{deg y = 1} χ_y = t`. -/
theorem levelSum_one {d : Nat} (x : Mask d) : levelSum 1 x = signSum x := by
  induction d with
  | zero => simp [levelSum_nil, signSum]
  | succ d ih =>
    rw [← Fin.cons_self_tail x, levelSum_cons, ih, signSum_cons, levelSum_zero]
    simp only [one_ne_zero, ↓reduceIte, mul_one]
    ring

theorem sign_mul_self (b : Bool) : sign b * sign b = 1 := by
  cases b <;> norm_num [sign]

/-- `Σ_{deg y = 2} χ_y = (t² − d) / 2`. -/
theorem levelSum_two {d : Nat} (x : Mask d) : levelSum 2 x = (signSum x ^ 2 - d) / 2 := by
  induction d with
  | zero => simp [levelSum_nil, signSum]
  | succ d ih =>
    rw [← Fin.cons_self_tail x, levelSum_cons, ih, signSum_cons]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.add_one_sub_one, levelSum_one]
    have := sign_mul_self (x 0)
    push_cast
    nlinarith

/-! ## The first and the top levels -/

theorem feasible_one_upper {d : Nat} (hd : 1 ≤ d) {p : ℝ} (h : RetentionFeasible d 1 p) :
    p ≤ 1 / d := by
  obtain ⟨μ, h1, hh⟩ := h
  have hb := (first_order_forgetting_iff (fun _ : Fin d => p)).mp
    ⟨μ, h1, fun a ha => hh a ((higher_iff_degree a).mp ha)⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ hd']
  nlinarith [le_abs_self p]

/-- **`p_{d,1} = 1 / d`.** -/
theorem p_one {d : Nat} (hd : 1 ≤ d) :
    IsGreatest {p | RetentionFeasible d 1 p} (1 / d) := by
  refine ⟨?_, fun p hp => feasible_one_upper hd hp⟩
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨μ, h1, hh⟩ := (first_order_forgetting_iff (fun _ : Fin d => (1 / d : ℝ))).mpr (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [abs_of_pos (by positivity)]
    field_simp
    rfl)
  exact ⟨μ, h1, fun a ha => hh a ((higher_iff_degree a).mpr ha)⟩

/-- The point law on the empty word. -/
def pointLaw (d : Nat) : Law d where
  mass s := if s = zeroMask d then 1 else 0
  nonneg s := by split_ifs <;> norm_num
  total := by simp

theorem pointLaw_moment {d : Nat} (a : Mask d) : moment (pointLaw d).mass a = 1 := by
  unfold moment pointLaw
  simp

/-- **`p_{d,d} = 1`.** -/
theorem p_top {d : Nat} (hd : 1 ≤ d) : IsGreatest {p | RetentionFeasible d d p} 1 := by
  refine ⟨⟨pointLaw d, fun i => pointLaw_moment _, fun a ha =>
    absurd (degree_le a) (by omega)⟩, ?_⟩
  rintro p ⟨μ, h1, -⟩
  rw [← h1 ⟨0, hd⟩]
  exact (μ.moment_bounds _).2

/-! ## One below the top: the fair-parity obstruction -/

theorem prod_sign_sq {d : Nat} (s : Mask d) :
    (∏ i, sign (s i)) * (∏ i, sign (s i)) = 1 := by
  rw [← Finset.prod_mul_distrib]
  simp [sign_mul_self]

theorem chi_fullMask {d : Nat} (s : Mask d) : chi (fullMask d) s = ∏ i, sign (s i) := by
  simp [chi, fullMask]

theorem signSum_le {d : Nat} (s : Mask d) : signSum s ≤ d := by
  unfold signSum
  calc (∑ i, sign (s i)) ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => sign_le_one _
    _ = d := by simp

/-- **The fair-parity obstruction**, pointwise: `Σ_i sign s_i ≤ (d − 1) + Π_i sign s_i`. -/
theorem parity_bound : ∀ {d : Nat} (s : Mask d), signSum s ≤ (d : ℝ) - 1 + ∏ i, sign (s i)
  | 0, s => by simp [signSum]
  | d + 1, s => by
    have ih := parity_bound (Fin.tail s)
    have hsq := prod_sign_sq (Fin.tail s)
    have hle := signSum_le (Fin.tail s)
    rw [← Fin.cons_self_tail s, signSum_cons, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    push_cast
    generalize (∏ i : Fin d, sign (Fin.tail s i)) = P at ih hsq ⊢
    cases s 0
    · simp only [sign_false, one_mul]
      linarith
    · simp only [sign_true, neg_one_mul]
      nlinarith

theorem sum_first_moments {d : Nat} (μ : Law d) :
    (∑ i, moment μ.mass (singletonMask i)) = ∑ s, signSum s * μ.mass s := by
  unfold moment signSum
  simp_rw [chi_single, Finset.sum_mul]
  exact Finset.sum_comm

theorem feasible_top_sub_one_upper {d : Nat} (hd : 1 ≤ d) {p : ℝ}
    (h : RetentionFeasible d (d - 1) p) : p ≤ 1 - 1 / d := by
  obtain ⟨μ, h1, hh⟩ := h
  have hfull : moment μ.mass (fullMask d) = 0 := hh _ (by rw [degree_fullMask]; omega)
  have hsum : (d : ℝ) * p = ∑ s, signSum s * μ.mass s := by
    rw [← sum_first_moments]
    simp [h1]
  have hbound : (∑ s, signSum s * μ.mass s) ≤ ∑ s, ((d : ℝ) - 1 + chi (fullMask d) s) * μ.mass s :=
    Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right
      (by rw [chi_fullMask]; exact parity_bound s) (μ.nonneg s)
  have hrhs : (∑ s, ((d : ℝ) - 1 + chi (fullMask d) s) * μ.mass s) = (d : ℝ) - 1 := by
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, μ.total]
    have : (∑ s, chi (fullMask d) s * μ.mass s) = 0 := hfull
    rw [this]
    ring
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have : (d : ℝ) * p ≤ d - 1 := by linarith
  rw [show (1 : ℝ) - 1 / d = (d - 1) / d by field_simp, le_div_iff₀ hd']
  linarith

/-- Mass `1/2` on the empty word and `1/(2d)` on each singleton. -/
def halfLaw (d : Nat) (hd : 1 ≤ d) : Law d where
  mass s := (1 / 2 : ℝ) * (if s = zeroMask d then 1 else 0) +
    (1 / (2 * d) : ℝ) * ∑ j, if s = singletonMask j then 1 else 0
  nonneg s := by
    have : (0 : ℝ) ≤ ∑ j : Fin d, if s = singletonMask j then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
    have : (0 : ℝ) ≤ if s = zeroMask d then 1 else 0 := by split_ifs <;> norm_num
    positivity
  total := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
    ring

theorem halfLaw_moment {d : Nat} (hd : 1 ≤ d) (a : Mask d) :
    moment (halfLaw d hd).mass a =
      1 / 2 + (1 / (2 * d)) * ∑ j, chi a (singletonMask j) := by
  unfold moment halfLaw
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · simp [mul_ite]
  · rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp [mul_ite]
    ring

theorem sum_chi_single_single {d : Nat} (i : Fin d) :
    (∑ j, chi (singletonMask i) (singletonMask j)) = (d : ℝ) - 2 := by
  simp_rw [chi_single]
  have h : ∀ j : Fin d, sign (singletonMask j i) = 1 - 2 * (if i = j then (1 : ℝ) else 0) := by
    intro j
    by_cases hij : i = j <;> simp [singletonMask, hij, sign] <;> norm_num
  simp_rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

theorem chi_full_single {d : Nat} (j : Fin d) : chi (fullMask d) (singletonMask j) = -1 := by
  rw [chi_fullMask, Finset.prod_eq_single j]
  · simp [singletonMask]
  · intro i _ hij
    simp [singletonMask, hij]
  · simp

/-- **`p_{d,d−1} = 1 − 1/d`.** -/
theorem p_top_sub_one {d : Nat} (hd : 1 ≤ d) :
    IsGreatest {p | RetentionFeasible d (d - 1) p} (1 - 1 / d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨⟨halfLaw d hd, fun i => ?_, fun a ha => ?_⟩, fun p hp =>
    feasible_top_sub_one_upper hd hp⟩
  · rw [halfLaw_moment, sum_chi_single_single]
    field_simp
    ring
  · have hfull : a = fullMask d := (degree_eq_top_iff a).mp (by have := degree_le a; omega)
    subst hfull
    rw [halfLaw_moment]
    simp_rw [chi_full_single]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg,
      mul_one]
    field_simp
    ring

/-! ## The second level -/

/-- The table of a law determined by its degree-`≤ 2` data. -/
def twoTable {d : Nat} (p q : ℝ) (y : Mask d) : ℝ :=
  if degree y = 0 then 1 else if degree y = 1 then p else if degree y = 2 then q else 0

theorem inverse_twoTable {d : Nat} (p q : ℝ) (s : Mask d) :
    inverse (twoTable p q) s =
      (scale d)⁻¹ * (1 + p * signSum s + q * ((signSum s ^ 2 - d) / 2)) := by
  unfold inverse
  congr 1
  rw [← levelSum_two, ← levelSum_one, ← levelSum_zero s]
  unfold levelSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  unfold twoTable
  rcases Nat.lt_or_ge (degree y) 3 with h | h
  · interval_cases hy : degree y <;> simp [mul_comm]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]
    simp

theorem even_mul_add_two_nonneg (n : ℤ) (h : Even n) : 0 ≤ n * (n + 2) := by
  obtain ⟨m, rfl⟩ := h
  rcases le_or_gt 0 m with hm | hm
  · nlinarith
  · have : m ≤ -1 := by omega
    nlinarith

/-- The grid condition: `a` and `b = a + 2` are adjacent nonnegative grid points with
`a² ≤ d ≤ b²`, `b ≤ d`. -/
structure Bracket (d a : Nat) : Prop where
  parity : a % 2 = d % 2
  lower : a * a ≤ d
  upper : d ≤ (a + 2) * (a + 2)
  le : a + 2 ≤ d

theorem grid_nonneg {d a : Nat} (hb : Bracket d a) (s : Mask d) :
    0 ≤ (signSum s + a) * (signSum s + (a + 2)) := by
  rw [signSum_eq]
  have hev : Even ((d : ℤ) - 2 * degree s + a) := by
    rw [Int.even_iff]
    have := hb.parity
    omega
  have h := even_mul_add_two_nonneg _ hev
  have : ((d : ℝ) - 2 * degree s + a) * ((d : ℝ) - 2 * degree s + a + 2) =
      ((((d : ℤ) - 2 * degree s + a) * ((d : ℤ) - 2 * degree s + a + 2) : ℤ) : ℝ) := by
    push_cast
    ring
  calc (0 : ℝ) ≤ ((((d : ℤ) - 2 * degree s + a) * ((d : ℤ) - 2 * degree s + a + 2) : ℤ) : ℝ) := by
        exact_mod_cast h
    _ = _ := by rw [← this]; ring

/-- The optimal second-level value `(a + b) / (d + a b)`, `b = a + 2`. -/
def pTwo (d a : Nat) : ℝ := ((a : ℝ) + (a + 2)) / (d + a * (a + 2))

/-- **Attainment**: the density `F(t) = (t + a)(t + b) / (d + a b)` on the grid. -/
theorem two_attained {d a : Nat} (hb : Bracket d a) : RetentionFeasible d 2 (pTwo d a) := by
  have hpos : (0 : ℝ) < d + a * (a + 2) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast (by have := hb.le; omega : 2 ≤ d)
    positivity
  obtain ⟨μ, hμ⟩ := (exists_law_iff (twoTable (d := d) (pTwo d a) (2 / (d + a * (a + 2))))).mpr
    ⟨by simp [twoTable], fun s => by
      rw [inverse_twoTable]
      have hg := grid_nonneg hb s
      have : 1 + pTwo d a * signSum s + 2 / (d + a * (a + 2)) * ((signSum s ^ 2 - d) / 2) =
          (signSum s + a) * (signSum s + (a + 2)) / (d + a * (a + 2)) := by
        unfold pTwo
        field_simp
        ring
      rw [this]
      have := scale_pos d
      positivity⟩
  refine ⟨μ, fun i => ?_, fun y hy => ?_⟩
  · rw [hμ]
    simp [twoTable]
  · rw [hμ]
    unfold twoTable
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-! ## Symmetrizing onto the grid -/

/-- Relabel the bits by `σ`. -/
def permMask {d : Nat} (σ : Equiv.Perm (Fin d)) : Mask d ≃ Mask d where
  toFun y := y ∘ σ
  invFun y := y ∘ σ.symm
  left_inv y := by funext i; simp
  right_inv y := by funext i; simp

theorem chi_perm {d : Nat} (σ : Equiv.Perm (Fin d)) (y x : Mask d) :
    chi (y ∘ σ) (x ∘ σ) = chi y x := by
  unfold chi
  exact Equiv.prod_comp σ (fun i => if y i = true then sign (x i) else 1)

theorem degree_perm {d : Nat} (σ : Equiv.Perm (Fin d)) (y : Mask d) :
    degree (y ∘ σ) = degree y := by
  rw [degree_eq_sum, degree_eq_sum]
  exact Equiv.sum_comp σ (fun i => if y i = true then 1 else 0)

theorem levelSum_perm {d : Nat} (w : Nat) (σ : Equiv.Perm (Fin d)) (x : Mask d) :
    levelSum w (x ∘ σ) = levelSum w x := by
  unfold levelSum
  symm
  apply Fintype.sum_equiv (permMask σ)
  intro y
  change _ = if degree (y ∘ σ) = w then chi (y ∘ σ) (x ∘ σ) else 0
  rw [degree_perm, chi_perm]

/-- Masks of equal degree differ by a relabelling of the bits. -/
theorem exists_perm_of_degree_eq {d : Nat} (a a' : Mask d) (h : degree a = degree a') :
    ∃ σ : Equiv.Perm (Fin d), a' = a ∘ σ := by
  classical
  have h1 : Fintype.card {i // a' i = true} = Fintype.card {i // a i = true} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact h.symm
  have h2 : Fintype.card {i // ¬ a' i = true} = Fintype.card {i // ¬ a i = true} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h1]
  let e1 := Fintype.equivOfCardEq h1
  let e2 := Fintype.equivOfCardEq h2
  refine ⟨Equiv.subtypeCongr e1 e2, funext fun i => ?_⟩
  by_cases hi : a' i = true
  · have hv : (Equiv.subtypeCongr e1 e2) i = (e1 ⟨i, hi⟩ : Fin d) := by
      simp [Equiv.subtypeCongr, Equiv.sumCompl, hi]
    rw [Function.comp_apply, hv, hi, (e1 ⟨i, hi⟩).2]
  · have hv : (Equiv.subtypeCongr e1 e2) i = (e2 ⟨i, hi⟩ : Fin d) := by
      simp [Equiv.subtypeCongr, Equiv.sumCompl, hi]
    rw [Function.comp_apply, hv]
    have := (e2 ⟨i, hi⟩).2
    simp only [Bool.not_eq_true] at hi this
    rw [hi, this]

theorem levelSum_degree_eq {d : Nat} (w : Nat) (a a' : Mask d) (h : degree a = degree a') :
    levelSum w a = levelSum w a' := by
  obtain ⟨σ, rfl⟩ := exists_perm_of_degree_eq a a' h
  rw [levelSum_perm]

/-- The number of masks on the level `deg = w`. -/
def levelCount (d w : Nat) : ℝ := ∑ s : Mask d, if degree s = w then 1 else 0

/-- The mask whose first `w` bits are negative. -/
def prefixMask (d w : Nat) : Mask d := fun i => decide (i.val < w)

theorem degree_prefixMask {d w : Nat} (h : w ≤ d) : degree (prefixMask d w) = w := by
  unfold degree prefixMask
  simp only [decide_eq_true_eq]
  rw [Fin.card_filter_val_lt]
  omega

theorem levelCount_pos {d w : Nat} (h : w ≤ d) : 0 < levelCount d w := by
  unfold levelCount
  apply lt_of_lt_of_le (b := if degree (prefixMask d w) = w then (1 : ℝ) else 0)
  · rw [ite_eq_left (degree_prefixMask h)]
    norm_num
  · exact Finset.single_le_sum (f := fun s : Mask d => if degree s = w then (1 : ℝ) else 0)
      (fun s _ => by split_ifs <;> norm_num) (Finset.mem_univ _)

theorem levelSum_zeroMask {d : Nat} (w : Nat) : levelSum w (zeroMask d) = levelCount d w := by
  unfold levelSum levelCount
  simp

/-- `Σ_{deg a = r} L_w(a) = Σ_{deg s = w} levelSum r s`. -/
theorem levelSum_swap {d : Nat} (r w : Nat) :
    (∑ a : Mask d, if degree a = r then levelSum w a else 0) =
      ∑ s : Mask d, if degree s = w then levelSum r s else 0 := by
  unfold levelSum
  calc (∑ a : Mask d, if degree a = r then ∑ y, (if degree y = w then chi y a else 0) else 0)
      = ∑ a : Mask d, ∑ y : Mask d,
          (if degree a = r then (if degree y = w then chi y a else 0) else 0) := by
        apply Finset.sum_congr rfl
        intro a _
        split_ifs <;> simp
    _ = ∑ y : Mask d, ∑ a : Mask d,
          (if degree a = r then (if degree y = w then chi y a else 0) else 0) := Finset.sum_comm
    _ = _ := by
        apply Finset.sum_congr rfl
        intro y _
        split_ifs with hy
        · exact Finset.sum_congr rfl fun a _ => by simp only [hy, ↓reduceIte, chi_symm y a]
        · simp

theorem signSum_zeroMask (d : Nat) : signSum (zeroMask d) = d := by
  rw [signSum_eq, degree_zeroMask]
  simp

/-- **The level mass.** For a law feasible at level two, the mass on `deg s = w` is
`2^{-d} N_w (1 + p t_w + q (t_w² − d)/2)`, `t_w = d − 2w`, `q` the mean pair moment. -/
theorem level_mass {d : Nat} (hd : 2 ≤ d) {p : ℝ} (μ : Law d)
    (h1 : ∀ i, moment μ.mass (singletonMask i) = p)
    (hh : ∀ a, 2 < degree a → moment μ.mass a = 0) :
    ∃ q : ℝ, ∀ w : Nat, scale d * (∑ s, if degree s = w then μ.mass s else 0) =
      levelCount d w * (1 + p * ((d : ℝ) - 2 * w) + q * ((((d : ℝ) - 2 * w) ^ 2 - d) / 2)) := by
  classical
  set m := moment μ.mass with hm
  set Q := ∑ a : Mask d, if degree a = 2 then m a else 0 with hQ
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hC : (d : ℝ) * d - d ≠ 0 := by nlinarith
  refine ⟨2 * Q / ((d : ℝ) * d - d), fun w => ?_⟩
  -- the mass on a level, in moments
  have hA : scale d * (∑ s, if degree s = w then μ.mass s else 0) =
      ∑ a, m a * levelSum w a := by
    have hmass : ∀ s, μ.mass s = (scale d)⁻¹ * ∑ a, chi a s * m a := fun s =>
      (inverse_moment μ.mass s).symm
    simp_rw [hmass, levelSum]
    rw [Finset.mul_sum]
    calc (∑ s : Mask d, scale d * (if degree s = w then (scale d)⁻¹ * ∑ a, chi a s * m a else 0))
        = ∑ s : Mask d, ∑ a : Mask d, (if degree s = w then chi a s * m a else 0) := by
          apply Finset.sum_congr rfl
          intro s _
          split_ifs
          · rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (scale_pos d)), one_mul]
          · simp
      _ = ∑ a : Mask d, ∑ s : Mask d, (if degree s = w then chi a s * m a else 0) :=
          Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          split_ifs
          · rw [chi_symm]
            ring
          · simp
  -- split by degree
  have hB : (∑ a, m a * levelSum w a) =
      levelSum w (zeroMask d) + p * (∑ a : Mask d, if degree a = 1 then levelSum w a else 0) +
        ∑ a : Mask d, if degree a = 2 then m a * levelSum w a else 0 := by
    rw [Finset.mul_sum]
    rw [show levelSum w (zeroMask d) =
      ∑ a : Mask d, if degree a = 0 then levelSum w a else 0 by
        rw [Finset.sum_eq_single (zeroMask d)]
        · simp
        · intro b _ hb
          rw [ite_eq_right (fun h => hb ((degree_eq_zero_iff b).mp h))]
        · simp]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rcases Nat.lt_or_ge (degree a) 3 with h | h
    · interval_cases hda : degree a
      · rw [(degree_eq_zero_iff a).mp hda, hm, μ.moment_zero]
        simp
      · obtain ⟨i, rfl⟩ := (degree_eq_one_iff a).mp hda
        have h1i := h1 i
        simp only [hm] at h1i ⊢
        rw [h1i]
        simp
      · simp
    · have hha := hh a (by omega)
      simp only [hm] at hha ⊢
      rw [hha]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      simp
  -- the pair part
  have hpre : degree (prefixMask d 2) = 2 := degree_prefixMask hd
  have hD : (∑ a : Mask d, if degree a = 2 then m a * levelSum w a else 0) =
      levelSum w (prefixMask d 2) * Q := by
    rw [hQ, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs with ha
    · rw [levelSum_degree_eq w a (prefixMask d 2) (by rw [ha, hpre])]
      ring
    · simp
  have hκ : levelSum w (prefixMask d 2) * ((d : ℝ) * d - d) / 2 =
      levelCount d w * ((((d : ℝ) - 2 * w) ^ 2 - d) / 2) := by
    have hsw := levelSum_swap (d := d) 2 w
    have hl : (∑ a : Mask d, if degree a = 2 then levelSum w a else 0) =
        levelSum w (prefixMask d 2) * levelCount d 2 := by
      unfold levelCount
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      split_ifs with ha
      · rw [levelSum_degree_eq w a (prefixMask d 2) (by rw [ha, hpre]), mul_one]
      · simp
    have hc2 : levelCount d 2 = ((d : ℝ) * d - d) / 2 := by
      rw [← levelSum_zeroMask, levelSum_two, signSum_zeroMask]
      ring
    have hr : (∑ s : Mask d, if degree s = w then levelSum 2 s else 0) =
        levelCount d w * ((((d : ℝ) - 2 * w) ^ 2 - d) / 2) := by
      unfold levelCount
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      split_ifs with hs
      · rw [levelSum_two, signSum_eq, hs, one_mul]
      · simp
    rw [hl, hc2, hr] at hsw
    rw [← hsw]
    ring
  have hE : (∑ a : Mask d, if degree a = 1 then levelSum w a else 0) =
      levelCount d w * ((d : ℝ) - 2 * w) := by
    rw [levelSum_swap]
    unfold levelCount
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    split_ifs with hs
    · rw [levelSum_one, signSum_eq, hs, one_mul]
    · simp
  rw [hA, hB, hD, hE, levelSum_zeroMask]
  have hK : levelSum w (prefixMask d 2) =
      levelCount d w * (((d : ℝ) - 2 * w) ^ 2 - d) / ((d : ℝ) * d - d) := by
    rw [eq_div_iff hC]
    linear_combination 2 * hκ
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hd1 : (d : ℝ) - 1 ≠ 0 := by intro h; linarith
  rw [hK]
  field_simp

/-- **The upper bound**: no law feasible at level two has first moments above
`(a + b) / (d + a b)`. -/
theorem two_upper {d a : Nat} (hb : Bracket d a) {p : ℝ} (h : RetentionFeasible d 2 p) :
    p ≤ pTwo d a := by
  obtain ⟨μ, h1, hh⟩ := h
  have hd2 : 2 ≤ d := by have := hb.le; omega
  obtain ⟨q, hq⟩ := level_mass hd2 μ h1 hh
  have hg : ∀ w : Nat, w ≤ d →
      0 ≤ 1 + p * ((d : ℝ) - 2 * w) + q * ((((d : ℝ) - 2 * w) ^ 2 - d) / 2) := by
    intro w hw
    have hsum : 0 ≤ ∑ s, (if degree s = w then μ.mass s else 0) :=
      Finset.sum_nonneg fun s _ => by
        split_ifs
        · exact μ.nonneg s
        · exact le_rfl
    have hM := mul_nonneg (scale_pos d).le hsum
    rw [hq w] at hM
    exact (mul_nonneg_iff_of_pos_left (levelCount_pos hw)).mp hM
  have hpar := hb.parity
  have hla := hg ((d + a) / 2) (by have := hb.le; omega)
  have hlb := hg ((d + a + 2) / 2) (by have := hb.le; omega)
  have ea : ((d : ℝ) - 2 * (((d + a) / 2 : Nat) : ℝ)) = -(a : ℝ) := by
    have : 2 * ((d + a) / 2) = d + a := by omega
    have : (2 : ℝ) * (((d + a) / 2 : Nat) : ℝ) = d + a := by exact_mod_cast this
    linarith
  have eb : ((d : ℝ) - 2 * (((d + a + 2) / 2 : Nat) : ℝ)) = -((a : ℝ) + 2) := by
    have : 2 * ((d + a + 2) / 2) = d + a + 2 := by omega
    have : (2 : ℝ) * (((d + a + 2) / 2 : Nat) : ℝ) = d + a + 2 := by exact_mod_cast this
    linarith
  rw [ea] at hla
  rw [eb] at hlb
  have hlo : ((a : ℝ) * a) ≤ d := by exact_mod_cast hb.lower
  have hup : (d : ℝ) ≤ ((a : ℝ) + 2) * (a + 2) := by exact_mod_cast hb.upper
  have hl1 : 0 ≤ (d : ℝ) - a * a := by linarith
  have hm1 : 0 ≤ ((a : ℝ) + 2) * (a + 2) - d := by linarith
  have key := add_nonneg (mul_nonneg hl1 hlb) (mul_nonneg hm1 hla)
  have hpos : (0 : ℝ) < d + a * (a + 2) := by positivity
  unfold pTwo
  rw [le_div_iff₀ hpos]
  nlinarith

/-- **`p_{d,2} = (a + b) / (d + a b)`.** -/
theorem p_two {d a : Nat} (hb : Bracket d a) :
    IsGreatest {p | RetentionFeasible d 2 p} (pTwo d a) :=
  ⟨two_attained hb, fun _ hp => two_upper hb hp⟩

end
end Obelisk.Substrate.CliffordSign
