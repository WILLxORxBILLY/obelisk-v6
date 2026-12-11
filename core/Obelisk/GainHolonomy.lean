import Obelisk.EndpointGains

/-!
# Gain holonomies are cycle sums

Lean core only, metric-free: rationals, products and integer exponents; no point of the geometry
is used. This generalises `Obelisk.EndpointGains` from the one `2 × 2` cross-ratio to every
monomial in the entries of a table.

**Setting.** A table `p i j` (`i < m` rows, `j < n` columns) of nonzero rationals is read through
unknown gains: row gains `u i` and column gains `x j`, all nonzero, so what is seen is
`u i · p i j · x j` (`gain`). An integer weighting `c i j` gives the monomial
`hol c p = ∏ᵢ ∏ⱼ (p i j)^(c i j)`.

**Theorems.**
* `hol_gain`: under gains the monomial is multiplied by `∏ᵢ (u i)^(rᵢ) · ∏ⱼ (x j)^(sⱼ)`, where
  `rᵢ` and `sⱼ` are the row and column sums of `c`.
* `gain_invariant_iff`: `hol c` is unchanged by every choice of gains exactly when every row sum
  and every column sum of `c` vanishes (`IsCycle`): when `c` is a cycle of the complete bipartite
  graph of rows and columns. A gain-invariant reading of a table is a holonomy round cycles.
* `cross_is_cycle`, `endpoint_is_hol`: `EndpointGains.endpointRatio` is the monomial of the cycle
  `[[1, −1], [−1, 1]]` (the one square), so `product_weight_cancels` is the case `m = n = 2`
  (`product_weight_cancels_recovered`).
-/

namespace Obelisk.GainHolonomy

/-- A product over `i < n`. -/
def prodN : Nat → (Nat → Rat) → Rat
  | 0, _ => 1
  | n + 1, f => prodN n f * f n

/-- An integer sum over `i < n`. -/
def sumI : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumI n f + f n

theorem prodN_mul (n : Nat) (f g : Nat → Rat) :
    prodN n (fun i => f i * g i) = prodN n f * prodN n g := by
  induction n with
  | zero => simp [prodN]
  | succ n ih => simp only [prodN, ih]; grind

theorem prodN_congr (n : Nat) (f g : Nat → Rat) (h : ∀ i, i < n → f i = g i) :
    prodN n f = prodN n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [prodN]; rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem prodN_one (n : Nat) : prodN n (fun _ => 1) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prodN, ih]

theorem prodN_comm (m n : Nat) (f : Nat → Nat → Rat) :
    prodN m (fun i => prodN n (fun j => f i j)) = prodN n (fun j => prodN m (fun i => f i j)) := by
  induction m with
  | zero => simp only [prodN]; exact (prodN_one n).symm
  | succ m ih =>
    simp only [prodN]
    rw [ih, ← prodN_mul]

theorem prodN_ne_zero (n : Nat) (f : Nat → Rat) (h : ∀ i, i < n → f i ≠ 0) : prodN n f ≠ 0 := by
  induction n with
  | zero => simp [prodN]
  | succ n ih =>
    simp only [prodN]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    intro h0
    rcases Rat.mul_eq_zero.mp h0 with e | e
    · exact h1 e
    · exact h2 e

theorem prodN_single (n i0 : Nat) (f : Nat → Rat) (hi0 : i0 < n) (h : ∀ i, i ≠ i0 → f i = 1) :
    prodN n f = f i0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [prodN]
    by_cases e : i0 = n
    · subst e
      rw [prodN_congr i0 f (fun _ => 1) (fun i hi => h i (by omega)), prodN_one]
      simp
    · rw [ih (by omega), h n (fun e' => e e'.symm)]
      simp

/-! ## Integer powers of rationals -/

theorem pow_mul_nat (a b : Rat) (k : Nat) : (a * b) ^ k = a ^ k * b ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, ih]; grind

theorem mul_zpow (a b : Rat) (k : Int) : (a * b) ^ k = a ^ k * b ^ k := by
  cases k with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, Lean.Grind.Field.zpow_natCast, Lean.Grind.Field.zpow_natCast,
      Lean.Grind.Field.zpow_natCast, pow_mul_nat]
  | negSucc k =>
    rw [Int.negSucc_eq, Lean.Grind.Field.zpow_neg, Lean.Grind.Field.zpow_neg,
      Lean.Grind.Field.zpow_neg]
    have e : ((k : Int) + 1) = ((k + 1 : Nat) : Int) := by simp
    rw [e, Lean.Grind.Field.zpow_natCast, Lean.Grind.Field.zpow_natCast,
      Lean.Grind.Field.zpow_natCast, pow_mul_nat, Rat.inv_mul_rev, Rat.mul_comm]

theorem one_zpow (k : Int) : (1 : Rat) ^ k = 1 := by
  have h := mul_zpow 1 1 k
  simp only [Rat.mul_one] at h
  have hne : (1 : Rat) ^ k ≠ 0 := by
    intro h0
    have := Lean.Grind.Field.zpow_add (a := (1 : Rat)) (by decide) k (-k)
    rw [Int.add_right_neg, h0, Rat.zero_mul] at this
    exact absurd this (by decide)
  have : (1 : Rat) ^ k * ((1 : Rat) ^ k)⁻¹ = (1 : Rat) ^ k * (1 : Rat) ^ k * ((1 : Rat) ^ k)⁻¹ := by
    rw [← h]
  rw [Rat.mul_inv_cancel _ hne, Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one] at this
  exact this.symm

theorem zpow_ne_zero (a : Rat) (ha : a ≠ 0) (k : Int) : a ^ k ≠ 0 := by
  intro h0
  have := Lean.Grind.Field.zpow_add ha k (-k)
  rw [Int.add_right_neg, h0, Rat.zero_mul] at this
  have h1 : a ^ (0 : Int) = 1 := by
    rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, Lean.Grind.Field.zpow_natCast]; simp
  rw [h1] at this
  exact absurd this (by decide)

theorem prodN_zpow (n : Nat) (a : Rat) (ha : a ≠ 0) (c : Nat → Int) :
    prodN n (fun j => a ^ c j) = a ^ sumI n c := by
  induction n with
  | zero =>
    simp only [prodN, sumI]
    rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, Lean.Grind.Field.zpow_natCast]; simp
  | succ n ih =>
    simp only [prodN, sumI]
    rw [ih, Lean.Grind.Field.zpow_add ha]

theorem two_zpow_eq_one (r : Int) (h : (2 : Rat) ^ r = 1) : r = 0 := by
  cases r with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, Lean.Grind.Field.zpow_natCast] at h
    have h' : ((2 ^ k : Nat) : Rat) = ((1 : Nat) : Rat) := by
      rw [Rat.natCast_pow]; simpa using h
    have h'' : 2 ^ k = 1 := by exact_mod_cast h'
    have : k = 0 := by
      rcases k with _ | k
      · rfl
      · rw [Nat.pow_succ] at h''; have := Nat.one_le_two_pow (n := k); omega
    simp [this]
  | negSucc k =>
    exfalso
    rw [Int.negSucc_eq, Lean.Grind.Field.zpow_neg] at h
    have e : ((k : Int) + 1) = ((k + 1 : Nat) : Int) := by simp
    rw [e, Lean.Grind.Field.zpow_natCast] at h
    have h2 : (2 : Rat) ^ (k + 1) = 1 := by
      have := congrArg (fun z : Rat => z⁻¹) h
      simp only [Rat.inv_inv] at this
      rw [this]; grind
    have h' : ((2 ^ (k + 1) : Nat) : Rat) = ((1 : Nat) : Rat) := by
      rw [Rat.natCast_pow]; simpa using h2
    have h'' : 2 ^ (k + 1) = 1 := by exact_mod_cast h'
    rw [Nat.pow_succ] at h''; have := Nat.one_le_two_pow (n := k); omega

/-! ## The monomial and the gains -/

/-- The monomial `∏ᵢ ∏ⱼ (p i j)^(c i j)`. -/
def hol (m n : Nat) (c : Nat → Nat → Int) (p : Nat → Nat → Rat) : Rat :=
  prodN m fun i => prodN n fun j => p i j ^ c i j

/-- The table read through row gains `u` and column gains `x`. -/
def gain (u x : Nat → Rat) (p : Nat → Nat → Rat) (i j : Nat) : Rat := u i * p i j * x j

/-- A cycle of the complete bipartite graph of rows and columns: every row sum and every column
sum vanishes. -/
def IsCycle (m n : Nat) (c : Nat → Nat → Int) : Prop :=
  (∀ i, i < m → sumI n (c i) = 0) ∧ (∀ j, j < n → sumI m (fun i => c i j) = 0)

/-- **The gain factor.** -/
theorem hol_gain (m n : Nat) (c : Nat → Nat → Int) (p : Nat → Nat → Rat) (u x : Nat → Rat)
    (hu : ∀ i, u i ≠ 0) (hx : ∀ j, x j ≠ 0) :
    hol m n c (gain u x p) =
      hol m n c p * prodN m (fun i => u i ^ sumI n (c i)) *
        prodN n (fun j => x j ^ sumI m (fun i => c i j)) := by
  unfold hol gain
  have step : ∀ i, prodN n (fun j => (u i * p i j * x j) ^ c i j) =
      prodN n (fun j => p i j ^ c i j) * u i ^ sumI n (c i) *
        prodN n (fun j => x j ^ c i j) := by
    intro i
    rw [← prodN_zpow n (u i) (hu i) (c i)]
    have : ∀ j, (u i * p i j * x j) ^ c i j = (u i ^ c i j * p i j ^ c i j) * x j ^ c i j := by
      intro j; rw [mul_zpow, mul_zpow]
    rw [prodN_congr n _ _ (fun j _ => this j), prodN_mul, prodN_mul]
    grind
  rw [prodN_congr m _ _ (fun i _ => step i), prodN_mul, prodN_mul, prodN_comm m n (fun i j => x j ^ c i j)]
  rw [prodN_congr n (fun j => prodN m fun i => x j ^ c i j)
    (fun j => x j ^ sumI m (fun i => c i j)) (fun j _ => prodN_zpow m (x j) (hx j) _)]

/-- **Gain-invariant monomials are exactly the cycles.** -/
theorem gain_invariant_iff (m n : Nat) (c : Nat → Nat → Int) (p : Nat → Nat → Rat)
    (hp : ∀ i j, p i j ≠ 0) :
    (∀ u x : Nat → Rat, (∀ i, u i ≠ 0) → (∀ j, x j ≠ 0) →
        hol m n c (gain u x p) = hol m n c p) ↔ IsCycle m n c := by
  have hH : hol m n c p ≠ 0 :=
    prodN_ne_zero m _ (fun i _ => prodN_ne_zero n _ (fun j _ => zpow_ne_zero _ (hp i j) _))
  constructor
  · intro h
    constructor
    · intro i0 hi0
      have e := h (fun i => if i = i0 then 2 else 1) (fun _ => 1)
        (fun i => by split <;> decide) (fun _ => by decide)
      rw [hol_gain m n c p _ _ (fun i => by split <;> decide) (fun _ => by decide)] at e
      rw [prodN_congr n _ (fun _ => 1) (fun j _ => one_zpow _), prodN_one, Rat.mul_one] at e
      rw [prodN_single m i0 _ hi0 (fun i hi => by simp only [hi, ↓reduceIte]; exact one_zpow _)] at e
      simp only [ite_true] at e
      apply two_zpow_eq_one
      have : hol m n c p * ((2 : Rat) ^ sumI n (c i0) - 1) = 0 := by grind
      rcases Rat.mul_eq_zero.mp this with z | z
      · exact absurd z hH
      · grind
    · intro j0 hj0
      have e := h (fun _ => 1) (fun j => if j = j0 then 2 else 1)
        (fun _ => by decide) (fun j => by split <;> decide)
      rw [hol_gain m n c p _ _ (fun _ => by decide) (fun j => by split <;> decide)] at e
      rw [prodN_congr m _ (fun _ => 1) (fun i _ => one_zpow _), prodN_one, Rat.mul_one] at e
      rw [prodN_single n j0 _ hj0 (fun j hj => by simp only [hj, ↓reduceIte]; exact one_zpow _)] at e
      simp only [ite_true] at e
      apply two_zpow_eq_one
      have : hol m n c p * ((2 : Rat) ^ sumI m (fun i => c i j0) - 1) = 0 := by grind
      rcases Rat.mul_eq_zero.mp this with z | z
      · exact absurd z hH
      · grind
  · intro ⟨hr, hc⟩ u x hu hx
    rw [hol_gain m n c p u x hu hx]
    rw [prodN_congr m _ (fun _ => 1) (fun i hi => by rw [hr i hi]; exact one_zpow' (u i)),
      prodN_congr n _ (fun _ => 1) (fun j hj => by rw [hc j hj]; exact one_zpow' (x j)),
      prodN_one, prodN_one, Rat.mul_one, Rat.mul_one]
where
  one_zpow' (a : Rat) : a ^ (0 : Int) = 1 := by
    rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, Lean.Grind.Field.zpow_natCast]; simp

/-! ## The endpoint cross-ratio is the one square -/

/-- The square cycle `[[1, −1], [−1, 1]]`. -/
def cross (i j : Nat) : Int := if i = j then 1 else -1

/-- The `2 × 2` table `[[a, b], [c, d]]`. -/
def tab (a b c d : Rat) (i j : Nat) : Rat :=
  if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

theorem cross_is_cycle : IsCycle 2 2 cross := by
  constructor
  · intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with h | h <;> subst h <;> decide
  · intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with h | h <;> subst h <;> decide

theorem endpoint_is_hol (a b c d : Rat) :
    endpointRatio a b c d = hol 2 2 cross (tab a b c d) := by
  have p1 : ∀ z : Rat, z ^ (1 : Int) = z := Lean.Grind.Field.zpow_one
  have m1 : ∀ z : Rat, z ^ (-1 : Int) = z⁻¹ := Lean.Grind.Field.zpow_neg_one
  simp only [hol, prodN, tab, cross]
  simp only [show (0 : Nat) = 1 ↔ False by decide, show (1 : Nat) = 0 ↔ False by decide,
    ↓reduceIte, p1, m1, endpointRatio, Rat.div_def, Rat.inv_mul_rev]
  grind

/-- `EndpointGains.product_weight_cancels`, from the general theorem. -/
theorem product_weight_cancels_recovered (u v x y a b c d : Rat)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    endpointRatio (u*a*x) (u*b*y) (v*c*x) (v*d*y) = endpointRatio a b c d := by
  rw [endpoint_is_hol, endpoint_is_hol]
  have hp : ∀ i j, tab a b c d i j ≠ 0 := by
    intro i j; unfold tab; split <;> split <;> assumption
  have := (gain_invariant_iff 2 2 cross (tab a b c d) hp).mpr cross_is_cycle
    (fun i => if i = 0 then u else v) (fun j => if j = 0 then x else y)
    (fun i => by split <;> assumption) (fun j => by split <;> assumption)
  rw [← this]
  unfold hol
  apply prodN_congr; intro i hi; apply prodN_congr; intro j hj
  congr 1
  rcases (show i = 0 ∨ i = 1 by omega) with h | h <;>
    rcases (show j = 0 ∨ j = 1 by omega) with h' | h' <;> subst h <;> subst h' <;> rfl

end Obelisk.GainHolonomy
