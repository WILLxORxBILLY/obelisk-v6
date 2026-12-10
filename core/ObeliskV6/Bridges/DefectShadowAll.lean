import ObeliskV6.Bridges.DefectShadow

/-!
# Join: the Kramers–Wannier defect's shadow is indivisible on every chain

Lean core only. Continues `Bridges.DefectShadow`, which proves the statements below on the chains
of `N = 3` and `N = 4` sites by finite checks; here they hold for every `N`. The defect matrix is
`ObeliskV6.Fusion.KramersWannier.D N`, `D(s', s) = (−1)^{Σ_j s'_j (s_j xor s_{j+1})}` (sites mod
`N`), and the stated choice is the same: the stochastic shadow of `V = 2^{−N/2} D` is `|V|²`.

**Proved, for every `N`.**
* `char_sum`: `Σ_{x < 2^N} (−1)^{Σ_j x_j w_j}` is `2^N` when every `w_j` is even and `0` otherwise.
* `DD_eq`: `D · D = 2^N (1 + η) T` (`N ≥ 1`): the entry `(s'', s)` is `2^N` exactly when `s''` is
  the shift `T s` or its complement `η T s`, and `0` otherwise. The exponent of `D(s'', s') D(s', s)`
  is `Σ_j s'_j w_j` with `w_j = s''_j + s''_{j−1} + s_j + s_{j+1}` (a cyclic reindexing,
  `rotate_sum`), and `w` is even everywhere exactly when `s'' xor T s` is constant round the cycle.
* `D_sq`, `shadow_uniform`, `shadow_stochastic_all`: every entry of `D` is `±1`, so the shadow of
  `V` is the uniform table.
* `shadowTwice_stochastic_all` (`N ≥ 1`): the shadow of `V²`, halved, sends `s` to `T s` and `η T s`
  with chance `½` each.
* `no_join_all`, `defect_shadow_indivisible` (`N ≥ 2`): no table at all joins the shadow of `V` to
  the shadow of `V²` (row `0`: column `0` reaches `0`, column `1` reaches `T 1 = 2^{N−1}` and its
  complement, neither `0`), so the process `1, |V|², ½|V²|²` is indivisible on every chain of at
  least two sites, and each of its tables is stochastic. On one site `T` is the identity and `η T s`
  covers the other state, so both shadows are uniform: the two-site chain is the smallest where the
  defect's memory shows.
-/

namespace ObeliskV6.Bridges.DefectShadowAll

open Obelisk Obelisk.Readings.CellPermanent Obelisk.Readings.Dynamics
open ObeliskV6.Fusion.KramersWannier ObeliskV6.Bridges.DefectShadow
open Obelisk.Readings.ProductChannel (sumTo_add_eq)

/-! ## Sums -/

/-- `Σ_{j < n} f j` over the integers. -/
def isum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => isum n f + f n

/-- `Σ_{j < n} f j` over the naturals. -/
def nsum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => nsum n f + f n

theorem foldl_isum (n : Nat) (f : Nat → Int) (c : Int) :
    (List.range n).foldl (fun acc j => acc + f j) c = c + isum n f := by
  induction n generalizing c with
  | zero => simp [isum]
  | succ n ih => rw [List.range_succ, List.foldl_append, ih]; simp [isum]; grind

theorem foldl_nsum (n : Nat) (f : Nat → Nat) (c : Nat) :
    (List.range n).foldl (fun acc j => acc + f j) c = c + nsum n f := by
  induction n generalizing c with
  | zero => simp [nsum]
  | succ n ih => rw [List.range_succ, List.foldl_append, ih]; simp [nsum]; omega

theorem isum_congr (n : Nat) (f g : Nat → Int) (h : ∀ j, j < n → f j = g j) :
    isum n f = isum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [isum]; rw [ih (fun j hj => h j (by omega)), h n (by omega)]

theorem nsum_congr (n : Nat) (f g : Nat → Nat) (h : ∀ j, j < n → f j = g j) :
    nsum n f = nsum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [nsum]; rw [ih (fun j hj => h j (by omega)), h n (by omega)]

theorem isum_add (a : Nat) (f : Nat → Int) :
    isum (a + a) f = isum a f + isum a (fun x => f (x + a)) := by
  have : ∀ b, isum (a + b) f = isum a f + isum b (fun x => f (x + a)) := by
    intro b
    induction b with
    | zero => simp [isum]
    | succ b ih =>
      rw [show a + (b + 1) = (a + b) + 1 by omega]
      simp only [isum]; rw [ih, show b + a = a + b by omega]; grind
  exact this a

theorem isum_mul (n : Nat) (c : Int) (f : Nat → Int) : isum n (fun x => c * f x) = c * isum n f := by
  induction n with
  | zero => simp [isum]
  | succ n ih => simp only [isum, ih]; grind

theorem nsum_add (n : Nat) (f g : Nat → Nat) :
    nsum n (fun j => f j + g j) = nsum n f + nsum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [nsum, ih]; omega

theorem nsum_shift (n : Nat) (g : Nat → Nat) : nsum (n + 1) g = g 0 + nsum n (fun j => g (j + 1)) := by
  induction n with
  | zero => simp [nsum]
  | succ n ih => rw [show n + 1 + 1 = (n + 1) + 1 by rfl]; simp only [nsum] at *; rw [ih]; omega

/-- **A cyclic sum is unchanged by rotation.** -/
theorem rotate_sum (N : Nat) (hN : 1 ≤ N) (g : Nat → Nat) :
    nsum N (fun j => g ((j + 1) % N)) = nsum N g := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  -- the last term wraps to `g 0`; the others are `g (j + 1)`
  simp only [nsum]
  rw [nsum_congr n _ (fun j => g (j + 1)) (fun j hj => by rw [Nat.mod_eq_of_lt (by omega)]),
    Nat.mod_self]
  have := nsum_shift n g
  simp only [nsum] at this; omega

/-! ## Signs -/

/-- `(−1)^e`. -/
def sgn (e : Nat) : Int := if e % 2 = 0 then 1 else -1

theorem sgn_add (a b : Nat) : sgn (a + b) = sgn a * sgn b := by
  unfold sgn
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> rcases Nat.mod_two_eq_zero_or_one b with h' | h' <;>
    simp [Nat.add_mod, h, h']

theorem sgn_mod (a : Nat) : sgn (a % 2) = sgn a := by unfold sgn; simp

theorem sgn_sq (a : Nat) : sgn a * sgn a = 1 := by unfold sgn; split <;> decide

theorem bit_le (s j : Nat) : bit s j ≤ 1 := by unfold bit; split <;> omega

/-- Bits of `x + 2^N` for `x < 2^N`. -/
theorem bit_add_pow (N x j : Nat) (hx : x < 2 ^ N) :
    bit (x + 2 ^ N) j = if j = N then 1 else bit x j := by
  unfold bit
  rw [Nat.add_comm]
  by_cases hj : j = N
  · subst hj; simp [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hx]
  · rcases Nat.lt_or_gt_of_ne hj with h | h
    · simp [Nat.testBit_two_pow_add_gt h, hj]
    · have : x.testBit j = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
        (Nat.pow_le_pow_right (by omega) (by omega)))
      have h2 : (2 ^ N + x).testBit j = false := by
        apply Nat.testBit_lt_two_pow
        have : 2 ^ N + x < 2 ^ (N + 1) := by rw [Nat.pow_succ]; omega
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      simp [this, h2, hj]

/-! ## The character sum -/

/-- **`Σ_{x < 2^N} (−1)^{Σ_j x_j w_j}`** is `2^N` if every `w_j` (`j < N`) is even, else `0`. -/
theorem char_sum (N : Nat) (w : Nat → Nat) :
    isum (2 ^ N) (fun x => sgn (nsum N (fun j => bit x j * w j))) =
      if (∀ j, j < N → w j % 2 = 0) then (2 ^ N : Int) else 0 := by
  induction N with
  | zero => simp [isum, nsum, sgn]
  | succ N ih =>
    rw [Nat.pow_succ, Nat.mul_two, isum_add]
    have e1 : ∀ x, x < 2 ^ N → sgn (nsum (N + 1) (fun j => bit x j * w j)) =
        sgn (nsum N (fun j => bit x j * w j)) := by
      intro x hx
      simp only [nsum]
      have : bit x N = 0 := by unfold bit; simp [Nat.testBit_lt_two_pow hx]
      rw [this]; simp
    have e2 : ∀ x, x < 2 ^ N → sgn (nsum (N + 1) (fun j => bit (x + 2 ^ N) j * w j)) =
        sgn (w N) * sgn (nsum N (fun j => bit x j * w j)) := by
      intro x hx
      simp only [nsum]
      rw [nsum_congr N _ (fun j => bit x j * w j) (fun j hj => by
        rw [bit_add_pow N x j hx]; simp [show j ≠ N by omega]), bit_add_pow N x N hx]
      simp only [ite_true, Nat.one_mul]; rw [sgn_add]; grind
    rw [isum_congr _ _ _ e1, isum_congr _ _ _ e2, isum_mul, ih]
    by_cases hw : w N % 2 = 0
    · have hs : sgn (w N) = 1 := by unfold sgn; simp [hw]
      rw [hs]
      by_cases hall : ∀ j, j < N → w j % 2 = 0
      · have : ∀ j, j < N + 1 → w j % 2 = 0 := fun j hj => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
          · exact hall j h
          · rw [h]; exact hw
        simp; rw [Int.pow_succ]; grind
      · have : ¬ ∀ j, j < N + 1 → w j % 2 = 0 := fun h => hall fun j hj => h j (by omega)
        simp [hall, this]
    · have hs : sgn (w N) = -1 := by unfold sgn; simp [hw]
      have : ¬ ∀ j, j < N + 1 → w j % 2 = 0 := fun h => hw (h N (by omega))
      rw [hs]; simp only [this, ite_false]; split <;> grind

/-! ## The defect squared -/

/-- `D` as a sign. -/
theorem D_sgn (N s' s : Nat) :
    D N s' s = sgn (nsum N (fun j => bit s' j * ((bit s j + bit s ((j + 1) % N)) % 2))) := by
  unfold D
  rw [foldl_nsum]; simp [sgn]

theorem D_sq (N s' s : Nat) : D N s' s * D N s' s = 1 := by
  rw [D_sgn]; exact sgn_sq _

/-- The exponent of `D(s'', s') D(s', s)` reindexed onto `s'`. -/
def wt (N s'' s : Nat) (j : Nat) : Nat :=
  bit s'' j + bit s'' ((j + N - 1) % N) + bit s j + bit s ((j + 1) % N)

/-- Two sums agree mod two when their terms do. -/
theorem nsum_mod2 (n : Nat) (f g : Nat → Nat) (h : ∀ j, j < n → f j % 2 = g j % 2) :
    nsum n f % 2 = nsum n g % 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [nsum]
    rw [Nat.add_mod, ih (fun j hj => h j (by omega)), h n (by omega), ← Nat.add_mod]

theorem DD_term (N : Nat) (hN : 1 ≤ N) (s'' s' s : Nat) :
    D N s'' s' * D N s' s = sgn (nsum N (fun j => bit s' j * wt N s'' s j)) := by
  rw [D_sgn, D_sgn, ← sgn_add, ← sgn_mod, ← sgn_mod (nsum N _)]
  congr 1
  -- the `s'_{j+1}` sum, rotated onto `s'_j`
  have rot : nsum N (fun j => bit s'' j * bit s' ((j + 1) % N)) =
      nsum N (fun k => bit s'' ((k + N - 1) % N) * bit s' k) := by
    rw [← rotate_sum N hN (fun k => bit s'' ((k + N - 1) % N) * bit s' k)]
    apply nsum_congr; intro j hj
    congr 2
    have : ((j + 1) % N + N - 1) % N = j := by
      by_cases h : j + 1 < N
      · rw [Nat.mod_eq_of_lt h, show j + 1 + N - 1 = j + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hj]
      · have : j + 1 = N := by omega
        rw [this, Nat.mod_self, show 0 + N - 1 = j by omega, Nat.mod_eq_of_lt hj]
    rw [this]
  have hA : nsum N (fun j => bit s'' j * ((bit s' j + bit s' ((j + 1) % N)) % 2)) % 2 =
      (nsum N (fun j => bit s'' j * bit s' j) +
        nsum N (fun k => bit s'' ((k + N - 1) % N) * bit s' k)) % 2 := by
    rw [← rot, ← nsum_add]
    apply nsum_mod2; intro j _
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]
  have hB : nsum N (fun j => bit s' j * ((bit s j + bit s ((j + 1) % N)) % 2)) % 2 =
      nsum N (fun j => bit s' j * (bit s j + bit s ((j + 1) % N))) % 2 := by
    apply nsum_mod2; intro j _
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [Nat.add_mod, hA, hB, ← Nat.add_mod, ← nsum_add, ← nsum_add]
  apply nsum_mod2; intro j _
  congr 1
  unfold wt; rw [Nat.mul_comm (bit s'' j), Nat.mul_comm (bit s'' _)]
  simp only [Nat.mul_add]; omega

/-- **`D · D`, entry by entry**: `2^N` when every `wt` is even, else `0`. -/
theorem DD_char (N : Nat) (hN : 1 ≤ N) (s'' s : Nat) :
    DD N s'' s = if (∀ j, j < N → wt N s'' s j % 2 = 0) then (2 ^ N : Int) else 0 := by
  unfold DD mul
  rw [foldl_isum, Int.zero_add, isum_congr _ _ _ (fun s' _ => DD_term N hN s'' s' s), char_sum]

/-! ## Which states the defect squared reaches -/

theorem bit_cases (s j : Nat) : bit s j = 0 ∨ bit s j = 1 := by unfold bit; split <;> simp

/-- Bits of a number written from its bits. -/
theorem bit_nsum (N : Nat) (b : Nat → Nat) (hb : ∀ j, b j ≤ 1) (k : Nat) :
    nsum N (fun j => b j * 2 ^ j) < 2 ^ N ∧
      bit (nsum N (fun j => b j * 2 ^ j)) k = if k < N then b k else 0 := by
  induction N with
  | zero => simp [nsum, bit]
  | succ N ih =>
    obtain ⟨hlt, hbit⟩ := ih
    simp only [nsum]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hb N) with h | h
    · rw [h, Nat.zero_mul, Nat.add_zero]
      refine ⟨Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)), ?_⟩
      rw [hbit]
      by_cases hk : k < N
      · simp [hk, show k < N + 1 by omega]
      · by_cases hk' : k = N
        · subst hk'; simp [h]
        · simp [hk, show ¬ k < N + 1 by omega]
    · rw [h, Nat.one_mul]
      refine ⟨by rw [Nat.pow_succ]; omega, ?_⟩
      rw [bit_add_pow N _ k hlt, hbit]
      by_cases hk : k = N
      · subst hk; simp [h]
      · by_cases hk' : k < N
        · simp [hk, hk', show k < N + 1 by omega]
        · simp [hk, hk', show ¬ k < N + 1 by omega]

/-- `T s`, the shift, has bit `j` equal to bit `j + 1 mod N` of `s`. -/
theorem shift_bits (N s : Nat) (k : Nat) :
    shiftState N s < 2 ^ N ∧ bit (shiftState N s) k = if k < N then bit s ((k + 1) % N) else 0 := by
  unfold shiftState
  rw [foldl_nsum, Nat.zero_add]
  exact bit_nsum N _ (fun j => bit_le _ _) k

/-- The complement `η x` of `x < 2^N`. -/
theorem comp_bits (N x : Nat) (hx : x < 2 ^ N) (k : Nat) :
    (2 ^ N - 1) ^^^ x < 2 ^ N ∧ bit ((2 ^ N - 1) ^^^ x) k = if k < N then 1 - bit x k else 0 := by
  refine ⟨Nat.xor_lt_two_pow (Nat.sub_lt (Nat.two_pow_pos N) (by omega)) hx, ?_⟩
  unfold bit
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  by_cases hk : k < N
  · cases h : x.testBit k <;> simp [hk]
  · have : x.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
      (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hk, this]

theorem eq_of_bits (N x y : Nat) (hx : x < 2 ^ N) (hy : y < 2 ^ N)
    (h : ∀ j, j < N → bit x j = bit y j) : x = y := by
  apply Nat.eq_of_testBit_eq; intro j
  by_cases hj : j < N
  · have := h j hj; unfold bit at this
    cases hx' : x.testBit j <;> cases hy' : y.testBit j <;> simp_all
  · have p : 2 ^ N ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx p), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy p)]

/-- **The defect squared reaches `T s` and `η T s` and nothing else.** -/
theorem wt_even_iff (N : Nat) (hN : 1 ≤ N) (s'' s : Nat) (hs'' : s'' < 2 ^ N) :
    (∀ j, j < N → wt N s'' s j % 2 = 0) ↔
      s'' = shiftState N s ∨ s'' = (2 ^ N - 1) ^^^ shiftState N s := by
  have ha := (shift_bits N s 0).1
  have abit : ∀ j, j < N → bit (shiftState N s) j = bit s ((j + 1) % N) := fun j hj => by
    rw [(shift_bits N s j).2]; simp [hj]
  have cbit : ∀ j, j < N → bit ((2 ^ N - 1) ^^^ shiftState N s) j = 1 - bit (shiftState N s) j :=
    fun j hj => by rw [(comp_bits N _ ha j).2]; simp [hj]
  have prev : ∀ j, j < N → ((j + N - 1) % N + 1) % N = j := by
    intro j hj
    by_cases h : j = 0
    · have e : (j + N - 1) % N = N - 1 := by
        rw [h, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [e, show N - 1 + 1 = N by omega, Nat.mod_self, h]
    · have e : (j + N - 1) % N = j - 1 := by
        rw [show j + N - 1 = (j - 1) + N by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [e, show j - 1 + 1 = j by omega, Nat.mod_eq_of_lt hj]
  have pmod : ∀ j, j < N → (j + N - 1) % N < N := fun j _ => Nat.mod_lt _ (by omega)
  -- `wt j ≡ u j + u (j − 1)` with `u k = s''_k + (T s)_k`
  have wt_u : ∀ j, j < N → wt N s'' s j % 2 =
      (bit s'' j + bit (shiftState N s) j + bit s'' ((j + N - 1) % N) +
        bit (shiftState N s) ((j + N - 1) % N)) % 2 := by
    intro j hj
    unfold wt
    rw [abit j hj, abit _ (pmod j hj), prev j hj]
    omega
  constructor
  · intro h
    -- `u` is constant round the cycle
    have hu : ∀ j, j < N → (bit s'' j + bit (shiftState N s) j) % 2 =
        (bit s'' 0 + bit (shiftState N s) 0) % 2 := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        have e := wt_u (j + 1) hj
        rw [h (j + 1) hj, show (j + 1 + N - 1) % N = j by
          rw [show j + 1 + N - 1 = j + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]] at e
        have := ih (by omega)
        omega
    rcases Nat.mod_two_eq_zero_or_one (bit s'' 0 + bit (shiftState N s) 0) with h0 | h0
    · left
      apply eq_of_bits N _ _ hs'' ha; intro j hj
      have := hu j hj; rw [h0] at this
      have := bit_le s'' j; have := bit_le (shiftState N s) j; omega
    · right
      apply eq_of_bits N _ _ hs'' (comp_bits N _ ha 0).1; intro j hj
      rw [cbit j hj]
      have := hu j hj; rw [h0] at this
      have := bit_le s'' j; have := bit_le (shiftState N s) j; omega
  · rintro (h | h) j hj <;> rw [wt_u j hj, h]
    · omega
    · rw [cbit j hj, cbit _ (pmod j hj)]
      have := bit_le (shiftState N s) j; have := bit_le (shiftState N s) ((j + N - 1) % N); omega

/-- **`D · D = 2^N (1 + η) T`** on every chain. -/
theorem DD_eq (N : Nat) (hN : 1 ≤ N) (s'' s : Nat) (hs'' : s'' < 2 ^ N) :
    DD N s'' s = if s'' = shiftState N s ∨ s'' = (2 ^ N - 1) ^^^ shiftState N s then (2 ^ N : Int)
      else 0 := by
  rw [DD_char N hN]
  by_cases h : ∀ j, j < N → wt N s'' s j % 2 = 0
  · have h' := (wt_even_iff N hN s'' s hs'').mp h
    simp only [eq_true h, eq_true h', ite_true]
  · have h' : ¬ (s'' = shiftState N s ∨ s'' = (2 ^ N - 1) ^^^ shiftState N s) :=
      fun h' => h ((wt_even_iff N hN s'' s hs'').mpr h')
    simp only [eq_false h, eq_false h', ite_false]

/-! ## The two shadows -/

private theorem pow_facts (N : Nat) :
    (0 : Rat) < 2 ^ N ∧ (2 : Rat) ^ N * ((2 : Rat) ^ N)⁻¹ = 1 ∧ 0 < ((2 : Rat) ^ N)⁻¹ := by
  have hp : (0 : Rat) < 2 ^ N := Rat.pow_pos (by decide)
  have hne : (2 : Rat) ^ N ≠ 0 := by intro h; rw [h] at hp; exact absurd hp (by decide)
  have i1 := Rat.mul_inv_cancel _ hne
  refine ⟨hp, i1, ?_⟩
  have h2 : 0 ≤ (2 : Rat) ^ N * (((2 : Rat) ^ N)⁻¹ * ((2 : Rat) ^ N)⁻¹) :=
    Rat.mul_nonneg (Rat.le_of_lt hp) (by
      rcases (Rat.le_total : (0:Rat) ≤ ((2 : Rat) ^ N)⁻¹ ∨ ((2 : Rat) ^ N)⁻¹ ≤ 0) with h | h
      · exact Rat.mul_nonneg h h
      · have := Rat.mul_nonneg (show 0 ≤ -((2 : Rat) ^ N)⁻¹ by grind)
          (show 0 ≤ -((2 : Rat) ^ N)⁻¹ by grind); grind)
  have h3 : (2 : Rat) ^ N * (((2 : Rat) ^ N)⁻¹ * ((2 : Rat) ^ N)⁻¹) = ((2 : Rat) ^ N)⁻¹ := by
    rw [← Rat.mul_assoc, i1]; grind
  have h4 : ((2 : Rat) ^ N)⁻¹ ≠ 0 := by intro h; rw [h] at i1; grind
  grind

theorem shadow_uniform (N i j : Nat) : shadow N i j = ((2 : Rat) ^ N)⁻¹ := by
  simp only [shadow, D_sq]; simp [Rat.div_def]

theorem shadow_stochastic_all (N : Nat) : Stochastic (2 ^ N) (shadow N) := by
  obtain ⟨_, i1, ip⟩ := pow_facts N
  refine ⟨fun i j _ _ => ?_, fun j _ => ?_⟩
  · rw [shadow_uniform]; exact Rat.le_of_lt ip
  · rw [sumTo_const _ _ ((2 : Rat) ^ N)⁻¹ (fun i _ => shadow_uniform N i j)]
    simp only [Rat.natCast_pow]; simpa using i1

theorem shadowTwice_eq (N : Nat) (hN : 1 ≤ N) (i j : Nat) (hi : i < 2 ^ N) :
    shadowTwice N i j =
      if i = shiftState N j ∨ i = (2 ^ N - 1) ^^^ shiftState N j then 1 / 2 else 0 := by
  obtain ⟨_, i1, _⟩ := pow_facts N
  unfold shadowTwice
  rw [DD_eq N hN i j hi]
  split
  · simp only [Rat.intCast_pow, Rat.div_def]
    have : ((2 : Int) : Rat) = 2 := rfl
    rw [this, i1]; grind
  · simp [Rat.div_def]

theorem shadowTwice_stochastic_all (N : Nat) (hN : 1 ≤ N) : Stochastic (2 ^ N) (shadowTwice N) := by
  refine ⟨fun i j hi _ => ?_, fun j _ => ?_⟩
  · rw [shadowTwice_eq N hN i j hi]; split <;> grind
  · have ha := (shift_bits N j 0).1
    have hc := (comp_bits N _ ha 0).1
    have hne : shiftState N j ≠ (2 ^ N - 1) ^^^ shiftState N j := by
      intro h
      have e := congrArg (fun x => bit x 0) h
      rw [(comp_bits N _ ha 0).2] at e
      simp only [show 0 < N by omega, ite_true] at e
      have := bit_le (shiftState N j) 0; omega
    rw [sumTo_congr _ _ (fun i => (if i = shiftState N j then (1 / 2 : Rat) else 0) +
        (if i = (2 ^ N - 1) ^^^ shiftState N j then 1 / 2 else 0)) (fun i hi => by
      rw [shadowTwice_eq N hN i j hi]
      by_cases h1 : i = shiftState N j
      · have h2 : ¬ i = (2 ^ N - 1) ^^^ shiftState N j := by rw [h1]; exact hne
        simp only [h1, true_or, ite_true]; grind
      · by_cases h2 : i = (2 ^ N - 1) ^^^ shiftState N j
        · simp only [h2, or_true, ite_true]; grind
        · simp only [h1, h2, or_false, ite_false]; grind)]
    rw [sumTo_add_eq, sumTo_single _ _ _ ha (fun i _ hi => by simp [hi]),
      sumTo_single _ _ _ hc (fun i _ hi => by simp [hi])]
    simp only [ite_true]; grind

/-- On two or more sites the two-step shadow has unequal columns at row `0`. -/
theorem shadowTwice_columns_differ_all (N : Nat) (hN : 2 ≤ N) :
    shadowTwice N 0 0 ≠ shadowTwice N 0 1 := by
  have h0 : 0 < 2 ^ N := Nat.two_pow_pos N
  rw [shadowTwice_eq N (by omega) 0 0 h0, shadowTwice_eq N (by omega) 0 1 h0]
  have ha := (shift_bits N 0 0).1
  have hz : shiftState N 0 = 0 := by
    apply eq_of_bits N _ _ ha h0; intro j hj
    rw [(shift_bits N 0 j).2]; simp [hj, bit]
  have ha1 := (shift_bits N 1 0).1
  -- `T 1` has bit `N − 1` set, its complement has bit `0` set: neither is `0`
  have t1 : shiftState N 1 ≠ 0 := by
    intro h
    have e := (shift_bits N 1 (N - 1)).2
    rw [h] at e
    have z : bit 0 (N - 1) = 0 := by unfold bit; simp
    have m : (N - 1 + 1) % N = 0 := by rw [show N - 1 + 1 = N by omega, Nat.mod_self]
    simp only [show N - 1 < N by omega, ↓reduceIte, m, z] at e
    have : bit 1 0 = 1 := by decide
    omega
  have c1 : (2 ^ N - 1) ^^^ shiftState N 1 ≠ 0 := by
    intro h
    have e := (comp_bits N _ ha1 0).2
    rw [h] at e
    have e2 := (shift_bits N 1 0).2
    simp only [show 0 < N by omega, ↓reduceIte, Nat.mod_eq_of_lt (show 1 < N by omega)] at e e2
    have z : bit 0 0 = 0 := by decide
    have o : bit 1 1 = 0 := by decide
    omega
  have hA : 0 = shiftState N 0 ∨ 0 = (2 ^ N - 1) ^^^ shiftState N 0 := Or.inl hz.symm
  have hB : ¬ (0 = shiftState N 1 ∨ 0 = (2 ^ N - 1) ^^^ shiftState N 1) := by
    rintro (h | h)
    · exact t1 h.symm
    · exact c1 h.symm
  simp only [hA, hB, ↓reduceIte]
  grind

/-- **No table at all joins the defect's shadow to the shadow of the defect twice**, on every chain
of at least two sites. -/
theorem no_join_all (N : Nat) (hN : 2 ≤ N) : ¬ ∃ K, Joins (2 ^ N) K (shadow N) (shadowTwice N) := by
  have h1 : 1 < 2 ^ N := Nat.one_lt_two_pow (by omega)
  exact no_join_of_columns (2 ^ N) _ _ 0 1 0 (by omega) h1 (by omega)
    (fun j _ => by rw [shadow_uniform, shadow_uniform]) (shadowTwice_columns_differ_all N hN)

/-- **The Kramers–Wannier defect's shadow process is indivisible on every chain of at least two
sites**, and every one of its tables is stochastic. -/
theorem defect_shadow_indivisible (N : Nat) (hN : 2 ≤ N) : Indivisible (2 ^ N) (shadowProcess N) := by
  intro h
  obtain ⟨K, _, hK⟩ := h 1 2 (by decide)
  exact no_join_all N hN ⟨K, hK⟩

end ObeliskV6.Bridges.DefectShadowAll
