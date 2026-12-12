import ObeliskV6.Bridges.KramersWannierSeams

/-!
# Join: the Kramers–Wannier defect carries a seam flip to a seam-parity flip on every chain

Lean core only. Choice-free extension of `Bridges.KramersWannierSeams`, which proves
`X_j D = D Z_j Z_{j+1}` on the periodic chains of 3 and 4 sites by `decide`. Here it is proved for
every number of sites `N`, with the same matrices (`Fusion.KramersWannier.D`,
`KramersWannierSeams.Xop`, `KramersWannierSeams.ZZop`).

* `D_flip`: flipping bit `j` of the left state multiplies `D(s', s)` by the adjacent-pair parity sign
  `(−1)^{s_j ⊕ s_{j+1}}` of the right state. This is the whole content: the exponent
  `Σ_i s'_i (s_i ⊕ s_{i+1})` moves by exactly the `j`-th term.
* `Xop_mul`, `mul_ZZop`: the two matrix products, entry by entry, on the `2^N` states.
* `intertwine_all`: `X_j D = D Z_j Z_{j+1}` for every `N` and every site `j < N`, in the form of
  `intertwine_three` and `intertwine_four` (`allEq (2^N) …`). `three_four_recovered`: those two are
  instances.
-/

namespace ObeliskV6.Bridges.KramersWannierSeamsN

open ObeliskV6.Fusion.KramersWannier
open ObeliskV6.Bridges.KramersWannierSeams

/-- `Nat` sums over `range N` as left folds. -/
def sumN (N : Nat) (f : Nat → Nat) : Nat := (List.range N).foldl (fun acc j => acc + f j) 0

theorem sumN_succ (N : Nat) (f : Nat → Nat) : sumN (N + 1) f = sumN N f + f N := by
  unfold sumN
  rw [List.range_succ, List.foldl_append]
  simp

theorem sumN_congr (N : Nat) (g h : Nat → Nat) (hgh : ∀ i, i < N → g i = h i) :
    sumN N g = sumN N h := by
  induction N with
  | zero => rfl
  | succ M ih =>
    rw [sumN_succ, sumN_succ, hgh M (by omega), ih (fun i hi => hgh i (by omega))]

/-- Two summands that differ only at `j < N`. -/
theorem sumN_swap (N j : Nat) (g h : Nat → Nat) (hj : j < N) (hgh : ∀ i, i ≠ j → g i = h i) :
    sumN N g + h j = sumN N h + g j := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [sumN_succ, sumN_succ]
    by_cases hN : N = j
    · subst hN
      have : sumN N g = sumN N h := sumN_congr N g h (fun i hi => hgh i (by omega))
      omega
    · have := ih (by omega)
      rw [hgh N hN]
      omega

theorem bit_le_one (s j : Nat) : bit s j ≤ 1 := by
  unfold bit; split <;> omega

theorem bit_flip_ne (s j i : Nat) (h : i ≠ j) : bit (s ^^^ 2 ^ j) i = bit s i := by
  have hji : decide (j = i) = false := by simp; omega
  unfold bit
  rw [Nat.testBit_xor, Nat.testBit_two_pow, hji]
  cases s.testBit i <;> rfl

theorem bit_flip_eq (s j : Nat) : bit (s ^^^ 2 ^ j) j = 1 - bit s j := by
  unfold bit
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  cases s.testBit j <;> simp

/-- The domain-wall bit at site `j`: `(s_j + s_{j+1 mod N}) mod 2`. -/
def wall (N s j : Nat) : Nat := (bit s j + bit s ((j + 1) % N)) % 2

/-- The exponent of `D`. -/
def expo (N s' s : Nat) : Nat := sumN N fun j => bit s' j * wall N s j

theorem D_eq (N s' s : Nat) : D N s' s = if expo N s' s % 2 = 0 then 1 else -1 := rfl

/-- **Flipping bit `j` on the left moves the exponent by the `j`-th wall.** -/
theorem expo_flip (N s' s j : Nat) (hj : j < N) :
    expo N (s' ^^^ 2 ^ j) s % 2 = (expo N s' s + wall N s j) % 2 := by
  unfold expo
  have key := sumN_swap N j (fun i => bit (s' ^^^ 2 ^ j) i * wall N s i)
    (fun i => bit s' i * wall N s i) hj (fun i hi => by simp only [bit_flip_ne s' j i hi])
  simp only [bit_flip_eq] at key
  have hb := bit_le_one s' j
  rcases Nat.lt_or_ge (bit s' j) 1 with h | h
  · have h0 : bit s' j = 0 := by omega
    rw [h0] at key; simp at key
    omega
  · have h1 : bit s' j = 1 := by omega
    rw [h1] at key; simp at key
    have hw : wall N s j < 2 := Nat.mod_lt _ (by decide)
    omega

/-- The domain-wall sign `Z_j Z_{j+1}` on a state. -/
def wallSign (N s j : Nat) : Int := if wall N s j = 0 then 1 else -1

theorem D_flip (N s' s j : Nat) (hj : j < N) :
    D N (s' ^^^ 2 ^ j) s = D N s' s * wallSign N s j := by
  rw [D_eq, D_eq, expo_flip N s' s j hj]
  unfold wallSign
  have hw : wall N s j < 2 := Nat.mod_lt _ (by decide)
  rcases Nat.mod_two_eq_zero_or_one (expo N s' s) with he | he <;>
    rcases (show wall N s j = 0 ∨ wall N s j = 1 by omega) with hw' | hw' <;>
    simp [hw', he, Nat.add_mod]

/-! ## Sums with one nonzero term -/

def sumZ (M : Nat) (f : Nat → Int) : Int := (List.range M).foldl (fun acc j => acc + f j) 0

theorem foldl_int_shift (f : Nat → Int) (L : List Nat) (a : Int) :
    L.foldl (fun acc j => acc + f j) a = a + L.foldl (fun acc j => acc + f j) 0 := by
  induction L generalizing a with
  | nil => simp
  | cons x L ih =>
    simp only [List.foldl_cons]
    rw [ih (a + f x), ih (0 + f x)]
    omega

theorem sumZ_single (M t0 : Nat) (f : Nat → Int) (hf : ∀ t, t ≠ t0 → f t = 0) (ht : t0 < M) :
    sumZ M f = f t0 := by
  induction M with
  | zero => omega
  | succ M ih =>
    unfold sumZ at ih ⊢
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases h : t0 = M
    · subst h
      have : (List.range t0).foldl (fun acc j => acc + f j) 0 = 0 := by
        have : ∀ K, K ≤ t0 → (List.range K).foldl (fun acc j => acc + f j) 0 = 0 := by
          intro K hK
          induction K with
          | zero => rfl
          | succ K ihK =>
            rw [List.range_succ, List.foldl_append]
            simp only [List.foldl_cons, List.foldl_nil]
            rw [ihK (by omega), hf K (by omega)]
            rfl
        exact this t0 (Nat.le_refl _)
      rw [this]; simp
    · rw [ih (by omega), hf M (fun e => h e.symm)]
      simp

theorem mul_eq_sumZ (M : Nat) (A B : Nat → Nat → Int) (i k : Nat) :
    mul M A B i k = sumZ M (fun j => A i j * B j k) := rfl

/-! ## The two products -/

theorem xor_flip_iff (s' t j : Nat) : (s' = t ^^^ 2 ^ j) ↔ (t = s' ^^^ 2 ^ j) := by
  constructor
  · intro h; subst h; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  · intro h; subst h; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem Xop_mul (N j s' s : Nat) (hj : j < N) (hs' : s' < 2 ^ N) :
    mul (2 ^ N) (Xop j) (D N) s' s = D N s' s * wallSign N s j := by
  rw [mul_eq_sumZ, sumZ_single (2 ^ N) (s' ^^^ 2 ^ j)]
  · unfold Xop
    have hx : s' = s' ^^^ 2 ^ j ^^^ 2 ^ j := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    simp only [← hx, ite_true, D_flip N s' s j hj, Int.one_mul]
  · intro t ht
    unfold Xop
    have hn : ¬ s' = t ^^^ 2 ^ j := fun h => ht ((xor_flip_iff s' t j).mp h)
    simp [hn]
  · exact Nat.xor_lt_two_pow hs' (Nat.pow_lt_pow_right (by decide) hj)

theorem mul_ZZop (N j s' s : Nat) (hs : s < 2 ^ N) :
    mul (2 ^ N) (D N) (ZZop N j) s' s = D N s' s * wallSign N s j := by
  rw [mul_eq_sumZ, sumZ_single (2 ^ N) s]
  · unfold ZZop wallSign wall
    simp
  · intro t ht
    unfold ZZop
    simp [ht]
  · exact hs

/-- **`X_j D = D Z_j Z_{j+1}` on the periodic chain of `N` sites, for every `N` and `j < N`.** -/
theorem intertwine (N j : Nat) (hj : j < N) :
    allEq (2 ^ N) (mul (2 ^ N) (Xop j) (D N)) (mul (2 ^ N) (D N) (ZZop N j)) = true := by
  unfold allEq
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
  intro s' hs' s hs
  rw [Xop_mul N j s' s hj hs', mul_ZZop N j s' s hs]

/-- The same, at every site at once, in the form of `intertwine_three` and `intertwine_four`. -/
theorem intertwine_all (N : Nat) :
    (List.range N).all (fun j =>
      allEq (2 ^ N) (mul (2 ^ N) (Xop j) (D N)) (mul (2 ^ N) (D N) (ZZop N j))) = true := by
  simp only [List.all_eq_true, List.mem_range]
  intro j hj
  exact intertwine N j hj

/-- The two small cases of `KramersWannierSeams` are instances. -/
theorem three_four_recovered :
    (List.range 3).all (fun j => allEq 8 (mul 8 (Xop j) (D 3)) (mul 8 (D 3) (ZZop 3 j))) = true ∧
    (List.range 4).all (fun j => allEq 16 (mul 16 (Xop j) (D 4)) (mul 16 (D 4) (ZZop 4 j))) = true :=
  ⟨intertwine_all 3, intertwine_all 4⟩

end ObeliskV6.Bridges.KramersWannierSeamsN
