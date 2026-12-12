import ObeliskV6.Bridges.RelationalCoordinate

/-!
# Join: the even-`Y` count on `n` cells

Lean core only. Choice-free `n`-cell extension carrying `Bridges.RelationalCoordinate`'s count
`strings_9_10` from two cells to every number of cells (in its stated four-letter Pauli code).

**Setting.** A string on `n` cells is a list of `n` letters in the code of
`RelationalCoordinate` (`0 = I, 1 = X, 2 = Z, 3 = Y`). The local real observables are the strings
with no `Y`; the real symmetric strings are those with an even number of `Y` (each `Y = iJ`
carries one `i`, and `J` is antisymmetric).

**Theorems.**
* `words_length`: there are `4 ^ n` strings.
* `local_count`: the strings with no `Y` are `3 ^ n`.
* `even_odd_sum`, `even_odd_diff`: the even-`Y` and odd-`Y` counts add to `4 ^ n` and differ by
  `2 ^ n`.
* `even_count`: twice the even-`Y` count is `4 ^ n + 2 ^ n`, i.e. the even-`Y` strings number
  `2 ^ (n − 1) (2 ^ n + 1)`, the dimension of the real symmetric `2^n × 2^n` matrices
  (`even_count_pos`, for `n ≥ 1`).
* `relational_count`: the real symmetric strings that are not local products number
  `(4 ^ n + 2 ^ n)/2 − 3 ^ n`; at `n = 2` that is the one string `Y ⊗ Y` of `strings_9_10`
  (`two_cells_agree`), at `n = 3` it is `9`, and it grows without bound (`relational_grows`):
  the relational coordinates are not one extra direction beyond two cells.
-/

namespace ObeliskV6.Bridges.RelationalCoordinateN

/-- The strings on `n` cells, letters `0 = I, 1 = X, 2 = Z, 3 = Y`. -/
def words : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (List.range 4).flatMap fun a => (words n).map fun w => a :: w

/-- The number of `Y` letters in a string. -/
def yc (w : List Nat) : Nat := (w.filter fun a => a == 3).length

/-- The number of strings in `L` satisfying `p`. -/
def cnt (p : List Nat → Bool) (L : List (List Nat)) : Nat := (L.filter p).length

theorem cnt_append (p : List Nat → Bool) (L M : List (List Nat)) :
    cnt p (L ++ M) = cnt p L + cnt p M := by
  simp [cnt, List.filter_append]

theorem cnt_map_cons (p : List Nat → Bool) (a : Nat) (L : List (List Nat)) :
    cnt p (L.map fun w => a :: w) = cnt (fun w => p (a :: w)) L := by
  induction L with
  | nil => rfl
  | cons w L ih =>
    simp only [List.map_cons, cnt, List.filter_cons] at ih ⊢
    split <;> simp [ih]

theorem words_succ (n : Nat) : words (n + 1) =
    (words n).map (fun w => 0 :: w) ++ (words n).map (fun w => 1 :: w) ++
      (words n).map (fun w => 2 :: w) ++ (words n).map (fun w => 3 :: w) := by
  simp [words, List.range_succ]

theorem cnt_succ (p : List Nat → Bool) (n : Nat) : cnt p (words (n + 1)) =
    cnt (fun w => p (0 :: w)) (words n) + cnt (fun w => p (1 :: w)) (words n) +
      cnt (fun w => p (2 :: w)) (words n) + cnt (fun w => p (3 :: w)) (words n) := by
  rw [words_succ, cnt_append, cnt_append, cnt_append, cnt_map_cons, cnt_map_cons, cnt_map_cons,
    cnt_map_cons]

theorem words_length (n : Nat) : (words n).length = 4 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [words_succ]
    simp [List.length_append, ih, Nat.pow_succ]
    omega

theorem yc_cons (a : Nat) (w : List Nat) : yc (a :: w) = yc w + (if a = 3 then 1 else 0) := by
  unfold yc
  by_cases h : a = 3
  · subst h; simp
  · simp [h]

/-- The local real observables (no `Y`) number `3 ^ n`. -/
theorem local_count (n : Nat) : cnt (fun w => yc w == 0) (words n) = 3 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cnt_succ]
    have h0 : cnt (fun w => yc (0 :: w) == 0) (words n) = 3 ^ n := by
      simpa [yc_cons] using ih
    have h1 : cnt (fun w => yc (1 :: w) == 0) (words n) = 3 ^ n := by
      simpa [yc_cons] using ih
    have h2 : cnt (fun w => yc (2 :: w) == 0) (words n) = 3 ^ n := by
      simpa [yc_cons] using ih
    have h3 : cnt (fun w => yc (3 :: w) == 0) (words n) = 0 := by
      simp [cnt, yc_cons]
    rw [h0, h1, h2, h3, Nat.pow_succ]
    omega

/-- Even and odd counts. -/
def ev (n : Nat) : Nat := cnt (fun w => yc w % 2 == 0) (words n)
def od (n : Nat) : Nat := cnt (fun w => yc w % 2 == 1) (words n)

theorem cnt_split (n : Nat) : ev n + od n = 4 ^ n := by
  rw [← words_length]
  unfold ev od cnt
  generalize words n = L
  induction L with
  | nil => rfl
  | cons w L ih =>
    simp only [List.filter_cons, List.length_cons]
    have : yc w % 2 = 0 ∨ yc w % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    rcases this with h | h <;> simp [h] <;> omega

theorem ev_succ (n : Nat) : ev (n + 1) = 3 * ev n + od n := by
  unfold ev od
  rw [cnt_succ]
  have hk : ∀ a, a ≠ 3 → cnt (fun w => yc (a :: w) % 2 == 0) (words n) =
      cnt (fun w => yc w % 2 == 0) (words n) := by
    intro a ha; simp [yc_cons, ha]
  have h3 : cnt (fun w => yc (3 :: w) % 2 == 0) (words n) =
      cnt (fun w => yc w % 2 == 1) (words n) := by
    unfold cnt; congr 1; apply List.filter_congr; intro w _
    simp only [yc_cons]
    have : yc w % 2 = 0 ∨ yc w % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    rcases this with h | h <;> simp [h, Nat.add_mod]
  rw [hk 0 (by decide), hk 1 (by decide), hk 2 (by decide), h3]
  omega

theorem od_succ (n : Nat) : od (n + 1) = 3 * od n + ev n := by
  unfold ev od
  rw [cnt_succ]
  have hk : ∀ a, a ≠ 3 → cnt (fun w => yc (a :: w) % 2 == 1) (words n) =
      cnt (fun w => yc w % 2 == 1) (words n) := by
    intro a ha; simp [yc_cons, ha]
  have h3 : cnt (fun w => yc (3 :: w) % 2 == 1) (words n) =
      cnt (fun w => yc w % 2 == 0) (words n) := by
    unfold cnt; congr 1; apply List.filter_congr; intro w _
    simp only [yc_cons]
    have : yc w % 2 = 0 ∨ yc w % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    rcases this with h | h <;> simp [h, Nat.add_mod]
  rw [hk 0 (by decide), hk 1 (by decide), hk 2 (by decide), h3]
  omega

theorem even_odd_sum (n : Nat) : ev n + od n = 4 ^ n := cnt_split n

/-- The even-`Y` strings exceed the odd ones by exactly `2 ^ n`. -/
theorem even_odd_diff (n : Nat) : ev n = od n + 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ev_succ, od_succ, Nat.pow_succ]
    omega

/-- **The even-`Y` count.** Twice the number of real symmetric strings is `4 ^ n + 2 ^ n`. -/
theorem even_count (n : Nat) : 2 * ev n = 4 ^ n + 2 ^ n := by
  have := even_odd_sum n
  have := even_odd_diff n
  omega

/-- For `n ≥ 1`, the even-`Y` strings number `2 ^ (n − 1) (2 ^ n + 1)`. -/
theorem even_count_pos (n : Nat) : ev (n + 1) = 2 ^ n * (2 ^ (n + 1) + 1) := by
  have h := even_count (n + 1)
  have h4 : 4 ^ (n + 1) = 2 ^ (n + 1) * 2 ^ (n + 1) := by
    rw [show (4 : Nat) = 2 * 2 from rfl, Nat.mul_pow]
  have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [h4, h2] at h
  rw [h2]
  grind

theorem cnt_mono (p q : List Nat → Bool) (hpq : ∀ w, p w = true → q w = true)
    (L : List (List Nat)) : cnt p L ≤ cnt q L := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons w L ih =>
    unfold cnt at ih ⊢
    simp only [List.filter_cons]
    cases hp : p w <;> cases hq : q w <;> simp <;> first | omega | (have := hpq w hp; simp_all)

theorem local_le_even (n : Nat) : 3 ^ n ≤ ev n := by
  rw [← local_count]
  apply cnt_mono
  intro w h
  simp at h ⊢
  simp [h]

/-- The real symmetric strings that are not local products: the relational coordinates. -/
def rel (n : Nat) : Nat := ev n - 3 ^ n

/-- **The relational count.** Twice the number of relational coordinates on `n` cells is
`4 ^ n + 2 ^ n − 2 · 3 ^ n`. -/
theorem relational_count (n : Nat) : 2 * rel n + 2 * 3 ^ n = 4 ^ n + 2 ^ n := by
  have := even_count n
  have := local_le_even n
  unfold rel
  omega

/-- At two cells this is `strings_9_10`: `9` local, `10` real symmetric, one relational. -/
theorem two_cells_agree :
    cnt (fun w => yc w == 0) (words 2) =
        (RelationalCoordinate.strings2.filter fun s => RelationalCoordinate.yCount s = 0).length ∧
      ev 2 = (RelationalCoordinate.strings2.filter
        fun s => RelationalCoordinate.yCount s % 2 = 0).length ∧ rel 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [local_count]; decide
  · have := even_count 2; rw [RelationalCoordinate.strings_9_10.2.1]; omega
  · have := relational_count 2; simp at this; omega

theorem one_cell : rel 1 = 0 := by
  have := relational_count 1; simp at this; omega

theorem three_cells : rel 3 = 9 := by
  have := relational_count 3; simp at this; omega

/-- The relational coordinates grow without bound: `rel (n + 2) ≥ n + 1`. -/
theorem relational_grows (n : Nat) : n + 1 ≤ rel (n + 2) := by
  induction n with
  | zero => show 1 ≤ rel 2; have := two_cells_agree.2.2; omega
  | succ n ih =>
    -- rel (m+1) = 3 rel m + od m, and od m ≥ 1 for m ≥ 1.
    have e1 : ev (n + 3) = 3 * ev (n + 2) + od (n + 2) := ev_succ (n + 2)
    have d := even_odd_diff (n + 2)
    have hp : 1 ≤ 2 ^ (n + 2) := Nat.one_le_two_pow
    have hl := local_le_even (n + 2)
    have hl' := local_le_even (n + 3)
    have hs : 4 ^ (n + 2) = ev (n + 2) + od (n + 2) := (even_odd_sum _).symm
    have h3 : 3 ^ (n + 3) = 3 * 3 ^ (n + 2) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hod : 1 ≤ od (n + 2) := by
      have e : od (n + 2) = 3 * od (n + 1) + ev (n + 1) := od_succ (n + 1)
      have l := local_le_even (n + 1)
      have : 1 ≤ 3 ^ (n + 1) := Nat.one_le_pow _ _ (by decide)
      omega
    show n + 2 ≤ ev (n + 3) - 3 ^ (n + 3)
    unfold rel at ih
    omega

end ObeliskV6.Bridges.RelationalCoordinateN
