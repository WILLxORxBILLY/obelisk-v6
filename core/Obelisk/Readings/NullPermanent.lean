import Obelisk.Readings.CellRadical

/-!
# Reading: exact permanent on the `σ₂` null plane and the border-hook level family

Lean core only. **What this adds:** the `n × n` permanent `permLap n M` (by row-0 Laplace
expansion), closing `OPEN.md` ("`perm(J + s·hook + u·topRow) = n! + u·(n − 1)!`") for **every
`n = k + 2 ≥ 3`**. Its identification with the library permanent `ObeliskV6.Tables.perm` on
integer matrices is proved in `ObeliskV6/Bridges/PermanentBridge.lean` (kept in `Bridges` so
`Obelisk/` remains self-contained).

Proved here:
* `permLap_border`: for **every `n = m + 2 ≥ 2`** and every perturbation `T` supported on row `0`
  and the last column `m + 1`,
  `perm(J + T) = (m + 2)! + total(T) · (m + 1)! + (Σ_{j ≤ m} T(0, j)) · (Σ_{1 ≤ i ≤ m+1} T(i, m+1)) · m!`.
* `perm_border_hook_level`: whenever `T` lives on row `0` and column `m + 1` with zero total and
  `Σ_{j ≤ m} T(0, j) = 0`, `perm(J + T) = (m + 2)!` identically for **every `n = m + 2 ≥ 2`**.
  (Counting free entries on the border hook gives dimension `2n − 3`; that dimension count is
  prose here, not a separate Lean theorem.)
* `perm_null_plane`: on the cells (`n = k + 2`, `k ≥ 1`), for every `s, u : Rat`,
  `perm(J + onCells (s · hook k + u · topRow k)) = (k + 2)! + u · (k + 1)!`, and `perm_hook_line`
  gives the `u = 0` specialization `perm(J + onCells (s · hook k)) = (k + 2)!`. (Reading off
  vanishing of higher elementary permanent coefficients `σ_r` for `r ≥ 2` from the linearity in
  `s, u` is prose here, not a separate Lean theorem.)
-/
namespace Obelisk.Readings.NullPermanent

open Obelisk Obelisk.EndpointKernel Obelisk.Readings.CellPermanent

/-- Rational factorial `n!`. -/
def factRat : Nat → Rat
  | 0 => 1
  | n + 1 => ((n + 1 : Nat) : Rat) * factRat n

/-- Delete row `0` and column `j` from a matrix `M : Nat → Nat → Rat`. -/
def minor0 (j : Nat) (M : Nat → Nat → Rat) : Nat → Nat → Rat :=
  fun r c => M (r + 1) (if c < j then c else c + 1)

/-- The `n × n` permanent by Laplace expansion along row `0`. -/
def permLap : Nat → (Nat → Nat → Rat) → Rat
  | 0, _ => 1
  | n + 1, M => sumTo (n + 1) (fun j => M 0 j * permLap n (minor0 j M))

theorem permLap_congr (n : Nat) (M₁ M₂ : Nat → Nat → Rat)
    (h : ∀ r c, r < n → c < n → M₁ r c = M₂ r c) :
    permLap n M₁ = permLap n M₂ := by
  induction n generalizing M₁ M₂ with
  | zero => rfl
  | succ n ih =>
    simp only [permLap]
    apply sumTo_congr
    intro j hj
    have h0 : M₁ 0 j = M₂ 0 j := h 0 j (by omega) hj
    have hm : permLap n (minor0 j M₁) = permLap n (minor0 j M₂) :=
      ih _ _ (fun r c hr hc => by
        simp only [minor0]
        split <;> exact h _ _ (by omega) (by omega))
    rw [h0, hm]

/-- `perm(J_n) = n!`. -/
theorem permLap_ones (n : Nat) : permLap n (fun _ _ => 1) = factRat n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [permLap]
    have hmin : ∀ j : Nat, minor0 j (fun _ _ => (1 : Rat)) = (fun _ _ => 1) := fun _ => rfl
    rw [sumTo_const (n + 1) _ (factRat n) (fun j _ => by rw [hmin j, ih]; grind)]
    simp only [factRat]

/-- An `(m + 1) × (m + 1)` matrix equal to `1` in columns `0 .. m − 1` and `1 + c i` in column `m`
has permanent `(m + 1)! + (Σ_{i < m+1} c i) · m!`. -/
theorem permLap_lastCol (m : Nat) :
    ∀ c : Nat → Rat,
      permLap (m + 1) (fun r col => if col = m then 1 + c r else 1) =
        factRat (m + 1) + sumTo (m + 1) c * factRat m := by
  induction m with
  | zero =>
    intro c
    simp only [permLap, sumTo, factRat]
    push_cast
    grind
  | succ m ih =>
    intro c
    rw [permLap, sumTo]
    -- Last term j = m + 1 deletes the modified last column, leaving pure all-ones J_{m+1}.
    have hlast : minor0 (m + 1) (fun r col => if col = m + 1 then 1 + c r else 1) =
        fun _ _ => 1 := by
      funext r col
      simp only [minor0]
      split
      · have hne : col ≠ m + 1 := by omega
        simp only [hne, ↓reduceIte]
      · have hne : col + 1 ≠ m + 1 := by omega
        simp only [hne, ↓reduceIte]
    -- First m + 1 terms j < m + 1 shift the modified column from m + 1 down to m, with entries c (r + 1).
    have hprev : ∀ j, j < m + 1 →
        permLap (m + 1) (minor0 j (fun r col => if col = m + 1 then 1 + c r else 1)) =
          factRat (m + 1) + sumTo (m + 1) (fun r => c (r + 1)) * factRat m := by
      intro j hj
      rw [← ih (fun r => c (r + 1))]
      apply permLap_congr
      intro r col _ hcol
      simp only [minor0]
      by_cases hlt : col < j
      · simp only [hlt, ↓reduceIte]
        have h1 : col ≠ m + 1 := by omega
        have h2 : col ≠ m := by omega
        simp only [h1, h2, ↓reduceIte]
      · simp only [hlt, ↓reduceIte]
        by_cases heq : col = m
        · subst heq; simp
        · have hne : col + 1 ≠ m + 1 := by omega
          simp only [heq, hne, ↓reduceIte]
    have hsum : sumTo (m + 1) (fun j =>
        (if j = m + 1 then 1 + c 0 else 1) *
          permLap (m + 1) (minor0 j (fun r col => if col = m + 1 then 1 + c r else 1))) =
        ((m + 1 : Nat) : Rat) * (factRat (m + 1) + sumTo (m + 1) (fun r => c (r + 1)) * factRat m) := by
      apply sumTo_const
      intro j hj
      have hne : j ≠ m + 1 := by omega
      simp only [hne, ↓reduceIte, hprev j hj]
      grind
    rw [hsum]
    have heq0 : (if m + 1 = m + 1 then 1 + c 0 else 1) = 1 + c 0 := by simp
    have hmin_eq : permLap (m + 1) (minor0 (m + 1) (fun r col => if col = m + 1 then 1 + c r else 1)) =
        factRat (m + 1) := by
      rw [permLap_congr (m + 1) _ (fun _ _ => 1) (fun r col _ _ => by rw [hlast]), permLap_ones]
    rw [heq0, hmin_eq, sumTo_shift (m + 1) c]
    simp only [factRat]
    push_cast
    grind

/-- **All-`n` permanent of a border-hook perturbation `J + T` (`n = m + 2 ≥ 2`).**
If `T` vanishes away from row `0` and column `m + 1`, then
`perm(J + T) = (m+2)! + total(T)·(m+1)! + (Σ_{j < m+1} T(0, j))·(Σ_{r < m+1} T(r+1, m+1))·m!`. -/
theorem permLap_border (m : Nat) (T : Nat → Nat → Rat)
    (hsupp : ∀ a b, 0 < a → a < m + 2 → b < m + 1 → T a b = 0) :
    permLap (m + 2) (fun a b => 1 + T a b) =
      factRat (m + 2) +
        (sumTo (m + 1) (fun j => T 0 j) + T 0 (m + 1) + sumTo (m + 1) (fun r => T (r + 1) (m + 1))) *
          factRat (m + 1) +
        sumTo (m + 1) (fun j => T 0 j) * sumTo (m + 1) (fun r => T (r + 1) (m + 1)) * factRat m := by
  rw [permLap, sumTo]
  -- At j = m + 1, deleting row 0 and col m + 1 leaves pure all-ones J_{m+1}.
  have hlast : permLap (m + 1) (minor0 (m + 1) (fun a b => 1 + T a b)) = factRat (m + 1) := by
    rw [permLap_congr (m + 1) _ (fun _ _ => 1) (fun r col hr hcol => by
      simp only [minor0]
      have hlt : col < m + 1 := hcol
      simp only [hlt, ↓reduceIte]
      rw [hsupp (r + 1) col (by omega) (by omega) hcol]
      grind), permLap_ones]
  -- At j < m + 1, deleting row 0 and col j leaves a matrix with last column 1 + T (r + 1) (m + 1).
  have hprev : ∀ j, j < m + 1 →
      permLap (m + 1) (minor0 j (fun a b => 1 + T a b)) =
        factRat (m + 1) + sumTo (m + 1) (fun r => T (r + 1) (m + 1)) * factRat m := by
    intro j hj
    rw [← permLap_lastCol m (fun r => T (r + 1) (m + 1))]
    apply permLap_congr
    intro r col hr hcol
    simp only [minor0]
    by_cases hlt : col < j
    · simp only [hlt, ↓reduceIte]
      have hne : col ≠ m := by omega
      simp only [hne, ↓reduceIte]
      rw [hsupp (r + 1) col (by omega) (by omega) (by omega)]
      grind
    · simp only [hlt, ↓reduceIte]
      by_cases heq : col = m
      · subst heq; simp
      · simp only [heq, ↓reduceIte]
        rw [hsupp (r + 1) (col + 1) (by omega) (by omega) (by omega)]
        grind
  let Cval := factRat (m + 1) + sumTo (m + 1) (fun r => T (r + 1) (m + 1)) * factRat m
  have hsum : sumTo (m + 1) (fun j => (1 + T 0 j) * permLap (m + 1) (minor0 j (fun a b => 1 + T a b))) =
      (((m + 1 : Nat) : Rat) + sumTo (m + 1) (fun j => T 0 j)) * Cval := by
    have hcong : sumTo (m + 1) (fun j => (1 + T 0 j) * permLap (m + 1) (minor0 j (fun a b => 1 + T a b))) =
        sumTo (m + 1) (fun j => Cval + Cval * T 0 j) := by
      apply sumTo_congr
      intro j hj
      rw [hprev j hj]
      simp only [Cval]
      grind
    rw [hcong, sum_add, sumTo_const (m + 1) _ Cval (fun _ _ => rfl), sumTo_mul]
    grind
  rw [hsum, hlast]
  simp only [Cval, factRat]
  push_cast
  grind

/-- **The `(2n − 3)`-dimensional border-hook level family (`L-gct-086`), every `n = m + 2 ≥ 2`.**
Every table `T` supported on row `0` and column `m + 1` whose total is zero and whose interior
row-0 sum `Σ_{j < m+1} T(0, j)` vanishes satisfies `perm(J + T) = (m + 2)!`. -/
theorem perm_border_hook_level (m : Nat) (T : Nat → Nat → Rat)
    (hsupp : ∀ a b, 0 < a → a < m + 2 → b < m + 1 → T a b = 0)
    (hrow0 : sumTo (m + 1) (fun j => T 0 j) = 0)
    (htot : sumTo (m + 1) (fun j => T 0 j) + T 0 (m + 1) +
      sumTo (m + 1) (fun r => T (r + 1) (m + 1)) = 0) :
    permLap (m + 2) (fun a b => 1 + T a b) = factRat (m + 2) := by
  rw [permLap_border m T hsupp, htot, hrow0]
  grind

/-- The combination `s · hook k + u · topRow k` read on the cells. -/
def nullPlane (k : Nat) (s u : Rat) : Grid :=
  onCells (fun a b => s * hook k a b + u * topRow k a b)

theorem nullPlane_supp (k : Nat) (s u : Rat) (a b : Nat)
    (ha0 : 0 < a) (_ha : a < k + 2) (hb : b < k + 1) :
    nullPlane k s u a b = 0 := by
  simp only [nullPlane, onCells, hook, topRow]
  have h1 : a ≠ 0 := by omega
  have h2 : b ≠ k + 1 := by omega
  repeat' split
  all_goals first | omega | grind

theorem nullPlane_row0_prefix (k : Nat) (hk : 1 ≤ k) (s u : Rat) :
    sumTo (k + 1) (fun j => nullPlane k s u 0 j) = 0 := by
  rw [sumTo_shift (k) (fun j => nullPlane k s u 0 j)]
  have h0 : nullPlane k s u 0 0 = s - u * (k : Rat) := by
    simp only [nullPlane, onCells, hook, topRow]
    grind
  have hmid : sumTo k (fun j => nullPlane k s u 0 (j + 1)) =
      (k : Rat) * (-(s * (k : Rat)⁻¹) + u) := by
    apply sumTo_const
    intro j hj
    have hle : j + 1 ≤ k := by omega
    have hne0 : j + 1 ≠ 0 := by omega
    have hnek1 : j + 1 ≠ k + 1 := by omega
    simp only [nullPlane, onCells, hook, topRow, Nat.zero_le, ↓reduceIte, true_and, hne0, hle]
    grind
  rw [h0, hmid]
  have hki := k_inv k hk
  grind

theorem nullPlane_col_suffix (k : Nat) (hk : 1 ≤ k) (s u : Rat) :
    sumTo (k + 1) (fun r => nullPlane k s u (r + 1) (k + 1)) = 0 := by
  rw [sumTo]
  have hmid : sumTo k (fun r => nullPlane k s u (r + 1) (k + 1)) =
      (k : Rat) * (s * (k : Rat)⁻¹) := by
    apply sumTo_const
    intro r hr
    have h1 : r + 1 ≤ k + 1 := by omega
    have h2 : r + 1 ≠ 0 := by omega
    have h3 : 1 ≤ r + 1 := by omega
    have h4 : r + 1 ≤ k := by omega
    have h5 : r + 1 ≠ k + 1 := by omega
    simp only [nullPlane, onCells, hook, topRow, h1, h2, h3, h4, ↓reduceIte, true_and, false_and]
    grind
  have hlast : nullPlane k s u (k + 1) (k + 1) = -s := by
    have h1 : k + 1 ≤ k + 1 := Nat.le_refl _
    have h2 : k + 1 ≠ 0 := by omega
    have h3 : ¬ (k + 1 ≤ k) := by omega
    simp only [nullPlane, onCells, hook, topRow, h1, h2, h3, ↓reduceIte, true_and, and_false]
    grind
  rw [hmid, hlast]
  have hki := k_inv k hk
  grind

/-- **Exact permanent on the `σ₂` null plane (`OPEN.md` closed for every `n = k + 2 ≥ 3`).**
For every `k ≥ 1` (`n = k + 2`) and all scalars `s, u : Rat`,
`perm(J + onCells (s · hook k + u · topRow k)) = (k + 2)! + u · (k + 1)!`. -/
theorem perm_null_plane (k : Nat) (hk : 1 ≤ k) (s u : Rat) :
    permLap (k + 2) (fun a b => 1 + nullPlane k s u a b) =
      factRat (k + 2) + u * factRat (k + 1) := by
  rw [permLap_border k (nullPlane k s u) (nullPlane_supp k s u),
      nullPlane_row0_prefix k hk s u,
      nullPlane_col_suffix k hk s u]
  have hcorner : nullPlane k s u 0 (k + 1) = u := by
    have h1 : 0 ≤ k + 1 := Nat.zero_le _
    have h2 : k + 1 ≠ 0 := by omega
    have h3 : ¬ (k + 1 ≤ k) := by omega
    have h4 : ¬ (1 ≤ 0) := by decide
    simp only [nullPlane, onCells, hook, topRow, h1, h2, h3, h4, ↓reduceIte, false_and, and_false]
    grind
  rw [hcorner]
  grind

/-- On the total-zero radical line `s · hook k` (`u = 0`), `perm(J + onCells (s · hook k)) = (k + 2)!`
for every `k ≥ 1` and every `s : Rat`: the cell radical is a true permanent level line at all orders. -/
theorem perm_hook_line (k : Nat) (hk : 1 ≤ k) (s : Rat) :
    permLap (k + 2) (fun a b => 1 + nullPlane k s 0 a b) = factRat (k + 2) := by
  rw [perm_null_plane k hk s 0]
  grind

end Obelisk.Readings.NullPermanent
