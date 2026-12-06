import Obelisk.EndpointKernel

/-!
# Reading: the second-order term of the permanent, on the cells

Lean core only. Finite sums of rationals over pairs of setpoint levels.

**What this adds.** Nothing in the primitives names a permanent. Read a field on the cells of
`n` setpoint levels as a table `t` (entry `(a, b)` for the cell with radial level `a` and vertical
level `b`, `a ≤ b`, zero off the cells). The permanent of `J + t` (`J` all ones) expands as
`Σ_k (n − k)! σ_k(t)`, and its second-order term `σ₂(t)` is the sum of `t_{ab} t_{a'b'}` over
pairs of entries in different rows and different columns (`ObeliskV6.Tables.Q` is the same sum on
the full square). This file studies the symmetric bilinear form of `σ₂` on the cells:

  `pair v w = Σ_{cells (a', b')} w a' b' · G v a' b'`,
  `G v a' b' = Σ_{cells (a, b), a ≠ a', b ≠ b'} v a b`,

so that `σ₂(t) = pair t t / 2`.

**Proved, for every `n = k + 2` with `k ≥ 1`:**
* `G_eq`: `G v a' b'` is the total of `v`, minus the row of `a'`, minus the column of `b'`, plus
  the entry at `(a', b')` (inclusion–exclusion; any `v`).
* `hook_G_zero`: for the table `hook k` below, `G (hook k)` vanishes on every cell.
* `hook_null`: so `pair (hook k) w = 0` for every table `w` on the cells: `hook k` is a null
  direction of `σ₂` on the cells, and `hook_total` says it has total zero.

`hook k` lives on two edges of the triangle of cells:
* the row of cells whose radial setpoint is at the lowest level (nearest `A`): `+1` at the corner
  `(0, 0)`, `−1/k` at `(0, b)` for `1 ≤ b ≤ k`, `0` at `(0, k + 1)`;
* the column of cells on the last level (the cylinder): `+1/k` at `(a, k + 1)` for `1 ≤ a ≤ k`,
  `−1` at the corner `(k + 1, k + 1)`.

Its two non-zero corners are the two ends of the boundary diagonal `a = b`: the boundary cell
nearest `A` and the rim corner.

**Computed, not proved here.** For `n = 3, …, 7` (exact rational arithmetic) `σ₂` on sum-zero
tables on the cells has `(n−1)(n−2)/2 + 1` positive directions, `2n − 4` negative ones and exactly
one null direction, `hook`. On the full `n × n` square there is no null direction.
-/
namespace Obelisk.Readings.CellPermanent

open Obelisk Obelisk.EndpointKernel

/-! ## Finite-sum tools -/

theorem sumTo_shift (m : Nat) (f : Nat → Rat) :
    sumTo (m + 1) f = f 0 + sumTo m (fun j => f (j + 1)) := by
  induction m with
  | zero => simp only [sumTo]; grind
  | succ m ih => rw [sumTo, ih, sumTo]; grind

theorem sumTo_const (m : Nat) (f : Nat → Rat) (b : Rat) (h : ∀ j, j < m → f j = b) :
    sumTo m f = m * b := by
  induction m with
  | zero => simp only [sumTo]; grind
  | succ m ih =>
    rw [sumTo, ih (fun j hj => h j (by omega)), h m (by omega)]
    push_cast; grind

/-- A sum over `k + 2` levels, split into the first, the `k` middle ones and the last. -/
theorem three_part (k : Nat) (f : Nat → Rat) (b : Rat) (hmid : ∀ j, 1 ≤ j → j ≤ k → f j = b) :
    sumTo (k + 2) f = f 0 + k * b + f (k + 1) := by
  rw [sumTo, sumTo_shift, sumTo_const k _ b (fun j hj => hmid (j + 1) (by omega) (by omega))]

theorem sumTo_ite_const (n : Nat) (P : Prop) [Decidable P] (h : Nat → Rat) :
    sumTo n (fun j => if P then h j else 0) = if P then sumTo n h else 0 := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte]
  · simp only [hp, ↓reduceIte]; exact sumTo_zero n _ (fun _ _ => rfl)

theorem sum4 (n : Nat) (f g h e : Nat → Rat) :
    sumTo n (fun i => f i - g i - h i + e i) = sumTo n f - sumTo n g - sumTo n h + sumTo n e := by
  induction n with
  | zero => simp only [sumTo]; grind
  | succ n ih => simp only [sumTo]; rw [ih]; grind

theorem sumTo_eq_single (n i' : Nat) (hi : i' < n) (h : Nat → Rat) :
    sumTo n (fun i => if i = i' then h i else 0) = h i' := by
  rw [sumTo_single n i' _ hi (fun i _ hne => by simp only [hne, ↓reduceIte])]
  simp only [↓reduceIte]

/-! ## The bilinear form of `σ₂` on the cells -/

/-- `v` read on the cells only. -/
def onCells (v : Grid) : Grid := fun a b => if a ≤ b then v a b else 0

/-- Sum of `v` over the cells `(a, b)` with `a ≠ a'` and `b ≠ b'`. -/
def G (n : Nat) (v : Grid) (a' b' : Nat) : Rat :=
  sumTo n (fun a => sumTo n (fun b => if a ≤ b ∧ a ≠ a' ∧ b ≠ b' then v a b else 0))

/-- The symmetric bilinear form of `σ₂` on the cells. -/
def pair (n : Nat) (v w : Grid) : Rat :=
  sumTo n (fun a' => sumTo n (fun b' => onCells w a' b' * G n v a' b'))

def total (n : Nat) (v : Grid) : Rat := sumTo n (fun a => sumTo n (fun b => onCells v a b))
def rowOf (n : Nat) (v : Grid) (a' : Nat) : Rat := sumTo n (fun b => onCells v a' b)
def colOf (n : Nat) (v : Grid) (b' : Nat) : Rat := sumTo n (fun a => onCells v a b')

/-- **Inclusion–exclusion.** -/
theorem G_eq (n : Nat) (v : Grid) (a' b' : Nat) (ha : a' < n) (hb : b' < n) :
    G n v a' b' = total n v - rowOf n v a' - colOf n v b' + onCells v a' b' := by
  have pt (a b : Nat) : (if a ≤ b ∧ a ≠ a' ∧ b ≠ b' then v a b else 0) =
      onCells v a b - (if a = a' then onCells v a b else 0) - (if b = b' then onCells v a b else 0)
        + (if a = a' then (if b = b' then onCells v a b else 0) else 0) := by
    simp only [onCells]
    by_cases h1 : a ≤ b <;> by_cases h2 : a = a' <;> by_cases h3 : b = b' <;> grind
  have inner (a : Nat) : sumTo n (fun b => if a ≤ b ∧ a ≠ a' ∧ b ≠ b' then v a b else 0) =
      rowOf n v a - (if a = a' then rowOf n v a else 0) - onCells v a b'
        + (if a = a' then onCells v a b' else 0) := by
    have e0 : (fun b => if a ≤ b ∧ a ≠ a' ∧ b ≠ b' then v a b else 0) =
        (fun b => onCells v a b - (if a = a' then onCells v a b else 0)
          - (if b = b' then onCells v a b else 0)
          + (if a = a' then (if b = b' then onCells v a b else 0) else 0)) := funext (pt a)
    rw [e0, sum4]
    have e1 : sumTo n (fun b => if a = a' then onCells v a b else 0) =
        if a = a' then rowOf n v a else 0 := sumTo_ite_const n (a = a') (fun b => onCells v a b)
    have e2 : sumTo n (fun b => if b = b' then onCells v a b else 0) = onCells v a b' :=
      sumTo_eq_single n b' hb (fun b => onCells v a b)
    have e3 : sumTo n (fun b => if a = a' then (if b = b' then onCells v a b else 0) else 0) =
        if a = a' then onCells v a b' else 0 := by
      have := sumTo_ite_const n (a = a') (fun b => if b = b' then onCells v a b else 0)
      rw [this, e2]
    rw [e1, e2, e3]; rfl
  simp only [G, inner]
  rw [sum4]
  have f1 : sumTo n (fun a => if a = a' then rowOf n v a else 0) = rowOf n v a' :=
    sumTo_eq_single n a' ha (fun a => rowOf n v a)
  have f2 : sumTo n (fun a => if a = a' then onCells v a b' else 0) = onCells v a' b' :=
    sumTo_eq_single n a' ha (fun a => onCells v a b')
  rw [f1, f2]; rfl

/-! ## The hook -/

/-- The null direction, for `n = k + 2` levels. -/
def hook (k : Nat) : Grid := fun a b =>
  if a = 0 ∧ b = 0 then 1
  else if a = 0 ∧ b ≤ k then -(k : Rat)⁻¹
  else if b = k + 1 ∧ 1 ≤ a ∧ a ≤ k then (k : Rat)⁻¹
  else if a = k + 1 ∧ b = k + 1 then -1
  else 0

theorem k_inv (k : Nat) (hk : 1 ≤ k) : (k : Rat) * (k : Rat)⁻¹ = 1 := by
  apply Rat.mul_inv_cancel
  have : (0 : Rat) < k := by exact_mod_cast hk
  grind

/-- Row sums of the hook. -/
def rowVal (k a : Nat) : Rat :=
  if a = 0 then 0 else if a ≤ k then (k : Rat)⁻¹ else if a = k + 1 then -1 else 0

/-- Column sums of the hook. -/
def colVal (k b : Nat) : Rat :=
  if b = 0 then 1 else if b ≤ k then -(k : Rat)⁻¹ else 0

theorem hook_row (k : Nat) (hk : 1 ≤ k) (a : Nat) (ha : a < k + 2) :
    rowOf (k + 2) (hook k) a = rowVal k a := by
  simp only [rowOf]
  by_cases a0 : a = 0
  · subst a0
    rw [three_part k _ (-(k : Rat)⁻¹) (fun j h1 h2 => by
      simp only [onCells, hook]; repeat' split
      all_goals first | omega | rfl | (exfalso; simp_all) | grind)]
    have := k_inv k hk
    simp only [onCells, hook, rowVal]
    repeat' split
    all_goals first | omega | grind
  · by_cases ak : a ≤ k
    · rw [three_part k _ 0 (fun j h1 h2 => by
        simp only [onCells, hook]; repeat' split
        all_goals first | omega | rfl | (exfalso; simp_all) | grind)]
      simp only [onCells, hook, rowVal]
      repeat' split
      all_goals first | omega | grind
    · have al : a = k + 1 := by omega
      subst al
      rw [three_part k _ 0 (fun j h1 h2 => by
        simp only [onCells, hook]; repeat' split
        all_goals first | omega | rfl | (exfalso; simp_all) | grind)]
      simp only [onCells, hook, rowVal]
      repeat' split
      all_goals first | omega | grind

theorem hook_col (k : Nat) (hk : 1 ≤ k) (b : Nat) (hb : b < k + 2) :
    colOf (k + 2) (hook k) b = colVal k b := by
  simp only [colOf]
  by_cases b0 : b = 0
  · subst b0
    rw [three_part k _ 0 (fun j h1 h2 => by
      simp only [onCells, hook]; repeat' split
      all_goals first | omega | rfl | (exfalso; simp_all) | grind)]
    simp only [onCells, hook, colVal]
    repeat' split
    all_goals first | omega | grind
  · by_cases bk : b ≤ k
    · rw [three_part k _ 0 (fun j h1 h2 => by
        simp only [onCells, hook]; repeat' split
        all_goals first | omega | rfl | (exfalso; simp_all) | grind)]
      simp only [onCells, hook, colVal]
      repeat' split
      all_goals first | omega | grind
    · have bl : b = k + 1 := by omega
      subst bl
      have := k_inv k hk
      rw [three_part k _ ((k : Rat)⁻¹) (fun j h1 h2 => by
        simp only [onCells, hook]; repeat' split
        all_goals first | omega | rfl | (exfalso; simp_all) | grind)]
      simp only [onCells, hook, colVal]
      repeat' split
      all_goals first | omega | grind

/-- **The hook has total zero.** -/
theorem hook_total (k : Nat) (hk : 1 ≤ k) : total (k + 2) (hook k) = 0 := by
  have e : total (k + 2) (hook k) = sumTo (k + 2) (fun a => rowOf (k + 2) (hook k) a) := rfl
  rw [e, three_part k _ ((k : Rat)⁻¹) (fun j h1 h2 => by
    rw [hook_row k hk j (by omega)]; simp only [rowVal]; repeat' split
    all_goals first | omega | rfl | (exfalso; simp_all) | grind)]
  rw [hook_row k hk 0 (by omega), hook_row k hk (k + 1) (by omega)]
  have := k_inv k hk
  simp only [rowVal]
  repeat' split
  all_goals first | omega | grind

/-- **`G (hook k)` vanishes on every cell.** -/
theorem hook_G_zero (k : Nat) (hk : 1 ≤ k) (a' b' : Nat) (hab : a' ≤ b') (hb : b' < k + 2) :
    G (k + 2) (hook k) a' b' = 0 := by
  rw [G_eq _ _ _ _ (by omega) hb, hook_total k hk, hook_row k hk a' (by omega),
    hook_col k hk b' hb]
  simp only [rowVal, colVal, onCells, hook]
  repeat' split
  all_goals first | omega | grind

/-- **The hook is a null direction of `σ₂` on the cells:** it pairs to zero with every table. -/
theorem hook_null (k : Nat) (hk : 1 ≤ k) (w : Grid) : pair (k + 2) (hook k) w = 0 := by
  simp only [pair]
  apply sumTo_zero
  intro a' ha'
  apply sumTo_zero
  intro b' hb'
  by_cases h : a' ≤ b'
  · rw [hook_G_zero k hk a' b' h hb']; grind
  · simp only [onCells, h, ↓reduceIte]; grind

/-- The hook is not zero. -/
theorem hook_ne_zero (k : Nat) : hook k 0 0 = 1 := by simp [hook]

end Obelisk.Readings.CellPermanent
