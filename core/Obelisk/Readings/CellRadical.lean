import Obelisk.Readings.CellPermanent

/-!
# Reading: the null directions of `σ₂` on the cells

Lean core only. Continues `Obelisk/Readings/CellPermanent.lean`, which adds the permanent's
second-order term `σ₂` and proves that `hook k` is a null direction of it on the cells.

**Proved here, for every `n = k + 2` with `k ≥ 1`:**
* `radical_eq_hook`: let `v` be a table on the cells with total zero that pairs to zero with every
  table on the cells of total zero. Then `v` is a multiple of `hook k` on the cells.
* `hook_radical`: conversely, every multiple of `hook k` pairs to zero with every table.
* `topRow_null`, `topRow_total`: the row of cells nearest `A`, with `−k` at `(0, 0)` and `1` at the
  other cells of that row, pairs to zero with every table, and its total is `1`.
* `null_eq_topRow_hook`: if `v` pairs to zero with every table, then on the cells
  `v = total(v) · topRow k + s · hook k` for some `s`.

So, on tables of total zero on the cells, the null directions of `σ₂` are exactly the multiples of
the hook. Over all tables on the cells there are exactly two independent null directions, `topRow`
and `hook`. The mirror of `topRow`, the column of cells on the cylinder, is
`topRow + k · hook` on the cells (read off the two definitions; not stated as a theorem). On the
full `n × n` square there is none.

**How.** A null `v` has the same kernel sum `G` at every cell (`G_const`), so by
inclusion–exclusion (`G_eq`) its value at `(a, b)` is a function of the radial level plus a
function of the vertical level. The row and column sums then give two linear recursions
(`E1`, `E2`), whose solutions with total zero are the multiples of the hook (`seq_solve`).
-/
namespace Obelisk.Readings.CellPermanent

open Obelisk Obelisk.EndpointKernel

/-! ## Sum tools -/

theorem sumTo_congr (m : Nat) (f g : Nat → Rat) (h : ∀ i, i < m → f i = g i) :
    sumTo m f = sumTo m g := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sumTo, sumTo, ih (fun i hi => h i (by omega)), h m (by omega)]

theorem sumTo_mul (m : Nat) (s : Rat) (f : Nat → Rat) :
    sumTo m (fun i => s * f i) = s * sumTo m f := by
  induction m with
  | zero => simp only [sumTo]; grind
  | succ m ih => simp only [sumTo]; rw [ih]; grind

/-- Sum of `f` over `a ≤ b` for `a < n`: the first `b + 1` terms. -/
theorem sum_le (n b : Nat) (hb : b < n) (f : Nat → Rat) :
    sumTo n (fun a => if a ≤ b then f a else 0) = sumTo (b + 1) f := by
  rw [truncate_sum _ (b + 1) n (by omega) (fun i h1 _ => by
    have : ¬ i ≤ b := by omega
    simp only [this, ↓reduceIte])]
  exact sumTo_congr _ _ _ (fun i hi => by
    have : i ≤ b := by omega
    simp only [this, ↓reduceIte])

/-- Sum of `f` over `a ≤ b < n`. -/
theorem sum_ge (n a : Nat) (ha : a ≤ n) (f : Nat → Rat) :
    sumTo n (fun b => if a ≤ b then f b else 0) = sumTo n f - sumTo a f := by
  induction n with
  | zero =>
    have : a = 0 := by omega
    subst this; simp only [sumTo]; grind
  | succ n ih =>
    by_cases h : a ≤ n
    · rw [sumTo, ih h, sumTo]; simp only [h, ↓reduceIte]; grind
    · have : a = n + 1 := by omega
      subst this
      rw [sumTo_zero _ _ (fun i hi => by
        have : ¬ n + 1 ≤ i := by omega
        simp only [this, ↓reduceIte])]
      grind

/-! ## Linearity of `pair` in its second argument, and unit tables -/

/-- The table with a `1` at `(a, b)` and `0` elsewhere. -/
def unit (a b : Nat) : Grid := fun x y => if x = a ∧ y = b then 1 else 0

theorem pair_sub (n : Nat) (v w₁ w₂ : Grid) :
    pair n v (fun x y => w₁ x y - w₂ x y) = pair n v w₁ - pair n v w₂ := by
  simp only [pair]
  rw [sumTo_sub]
  apply sumTo_congr; intro a _
  rw [sumTo_sub]
  apply sumTo_congr; intro b _
  simp only [onCells]; split <;> grind

theorem total_sub (n : Nat) (w₁ w₂ : Grid) :
    total n (fun x y => w₁ x y - w₂ x y) = total n w₁ - total n w₂ := by
  simp only [total]
  rw [sumTo_sub]
  apply sumTo_congr; intro a _
  rw [sumTo_sub]
  apply sumTo_congr; intro b _
  simp only [onCells]; split <;> grind

theorem pair_unit (n : Nat) (v : Grid) (a b : Nat) (hab : a ≤ b) (hb : b < n) :
    pair n v (unit a b) = G n v a b := by
  simp only [pair]
  have inner (a' : Nat) : sumTo n (fun b' => onCells (unit a b) a' b' * G n v a' b') =
      if a' = a then G n v a b else 0 := by
    by_cases h : a' = a
    · subst h
      rw [sumTo_single n b _ hb (fun i _ hne => by simp [onCells, unit, hne])]
      simp [onCells, unit, hab]
    · rw [sumTo_zero _ _ (fun i _ => by simp [onCells, unit, h])]
      simp [h]
  simp only [inner]
  rw [sumTo_single n a _ (by omega) (fun i _ hne => by simp [hne])]
  simp

theorem total_unit (n : Nat) (a b : Nat) (hab : a ≤ b) (hb : b < n) : total n (unit a b) = 1 := by
  simp only [total]
  have inner (a' : Nat) : sumTo n (fun b' => onCells (unit a b) a' b') = if a' = a then 1 else 0 := by
    by_cases h : a' = a
    · subst h
      rw [sumTo_single n b _ hb (fun i _ hne => by simp [onCells, unit, hne])]
      simp [onCells, unit, hab]
    · rw [sumTo_zero _ _ (fun i _ => by simp [onCells, unit, h])]
      simp [h]
  simp only [inner]
  rw [sumTo_single n a _ (by omega) (fun i _ hne => by simp [hne])]
  simp

/-- `v` pairs to zero with every table on the cells of total zero. -/
def Null (n : Nat) (v : Grid) : Prop := ∀ w, total n w = 0 → pair n v w = 0

/-- **A null table has the same kernel sum at every cell.** -/
theorem G_const (n : Nat) (v : Grid) (hv : Null n v) (a b : Nat) (hab : a ≤ b) (hb : b < n) :
    G n v a b = G n v 0 0 := by
  have ht : total n (fun x y => unit a b x y - unit 0 0 x y) = 0 := by
    rw [total_sub, total_unit n a b hab hb, total_unit n 0 0 (by omega) (by omega)]; grind
  have := hv _ ht
  rw [pair_sub, pair_unit n v a b hab hb, pair_unit n v 0 0 (by omega) (by omega)] at this
  grind

/-! ## The two recursions -/

/-- Column sums are the sum over `a ≤ b`. -/
theorem colOf_eq (n : Nat) (v : Grid) (b : Nat) (hb : b < n) :
    colOf n v b = sumTo (b + 1) (fun a => v a b) := by
  simp only [colOf, onCells]
  exact sum_le n b hb (fun a => v a b)

/-- Row sums are the sum over `a ≤ b < n`. -/
theorem rowOf_eq (n : Nat) (v : Grid) (a : Nat) (ha : a ≤ n) :
    rowOf n v a = sumTo n (v a) - sumTo a (v a) := by
  simp only [rowOf, onCells]
  exact sum_ge n a ha (v a)

/-- Total = sum of the column sums. -/
theorem total_eq_cols (n : Nat) (v : Grid) : total n v = sumTo n (fun b => colOf n v b) := by
  simp only [total, colOf]
  exact prefix_transpose (onCells v) n n

/-- **Pure sequence algebra.** Solutions of the two recursions with total zero. -/
theorem seq_solve (k : Nat) (hk : 1 ≤ k) (F Gs : Nat → Rat) (κ : Rat)
    (E1 : ∀ b, b < k + 2 → (b : Rat) * Gs b + sumTo (b + 1) F = 0)
    (E2 : ∀ a, a < k + 2 →
      ((k : Rat) + 1 - a) * F a + sumTo (k + 2) Gs - sumTo a Gs + κ = 0)
    (E3 : sumTo (k + 2) Gs = 0) :
    F 0 = 0 ∧ Gs 0 = -(k : Rat) * Gs 1 ∧
    (∀ j, 1 ≤ j → j ≤ k → Gs j = Gs 1 ∧ F j = -Gs 1) ∧
    Gs (k + 1) = 0 ∧ F (k + 1) = (k : Rat) * Gs 1 := by
  have F0 : F 0 = 0 := by
    have := E1 0 (by omega); simp only [sumTo] at this; push_cast at this; grind
  -- consecutive differences
  have D1 (m : Nat) (hm : m + 1 < k + 2) :
      ((m : Rat) + 1) * Gs (m + 1) - (m : Rat) * Gs m + F (m + 1) = 0 := by
    have e1 := E1 (m + 1) hm
    have e0 := E1 m (by omega)
    rw [show sumTo (m + 1 + 1) F = sumTo (m + 1) F + F (m + 1) from rfl] at e1
    push_cast at e1
    grind
  have D2 (a : Nat) (ha : a + 1 < k + 2) :
      ((k : Rat) + 1 - a) * F a - ((k : Rat) - a) * F (a + 1) + Gs a = 0 := by
    have e0 := E2 a (by omega)
    have e1 := E2 (a + 1) ha
    rw [show sumTo (a + 1) Gs = sumTo a Gs + Gs a from rfl] at e1
    push_cast at e1
    grind
  -- induction on the middle levels
  have mid : ∀ j, 1 ≤ j → j ≤ k → Gs j = (Gs 1) ∧ F j = -(Gs 1) := by
    intro j hj1 hjk
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases j0 : j = 0
      · subst j0
        have d := D1 0 (by omega)
        push_cast at d
        refine ⟨rfl, by grind⟩
      · obtain ⟨gj, fj⟩ := ih (by omega) (by omega)
        have d1 := D1 j (by omega)
        have d2 := D2 j (by omega)
        have key : (((k : Rat) - j) * ((j : Rat) + 1)) * (Gs (j + 1) - (Gs 1)) = 0 := by grind
        have pos1 : (0 : Rat) < (k : Rat) - j := by
          have : (j : Rat) + 1 ≤ k := by exact_mod_cast hjk
          grind
        have pos2 : (0 : Rat) < (j : Rat) + 1 := by
          have : (0 : Rat) ≤ j := by exact_mod_cast Nat.zero_le j
          grind
        rcases Rat.mul_eq_zero.mp key with h | h
        · rcases Rat.mul_eq_zero.mp h with h' | h' <;> grind
        · refine ⟨by grind, by grind⟩
  have F1 := (mid 1 (by omega) (by omega)).2
  have G0 : Gs 0 = -(k : Rat) * (Gs 1) := by
    have d := D2 0 (by omega)
    push_cast at d
    grind
  -- κ and the last level
  have SGk : sumTo (k + 1) Gs = 0 := by
    rw [sumTo_shift, sumTo_const k _ (Gs 1) (fun j hj => (mid (j + 1) (by omega) (by omega)).1), G0]
    grind
  have Glast : Gs (k + 1) = 0 := by
    have := E3; rw [sumTo, SGk] at this; grind
  have Flast : F (k + 1) = (k : Rat) * (Gs 1) := by
    have d := D1 k (by omega)
    rw [Glast, (mid k hk (Nat.le_refl k)).1] at d
    grind
  exact ⟨F0, G0, mid, Glast, Flast⟩

/-! ## The radical is the hook -/

/-- **On tables of total zero on the cells, a null direction of `σ₂` is a multiple of the hook.** -/
theorem radical_eq_hook (k : Nat) (hk : 1 ≤ k) (v : Grid) (hv : Null (k + 2) v)
    (ht : total (k + 2) v = 0) :
    ∃ s : Rat, ∀ a b, a ≤ b → b < k + 2 → v a b = s * hook k a b := by
  -- the two level functions
  let F : Nat → Rat := fun a => G (k + 2) v 0 0 - total (k + 2) v + rowOf (k + 2) v a
  let Gs : Nat → Rat := fun b => colOf (k + 2) v b
  have rep (a b : Nat) (hab : a ≤ b) (hb : b < (k + 2)) : v a b = F a + Gs b := by
    have h1 := G_eq (k + 2) v a b (by omega) hb
    have h2 := G_const (k + 2) v hv a b hab hb
    simp only [onCells, hab, ↓reduceIte] at h1
    simp only [F, Gs]; grind
  have E1 : ∀ b, b < (k + 2) → (b : Rat) * Gs b + sumTo (b + 1) F = 0 := by
    intro b hb
    have e := colOf_eq (k + 2) v b hb
    rw [sumTo_congr (b + 1) (fun a => v a b) (fun a => F a + Gs b)
      (fun a ha => rep a b (by omega) hb)] at e
    rw [sum_add, sumTo_const (b + 1) (fun _ => Gs b) (Gs b) (fun _ _ => rfl)] at e
    push_cast at e
    simp only [Gs] at e ⊢
    grind
  have E2 : ∀ a, a < (k + 2) →
      ((k : Rat) + 1 - a) * F a + sumTo (k + 2) Gs - sumTo a Gs + (G (k + 2) v 0 0 - total (k + 2) v) = 0 := by
    intro a ha
    have e : rowOf (k + 2) v a = sumTo (k + 2) (fun b => if a ≤ b then F a + Gs b else 0) := by
      simp only [rowOf, onCells]
      apply sumTo_congr; intro b hb
      by_cases h : a ≤ b
      · simp only [h, ↓reduceIte]; exact rep a b h hb
      · simp only [h, ↓reduceIte]
    have split : sumTo (k + 2) (fun b => if a ≤ b then F a + Gs b else 0) =
        sumTo (k + 2) (fun b => if a ≤ b then F a else 0) + sumTo (k + 2) (fun b => if a ≤ b then Gs b else 0) := by
      rw [← sum_add]; apply sumTo_congr; intro b _; split <;> grind
    rw [split, sum_ge (k + 2) a (by omega), sum_ge (k + 2) a (by omega),
      sumTo_const (k + 2) (fun _ => F a) (F a) (fun _ _ => rfl),
      sumTo_const a (fun _ => F a) (F a) (fun _ _ => rfl)] at e
    push_cast at e
    simp only [F] at e ⊢
    grind
  have E3 : sumTo (k + 2) Gs = 0 := by
    have := total_eq_cols (k + 2) v; simp only [Gs]; grind
  obtain ⟨F0, G0, mid, Glast, Flast⟩ := seq_solve k hk F Gs (G (k + 2) v 0 0 - total (k + 2) v) E1 E2 E3
  refine ⟨-(k : Rat) * Gs 1, ?_⟩
  intro a b hab hb
  rw [rep a b hab hb]
  have ki := k_inv k hk
  simp only [hook]
  by_cases a0 : a = 0
  · subst a0
    by_cases b0 : b = 0
    · subst b0; simp; grind
    · by_cases bk : b ≤ k
      · rw [(mid b (by omega) bk).1, F0]; simp [b0, bk]; grind
      · have : b = k + 1 := by omega
        subst this; rw [F0, Glast]; simp; grind
  · by_cases bl : b = k + 1
    · subst bl
      by_cases ak : a ≤ k
      · rw [(mid a (by omega) ak).2, Glast]
        have : 1 ≤ a := by omega
        simp [a0, this, ak]; grind
      · have : a = k + 1 := by omega
        subst this; rw [Flast, Glast]; simp; grind
    · rw [(mid a (by omega) (by omega)).2, (mid b (by omega) (by omega)).1]
      have : ¬ (b = k + 1) := bl
      simp [a0, this]; grind

/-- **Conversely, every multiple of the hook is null.** -/
theorem hook_radical (k : Nat) (hk : 1 ≤ k) (s : Rat) (w : Grid) :
    pair (k + 2) (fun a b => s * hook k a b) w = 0 := by
  have hG (a' b' : Nat) : G (k + 2) (fun a b => s * hook k a b) a' b' = s * G (k + 2) (hook k) a' b' := by
    simp only [G]
    rw [← sumTo_mul]; apply sumTo_congr; intro a _
    rw [← sumTo_mul]; apply sumTo_congr; intro b _
    split <;> grind
  have h0 := hook_null k hk w
  simp only [pair] at h0 ⊢
  simp only [hG]
  have e : ∀ a', sumTo (k + 2) (fun b' => onCells w a' b' * (s * G (k + 2) (hook k) a' b')) =
      s * sumTo (k + 2) (fun b' => onCells w a' b' * G (k + 2) (hook k) a' b') := by
    intro a'; rw [← sumTo_mul]; apply sumTo_congr; intro b _; grind
  simp only [e]
  rw [sumTo_mul, h0]; grind

/-! ## Over all tables on the cells: two null directions

Without the condition of total zero there is one more null direction: the row of cells nearest
`A`, with `−k` at the corner `(0, 0)` and `1` at every other cell of that row. Its total is `1`.
So the null directions of `σ₂` on all tables on the cells are exactly the combinations of
`topRow k` and `hook k`. -/

/-- The second null direction, for `n = k + 2` levels: the row of cells nearest `A`. -/
def topRow (k : Nat) : Grid := fun a b => if a = 0 then (if b = 0 then -(k : Rat) else 1) else 0

theorem topRow_row (k : Nat) (a : Nat) :
    rowOf (k + 2) (topRow k) a = if a = 0 then 1 else 0 := by
  simp only [rowOf]
  by_cases a0 : a = 0
  · subst a0
    rw [three_part k _ 1 (fun j h1 h2 => by
      simp only [onCells, topRow]; repeat' split
      all_goals first | omega | rfl | (exfalso; simp_all) | grind)]
    simp only [onCells, topRow]
    repeat' split
    all_goals first | omega | grind
  · rw [sumTo_zero _ _ (fun j _ => by simp [onCells, topRow, a0])]
    simp [a0]

theorem topRow_col (k : Nat) (b : Nat) :
    colOf (k + 2) (topRow k) b = if b = 0 then -(k : Rat) else 1 := by
  simp only [colOf]
  rw [sumTo_single (k + 2) 0 _ (by omega) (fun i _ hne => by simp [onCells, topRow, hne])]
  simp only [onCells, topRow]
  repeat' split
  all_goals first | omega | grind

/-- **The top row has total one.** -/
theorem topRow_total (k : Nat) : total (k + 2) (topRow k) = 1 := by
  have e : total (k + 2) (topRow k) = sumTo (k + 2) (fun a => rowOf (k + 2) (topRow k) a) := rfl
  rw [e, sumTo_single (k + 2) 0 _ (by omega) (fun i _ hne => by rw [topRow_row]; simp [hne])]
  rw [topRow_row]; simp

/-- **`G (topRow k)` vanishes on every cell.** -/
theorem topRow_G_zero (k : Nat) (a' b' : Nat) (hab : a' ≤ b') (hb : b' < k + 2) :
    G (k + 2) (topRow k) a' b' = 0 := by
  rw [G_eq _ _ _ _ (by omega) hb, topRow_total, topRow_row, topRow_col k b']
  simp only [onCells, topRow]
  repeat' split
  all_goals first | omega | grind

/-- **The top row is a null direction of `σ₂` on the cells:** it pairs to zero with every table. -/
theorem topRow_null (k : Nat) (w : Grid) : pair (k + 2) (topRow k) w = 0 := by
  simp only [pair]
  apply sumTo_zero
  intro a' ha'
  apply sumTo_zero
  intro b' hb'
  by_cases h : a' ≤ b'
  · rw [topRow_G_zero k a' b' h hb']; grind
  · simp only [onCells, h, ↓reduceIte]; grind

/-- `G` is linear: `G (v − c·u) = G v − c·G u`. -/
theorem G_sub_smul (n : Nat) (v u : Grid) (c : Rat) (a' b' : Nat) :
    G n (fun a b => v a b - c * u a b) a' b' = G n v a' b' - c * G n u a' b' := by
  simp only [G]
  rw [← sumTo_mul, sumTo_sub]; apply sumTo_congr; intro a _
  rw [← sumTo_mul, sumTo_sub]; apply sumTo_congr; intro b _
  split <;> grind

theorem total_sub_smul (n : Nat) (v u : Grid) (c : Rat) :
    total n (fun a b => v a b - c * u a b) = total n v - c * total n u := by
  simp only [total]
  rw [← sumTo_mul, sumTo_sub]; apply sumTo_congr; intro a _
  rw [← sumTo_mul, sumTo_sub]; apply sumTo_congr; intro b _
  simp only [onCells]; split <;> grind

/-- **Over all tables on the cells, the null directions of `σ₂` are exactly the combinations of
the top row and the hook.** If `v` pairs to zero with every table, then on the cells
`v = total(v) · topRow k + s · hook k` for some `s`. -/
theorem null_eq_topRow_hook (k : Nat) (hk : 1 ≤ k) (v : Grid)
    (hv : ∀ w, pair (k + 2) v w = 0) :
    ∃ s : Rat, ∀ a b, a ≤ b → b < k + 2 →
      v a b = total (k + 2) v * topRow k a b + s * hook k a b := by
  let c := total (k + 2) v
  let u : Grid := fun a b => v a b - c * topRow k a b
  have hu : Null (k + 2) u := by
    intro w _
    have e : pair (k + 2) u w = pair (k + 2) v w - c * pair (k + 2) (topRow k) w := by
      simp only [pair, u, G_sub_smul]
      rw [← sumTo_mul, sumTo_sub]; apply sumTo_congr; intro a _
      rw [← sumTo_mul, sumTo_sub]; apply sumTo_congr; intro b _
      grind
    rw [e, hv w, topRow_null]; grind
  have ht : total (k + 2) u = 0 := by
    simp only [u]; rw [total_sub_smul, topRow_total]; simp only [c]; grind
  obtain ⟨s, hs⟩ := radical_eq_hook k hk u hu ht
  refine ⟨s, fun a b hab hb => ?_⟩
  have := hs a b hab hb
  simp only [u] at this
  grind

/-- The top row has total one and the hook total zero, so the two are independent. -/
theorem topRow_hook_independent (k : Nat) (hk : 1 ≤ k) :
    total (k + 2) (topRow k) = 1 ∧ total (k + 2) (hook k) = 0 :=
  ⟨topRow_total k, hook_total k hk⟩

end Obelisk.Readings.CellPermanent
