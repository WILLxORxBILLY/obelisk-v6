import Obelisk.Geometry
import lemmas.Lemma1

/-!
# Bridge 1 — Lemma 1's table is one meridian of the two fields

Lean 4 core only. No `sorry`, no `native_decide`, no new axiom.
Imports Will's primitives (`Obelisk.Primitives`, through `Obelisk.Geometry`) and Lemma 1.

**Setup.** Fix one meridian `θ` and `n` depth levels `x 0 < x 1 < … < x (n−1)` with
`0 < x 0` and `x (n−1) = 1`. Only order is used: no distance, no angle, no spacing.
Table entry `(a, b)` is the meridian point

  `gridPt x θ a b = (r = x b, θ, h = 1 − x a)`.

So the row `a` gives the depth below the apex (`1 − h = x a`) and the column `b` gives the
radius (`r = x b`).

**Proved here (every `n`, any levels as above, any ordered ring `α`):**
1. `gridPt_isCell_iff`: entry `(a, b)` is an exterior cell (`IsCell`) ⇔ `a ≤ b`.
   The upper triangle with the diagonal is the exterior cells.
2. `gridPt_onInterface_iff`: entry `(a, b)` is on the cone `Γ` (`OnLateralInterface`) ⇔ `a = b`.
   The diagonal is the boundary.
3. `gridPt_interior_iff`, `gridPt_strictInterior_iff`: entry `(a, b)` is in the interior field
   (`InInterior`, also `InStrictInterior`) ⇔ `b < a`. The lower triangle is the interior.
4. `swap_gridPt`: Geometry's swap `Φ` sends entry `(a, b)` to entry `(b, a)`. The transpose is the swap.
5. `lastColumn_r`, `lastColumn_isCell`, `beyond_cylinder_no_cell`: the last column has `r = 1`;
   every entry in it is a cell; no point with `r > 1` is a cell. The last column is the implied
   cylinder `r = 1` (derived in Geometry from the two-setpoint rule, not typed in).
6. `corner_rim`: entry `(n−1, n−1)` is on the cone and on the cylinder at `h = 0`.
   `sq_at_corner`: every Lemma 1 basis square `sq` has a `1` at this corner.
7. `levels_witness`: the levels `1/2, 1` (n = 2) and `1/4, 1/2, 3/4, 1` (n = 4) over `ℚ` meet the
   hypotheses, so the statements are not empty.

**Lemma 1 on the meridian (proved):** for a field `f` (any `ℤ`-valued function on meridian points),
`table x θ f a b = f (gridPt x θ a b)`.
* `meridian_split`: if the total of the table is zero, `n · table = totals part + hidden part`
  with the hidden part hidden (Lemma 1 (a), `split`). This is Lemma 1 itself, read on the meridian.
* `table_swap`: the table of `f ∘ Φ` is the transpose of the table of `f`.
* `rowSum_swap`, `colSum_swap`: the swap exchanges the row totals and the column totals.
* `hidden_swap_iff`: `f ∘ Φ` has a hidden table ⇔ `f` has a hidden table.
* `split_swap`: the hidden part of `f ∘ Φ` is the transpose of the hidden part of `f`; the same
  for the totals part. So the swap between the fields maps Lemma 1's split to itself.
* `symmetric_field_totals`: if `f ∘ Φ = f` on the grid, its row totals equal its column totals.

**Reading (not proved):** a table is a field sampled on one meridian. Lemma 1's "totals part"
is what the row and column totals see; the "hidden part" is what they do not see.
-/

namespace Obelisk.Bridge

open Obelisk
open Lean.Grind
open Obelisk.Lemma1 (S S_ext rowSum colSum Hidden totals split)

/-! ## The grid points -/

section Grid
variable {α : Type} {Θ : Type} [CommRing α]

/-- Entry `(a, b)` of the table: radius `x b`, depth below the apex `x a`. -/
def gridPt (x : Nat → α) (θ : Θ) (a b : Nat) : Pt α Θ := ⟨x b, θ, 1 - x a⟩

/-- **Transpose = swap.** Geometry's swap `Φ(r, h) = (1 − h, 1 − r)` sends entry `(a, b)` to `(b, a)`. -/
theorem swap_gridPt (x : Nat → α) (θ : Θ) (a b : Nat) :
    swap (gridPt x θ a b) = gridPt x θ b a := by
  simp only [swap, gridPt, Pt.mk.injEq]; grind

/-- The last column has radius `1`. -/
theorem lastColumn_r (x : Nat → α) (θ : Θ) (n a : Nat) (htop : x (n - 1) = 1) :
    (gridPt x θ a (n - 1)).r = 1 := by
  simp only [gridPt]; exact htop

end Grid

section Order
variable {α : Type} {Θ : Type}
  [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- The hypotheses on the levels: strictly increasing below `n`, positive, top level `1`. -/
structure Levels (x : Nat → α) (n : Nat) : Prop where
  pos : 0 < n
  mono : ∀ i j, i < j → j < n → x i < x j
  first : 0 < x 0
  top : x (n - 1) = 1

theorem Levels.le_iff {x : Nat → α} {n : Nat} (L : Levels x n) {a b : Nat}
    (ha : a < n) (hb : b < n) : x a ≤ x b ↔ a ≤ b := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hab
    have := L.mono b a (by omega) ha
    grind
  · intro h
    by_cases e : a = b
    · subst e; grind
    · have := L.mono a b (by omega) hb; grind

theorem Levels.eq_iff {x : Nat → α} {n : Nat} (L : Levels x n) {a b : Nat}
    (ha : a < n) (hb : b < n) : x a = x b ↔ a = b := by
  have h1 := L.le_iff ha hb
  have h2 := L.le_iff hb ha
  constructor
  · intro h; have := h1.1 (by grind); have := h2.1 (by grind); omega
  · intro h; subst h; rfl

theorem Levels.lt_iff {x : Nat → α} {n : Nat} (L : Levels x n) {a b : Nat}
    (ha : a < n) (hb : b < n) : x a < x b ↔ a < b := by
  have h1 := L.le_iff hb ha
  constructor
  · intro h; apply Classical.byContradiction; intro hab
    have := h1.2 (by omega); grind
  · intro h; exact L.mono a b h hb

theorem Levels.pos_at {x : Nat → α} {n : Nat} (L : Levels x n) {a : Nat} (ha : a < n) :
    0 < x a := by
  have h0 := L.first
  by_cases e : a = 0
  · subst e; exact h0
  · have := L.mono 0 a (by omega) ha; grind

theorem Levels.le_one {x : Nat → α} {n : Nat} (L : Levels x n) {a : Nat} (ha : a < n) :
    x a ≤ 1 := by
  have := (L.le_iff ha (show n - 1 < n by have := L.pos; omega)).2 (by omega)
  rw [L.top] at this; exact this

/-- **Upper triangle (with diagonal) = exterior cells.** -/
theorem gridPt_isCell_iff {x : Nat → α} {n : Nat} (L : Levels x n) (θ : Θ) {a b : Nat}
    (ha : a < n) (hb : b < n) : IsCell (gridPt x θ a b) ↔ a ≤ b := by
  rw [isCell_iff_inCellDomain]
  simp only [InCellDomain, gridPt]
  have p := L.pos_at ha; have o := L.le_one ha; have o' := L.le_one hb
  have e := L.le_iff ha hb
  have r : 1 - (1 - x a) = x a := by grind
  rw [r]
  constructor
  · intro h; exact e.1 h.2.2.1
  · intro h; refine ⟨by grind, by grind, e.2 h, o'⟩

/-- **Diagonal = boundary.** Entry `(a, b)` is on the cone `Γ` exactly when `a = b`. -/
theorem gridPt_onInterface_iff {x : Nat → α} {n : Nat} (L : Levels x n) (θ : Θ) {a b : Nat}
    (ha : a < n) (hb : b < n) : OnLateralInterface (gridPt x θ a b) ↔ a = b := by
  simp only [OnLateralInterface, gridPt]
  have p := L.pos_at ha; have o := L.le_one ha
  have e := L.eq_iff ha hb
  have r : 1 - (1 - x a) = x a := by grind
  rw [r]
  constructor
  · intro h; exact e.1 h.2.2.symm
  · intro h; exact ⟨by grind, by grind, (e.2 h).symm⟩

/-- **Lower triangle = interior.** -/
theorem gridPt_interior_iff {x : Nat → α} {n : Nat} (L : Levels x n) (θ : Θ) {a b : Nat}
    (ha : a < n) (hb : b < n) : InInterior (gridPt x θ a b) ↔ b < a := by
  simp only [InInterior, gridPt]
  have p := L.pos_at ha; have o := L.le_one ha; have pb := L.pos_at hb
  have e := L.lt_iff hb ha
  have r : 1 - (1 - x a) = x a := by grind
  rw [r]
  constructor
  · intro h; exact e.1 h.2.2.2
  · intro h; exact ⟨by grind, by grind, by grind, e.2 h⟩

/-- The lower triangle is also off the axis: interior entries are strict-interior points. -/
theorem gridPt_strictInterior_iff {x : Nat → α} {n : Nat} (L : Levels x n) (θ : Θ) {a b : Nat}
    (ha : a < n) (hb : b < n) : InStrictInterior (gridPt x θ a b) ↔ b < a := by
  simp only [InStrictInterior, gridPt]
  have p := L.pos_at ha; have o := L.le_one ha; have pb := L.pos_at hb
  have e := L.lt_iff hb ha
  have r : 1 - (1 - x a) = x a := by grind
  rw [r]
  constructor
  · intro h; exact e.1 h.2.2.2
  · intro h; exact ⟨by grind, by grind, pb, e.2 h⟩

/-- Every entry is in exactly one of: interior (lower), boundary (diagonal), strict exterior (upper). -/
theorem gridPt_trichotomy {x : Nat → α} {n : Nat} (L : Levels x n) (θ : Θ) {a b : Nat}
    (ha : a < n) (hb : b < n) :
    (InInterior (gridPt x θ a b) ↔ b < a) ∧
    (OnLateralInterface (gridPt x θ a b) ↔ a = b) ∧
    (InStrictExterior (gridPt x θ a b) ↔ a < b) := by
  refine ⟨gridPt_interior_iff L θ ha hb, gridPt_onInterface_iff L θ ha hb, ?_⟩
  have c := gridPt_isCell_iff L θ ha hb
  have d := gridPt_onInterface_iff L θ ha hb
  rw [isCell_iff_inCellDomain, inCellDomain_iff_split] at c
  have disj : ∀ p : Pt α Θ, OnLateralInterface p → ¬ InStrictExterior p := by
    intro p h1 h2; simp only [OnLateralInterface, InStrictExterior] at h1 h2; grind
  constructor
  · intro h
    have := c.1 (Or.inr h)
    have : a ≠ b := fun e => disj _ (d.2 e) h
    omega
  · intro h
    rcases c.2 (by omega) with h' | h'
    · have := d.1 h'; omega
    · exact h'

/-- **Last column = implied cylinder.** Every entry of the last column is a cell. -/
theorem lastColumn_isCell {x : Nat → α} {n : Nat} (L : Levels x n) (θ : Θ) {a : Nat}
    (ha : a < n) : IsCell (gridPt x θ a (n - 1)) :=
  (gridPt_isCell_iff L θ ha (by have := L.pos; omega)).2 (by omega)

/-- No point with `r > 1` is a cell: nothing lies past the last column (Geometry's derived cylinder). -/
theorem beyond_cylinder_no_cell (p : Pt α Θ) (hp : 1 < p.r) : ¬ IsCell p := by
  rw [isCell_iff_inCellDomain]; simp only [InCellDomain]; grind

/-- The corner `(n−1, n−1)` is on the cone and on the cylinder, at `h = 0`: the rim. -/
theorem corner_rim {x : Nat → α} {n : Nat} (L : Levels x n) (θ : Θ) :
    OnLateralInterface (gridPt x θ (n - 1) (n - 1)) ∧
    (gridPt x θ (n - 1) (n - 1)).r = 1 ∧ (gridPt x θ (n - 1) (n - 1)).h = 0 := by
  have hn : n - 1 < n := by have := L.pos; omega
  refine ⟨(gridPt_onInterface_iff L θ hn hn).2 rfl, L.top, ?_⟩
  simp only [gridPt]; rw [L.top]; grind

/-- Every Lemma 1 square `sq m i j` (`i, j < m`) has value `1` at the corner `(m, m)`, the rim. -/
theorem sq_at_corner (m i j : Nat) (hi : i < m) (hj : j < m) : Obelisk.Lemma1.sq m i j m m = 1 := by
  simp [Obelisk.Lemma1.sq, Obelisk.Lemma1.ind, show m ≠ i by omega, show m ≠ j by omega]

end Order

/-! ## Non-vacuity: concrete levels over `ℚ` -/

/-- Two levels `1/2, 1`. -/
def lv2 (k : Nat) : Rat := if k = 0 then 1 / 2 else 1

/-- Four levels `1/4, 1/2, 3/4, 1`. -/
def lv4 (k : Nat) : Rat := ((k : Rat) + 1) / 4

theorem levels_witness : Levels lv2 2 ∧ Levels lv4 4 := by
  refine ⟨⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩⟩
  · intro i j hij hj
    have : i = 0 := by omega
    have : j = 1 := by omega
    subst_vars; decide +kernel
  · have h : ∀ j, j < 4 → ∀ i, i < j → lv4 i < lv4 j := by decide +kernel
    intro i j hij hj; exact h j hj i hij

/-! ## Lemma 1 on the meridian -/

section Fields
variable {α : Type} {Θ : Type} [CommRing α]

/-- The table of a field `f` on the meridian `θ`. -/
def table (x : Nat → α) (θ : Θ) (f : Pt α Θ → Int) (a b : Nat) : Int := f (gridPt x θ a b)

/-- Lemma 1's hidden part of `n · t`. -/
def hiddenPart (n : Nat) (t : Nat → Nat → Int) (a b : Nat) : Int :=
  n * t a b - totals (rowSum n t) (colSum n t) a b

/-- **Lemma 1 (a) on the meridian.** If the field's table has total zero, `n · table` is a
totals part plus a hidden part. -/
theorem meridian_split (n : Nat) (x : Nat → α) (θ : Θ) (f : Pt α Θ → Int)
    (h0 : S n (fun a => rowSum n (table x θ f) a) = 0) :
    Hidden n (hiddenPart n (table x θ f)) ∧
    ∀ a b, (n : Int) * table x θ f a b =
      totals (rowSum n (table x θ f)) (colSum n (table x θ f)) a b
        + hiddenPart n (table x θ f) a b := by
  refine ⟨split n _ h0, ?_⟩
  intro a b; simp only [hiddenPart]; omega

/-- **The table of `f ∘ Φ` is the transpose of the table of `f`.** -/
theorem table_swap (x : Nat → α) (θ : Θ) (f : Pt α Θ → Int) (a b : Nat) :
    table x θ (fun p => f (swap p)) a b = table x θ f b a := by
  simp only [table, swap_gridPt]

/-- The swap turns row totals into column totals. -/
theorem rowSum_swap (n : Nat) (x : Nat → α) (θ : Θ) (f : Pt α Θ → Int) (a : Nat) :
    rowSum n (table x θ (fun p => f (swap p))) a = colSum n (table x θ f) a := by
  simp only [rowSum, colSum, table_swap]

/-- The swap turns column totals into row totals. -/
theorem colSum_swap (n : Nat) (x : Nat → α) (θ : Θ) (f : Pt α Θ → Int) (b : Nat) :
    colSum n (table x θ (fun p => f (swap p))) b = rowSum n (table x θ f) b := by
  simp only [rowSum, colSum, table_swap]

/-- `f ∘ Φ` has a hidden table exactly when `f` does. -/
theorem hidden_swap_iff (n : Nat) (x : Nat → α) (θ : Θ) (f : Pt α Θ → Int) :
    Hidden n (table x θ (fun p => f (swap p))) ↔ Hidden n (table x θ f) := by
  simp only [Hidden, rowSum_swap, colSum_swap]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- **The swap maps Lemma 1's split to itself:** the hidden part and the totals part of `f ∘ Φ`
are the transposes of those of `f`. -/
theorem split_swap (n : Nat) (x : Nat → α) (θ : Θ) (f : Pt α Θ → Int) (a b : Nat) :
    hiddenPart n (table x θ (fun p => f (swap p))) a b = hiddenPart n (table x θ f) b a ∧
    totals (rowSum n (table x θ (fun p => f (swap p))))
        (colSum n (table x θ (fun p => f (swap p)))) a b =
      totals (rowSum n (table x θ f)) (colSum n (table x θ f)) b a := by
  simp only [hiddenPart, totals, rowSum_swap, colSum_swap, table_swap]
  constructor <;> omega

/-- A swap-symmetric field has equal row and column totals. -/
theorem symmetric_field_totals (n : Nat) (x : Nat → α) (θ : Θ) (f : Pt α Θ → Int)
    (hsym : ∀ a b, table x θ f b a = table x θ f a b) (a : Nat) :
    rowSum n (table x θ f) a = colSum n (table x θ f) a := by
  simp only [rowSum, colSum]
  exact S_ext (fun b _ => (hsym b a).symm ▸ rfl)

end Fields

end Obelisk.Bridge
