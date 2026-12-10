import Obelisk.Geometry
import ObeliskV6.Tables

/-!
# Join: a grid of setpoint levels on one meridian

Lean core only. Joins `Obelisk` (the invariants) to `ObeliskV6.Tables` (totals and hidden parts
of integer tables).

**The choice this file makes.** It fixes one meridian `θ` and `n` levels
`0 < x 0 < x 1 < … < x (n-1) = 1`, and looks only at the `n × n` points
`gridPt x θ a b = (r = x b, θ, h = 1 - x a)`. The invariants give no grid; the levels are chosen.
Only their order is used: no distance, no angle, no spacing.

**Proved, for every `n`, any such levels, any ordered ring:**
1. `gridPt_isCell_iff`: grid point `(a, b)` is an exterior cell (`IsCell`) ⇔ `a ≤ b`.
2. `gridPt_onInterface_iff`: it is on the boundary (`OnLateralInterface`) ⇔ `a = b`.
3. `gridPt_interior_iff`, `gridPt_strictInterior_iff`: it is in the interior ⇔ `b < a`.
4. `swap_gridPt`: the swap `Φ` of `Obelisk/Geometry.lean` sends `(a, b)` to `(b, a)`.
5. `lastColumn_r`, `lastColumn_isCell`: the points with `b = n - 1` have `r = 1` and are cells.
   (`Obelisk.ImpliedBoundary.no_cell_beyond`: no point with `1 < r` is a cell.)
6. `corner_rim`: `(n-1, n-1)` is on the boundary and has `r = 1`, `h = 0`.
7. `levels_witness`: levels `1/2, 1` and `1/4, 1/2, 3/4, 1` over `ℚ` meet the hypotheses.

**The totals/hidden split on the meridian.** For an integer-valued field `f`, `sample x θ f a b`
is `f` at grid point `(a, b)`.
* `meridian_split`: if the values have total zero, `n ·` them is a totals part plus a hidden part
  (`ObeliskV6.Tables.split`, restated for `sample`).
* `sample_swap`, `rowSum_swap`, `colSum_swap`: composing `f` with `Φ` transposes the values and
  exchanges the two families of totals.
* `hidden_swap_iff`, `split_swap`: the swap maps the hidden part to the hidden part and the totals
  part to the totals part.
* `symmetric_field_totals`: if `f ∘ Φ = f` on the grid, the two families of totals are equal.

**Not proved here.** `ObeliskV6.Tables` works on the full `n × n` square. The exterior cells are
only the half `a ≤ b`. Nothing here restates the split on that half.

Source: obelisk-v6 branch `claude/project-thread-o5s02g`, `ObeliskV6/Bridge/Table.lean`; proofs
unchanged, `table` renamed `sample`, one duplicate theorem removed.
-/

namespace ObeliskV6.Bridges.Meridian

open Obelisk
open Lean.Grind
open ObeliskV6.Tables (S S_ext rowSum colSum Hidden totals split)

/-! ## The grid points -/

section Grid
variable {α : Type} {Θ : Type} [CommRing α]

/-- Grid point `(a, b)`: radius `x b`, depth `x a` below `A`. -/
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

/-- **Diagonal = boundary.** Entry `(a, b)` is on the boundary `Γ` exactly when `a = b`. -/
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

/-- The corner `(n−1, n−1)` is on the boundary and on the cylinder, at `h = 0`: the rim. -/
theorem corner_rim {x : Nat → α} {n : Nat} (L : Levels x n) (θ : Θ) :
    OnLateralInterface (gridPt x θ (n - 1) (n - 1)) ∧
    (gridPt x θ (n - 1) (n - 1)).r = 1 ∧ (gridPt x θ (n - 1) (n - 1)).h = 0 := by
  have hn : n - 1 < n := by have := L.pos; omega
  refine ⟨(gridPt_onInterface_iff L θ hn hn).2 rfl, L.top, ?_⟩
  simp only [gridPt]; rw [L.top]; grind

/-- Every square `ObeliskV6.Tables.sq m i j` (`i, j < m`) has value `1` at the corner `(m, m)`, the rim. -/
theorem sq_at_corner (m i j : Nat) (hi : i < m) (hj : j < m) : ObeliskV6.Tables.sq m i j m m = 1 := by
  simp [ObeliskV6.Tables.sq, ObeliskV6.Tables.ind, show m ≠ i by omega, show m ≠ j by omega]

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

/-! ## The totals/hidden split of `ObeliskV6.Tables` on the meridian -/

section Fields
variable {α : Type} {Θ : Type} [CommRing α]

/-- The values of a field `f` at the grid points of the meridian `θ`. -/
def sample (x : Nat → α) (θ : Θ) (f : Pt α Θ → Int) (a b : Nat) : Int := f (gridPt x θ a b)

/-- The hidden part of `n · t` (`ObeliskV6.Tables.split`). -/
def hiddenPart (n : Nat) (t : Nat → Nat → Int) (a b : Nat) : Int :=
  n * t a b - totals (rowSum n t) (colSum n t) a b

/-- **The split on the meridian.** If the field's values on the grid have total zero, `n ·` them is a
totals part plus a hidden part. -/
theorem meridian_split (n : Nat) (x : Nat → α) (θ : Θ) (f : Pt α Θ → Int)
    (h0 : S n (fun a => rowSum n (sample x θ f) a) = 0) :
    Hidden n (hiddenPart n (sample x θ f)) ∧
    ∀ a b, (n : Int) * sample x θ f a b =
      totals (rowSum n (sample x θ f)) (colSum n (sample x θ f)) a b
        + hiddenPart n (sample x θ f) a b := by
  refine ⟨split n _ h0, ?_⟩
  intro a b; simp only [hiddenPart]; omega

/-- The values of `f ∘ Φ` at the grid points are the transpose of the values of `f`. -/
theorem sample_swap (x : Nat → α) (θ : Θ) (f : Pt α Θ → Int) (a b : Nat) :
    sample x θ (fun p => f (swap p)) a b = sample x θ f b a := by
  simp only [sample, swap_gridPt]

/-- The swap turns row totals into column totals. -/
theorem rowSum_swap (n : Nat) (x : Nat → α) (θ : Θ) (f : Pt α Θ → Int) (a : Nat) :
    rowSum n (sample x θ (fun p => f (swap p))) a = colSum n (sample x θ f) a := by
  simp only [rowSum, colSum, sample_swap]

/-- The swap turns column totals into row totals. -/
theorem colSum_swap (n : Nat) (x : Nat → α) (θ : Θ) (f : Pt α Θ → Int) (b : Nat) :
    colSum n (sample x θ (fun p => f (swap p))) b = rowSum n (sample x θ f) b := by
  simp only [rowSum, colSum, sample_swap]

/-- The grid values of `f ∘ Φ` are hidden exactly when those of `f` are. -/
theorem hidden_swap_iff (n : Nat) (x : Nat → α) (θ : Θ) (f : Pt α Θ → Int) :
    Hidden n (sample x θ (fun p => f (swap p))) ↔ Hidden n (sample x θ f) := by
  simp only [Hidden, rowSum_swap, colSum_swap]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- **The swap maps the split to itself:** the hidden part and the totals part of `f ∘ Φ`
are the transposes of those of `f`. -/
theorem split_swap (n : Nat) (x : Nat → α) (θ : Θ) (f : Pt α Θ → Int) (a b : Nat) :
    hiddenPart n (sample x θ (fun p => f (swap p))) a b = hiddenPart n (sample x θ f) b a ∧
    totals (rowSum n (sample x θ (fun p => f (swap p))))
        (colSum n (sample x θ (fun p => f (swap p)))) a b =
      totals (rowSum n (sample x θ f)) (colSum n (sample x θ f)) b a := by
  simp only [hiddenPart, totals, rowSum_swap, colSum_swap, sample_swap]
  constructor <;> omega

/-- A swap-symmetric field has equal row and column totals. -/
theorem symmetric_field_totals (n : Nat) (x : Nat → α) (θ : Θ) (f : Pt α Θ → Int)
    (hsym : ∀ a b, sample x θ f b a = sample x θ f a b) (a : Nat) :
    rowSum n (sample x θ f) a = colSum n (sample x θ f) a := by
  simp only [rowSum, colSum]
  exact S_ext (fun b _ => (hsym b a).symm ▸ rfl)

end Fields

end ObeliskV6.Bridges.Meridian
