import Obelisk.SwapFields

/-!
# Reading: the 2 × 2 permanent puts the two fields on either side of the boundary

Lean core only. **This file adds two things the invariants do not give:** the permanent of a
2 × 2 table, and a length `r` for a pair of profiles `(p, q)`, through `p² + q² = r²`.

**The table.** On two setpoint levels, a table `t` with total zero has three directions:
* `s`: the unit square `[[1, −1], [−1, 1]]`, which moves weight from one pairing to the other
  (`Obelisk.Pairs`, `Obelisk.EndpointKernel`);
* `p`: a row profile; `q`: a column profile. These are what the totals see.

`table2 s p q = [[s + p + q, −s + p − q], [−s − p + q, s − p − q]]`.

**Proved, in any commutative ring:**
1. `perm_table2`: `perm(J + t) = 2 + 2(s² − p² − q²)`, with `J` the all-ones table. The square
   raises the permanent; the profiles lower it. No rescaling is chosen.

**Read on a point of a meridian** (`h = 1 − s`, `r² = p² + q²`), any ordered ring:
2. `permAt`: the permanent as a field on points, `2 + 2((1 − h)² − r²)`.
3. `perm_interior`, `perm_boundary`, `perm_exterior`: on the half-space (`r ≥ 0`,
   `h ≤ 1`), the permanent is above 2 exactly in the interior `r < 1 − h`, equal to 2 exactly on
   the boundary `r = 1 − h`, and below 2 exactly outside.
4. `permAt_swap`: `permAt − 2` is an odd field under the swap `Φ` of `Obelisk/Geometry.lean`.
   So by `Obelisk.SwapFields.odd_vanishes_on_boundary` it is zero wherever the two setpoints
   coincide, and the swap exchanges "above 2" with "below 2".
5. `perm_axis`: on the axis (`p = q = 0`) only the square is present, and `perm(J + t) = 2 + 2s²`.

*Reading (not proved):* the point `A` is `J`, the boundary is the level set `perm = 2`, the
interior is where the square (the swap of pairings) dominates, the exterior is where the totals
dominate. For `n` levels the same split holds at second order, `σ₂ = ½(|Z|² − (n − 1)|W|²)`
(`ObeliskV6.Tables.Q_formula`). Its slope, `√(n − 1)` when table entries are counted in units of 1,
is not a property of the boundary: `Obelisk.ScaleGauge` shows every slope is the same boundary in another
unit. Nothing here reaches the terms of degree 3 and up.
-/
namespace Obelisk.Readings.PermanentCone

open Obelisk Lean.Grind

section Table
variable {α : Type} [CommRing α]

/-- Permanent of a 2 × 2 table. -/
def perm2 (a b c d : α) : α := a * d + b * c

/-- The total-zero 2 × 2 table with square `s`, row profile `p`, column profile `q`. -/
def table2 (s p q : α) : α × α × α × α :=
  (s + p + q, -s + p - q, -s - p + q, s - p - q)

/-- **`perm(J + t) = 2 + 2(s² − p² − q²)`.** -/
theorem perm_table2 (s p q : α) :
    perm2 (1 + (table2 s p q).1) (1 + (table2 s p q).2.1)
      (1 + (table2 s p q).2.2.1) (1 + (table2 s p q).2.2.2) =
      2 + 2 * (s ^ 2 - p ^ 2 - q ^ 2) := by
  simp only [perm2, table2]; grind

/-- On the axis only the square is present. -/
theorem perm_axis (s : α) :
    perm2 (1 + (table2 s 0 0).1) (1 + (table2 s 0 0).2.1)
      (1 + (table2 s 0 0).2.2.1) (1 + (table2 s 0 0).2.2.2) = 2 + 2 * s ^ 2 := by
  rw [perm_table2]; grind

end Table

section Point
variable {α Θ : Type} [CommRing α]

/-- The permanent as a field on points: `s = 1 − h`, `p² + q² = r²`. -/
def permAt (pt : Pt α Θ) : α := 2 + 2 * ((1 - pt.h) ^ 2 - pt.r ^ 2)

/-- The dictionary: with `s = 1 − h` and `p² + q² = r²`, the table's permanent is `permAt`. -/
theorem perm_eq_permAt (pt : Pt α Θ) (p q : α) (hr : p ^ 2 + q ^ 2 = pt.r ^ 2) :
    perm2 (1 + (table2 (1 - pt.h) p q).1) (1 + (table2 (1 - pt.h) p q).2.1)
      (1 + (table2 (1 - pt.h) p q).2.2.1) (1 + (table2 (1 - pt.h) p q).2.2.2) = permAt pt := by
  rw [perm_table2]; simp only [permAt]; grind

/-- **`permAt − 2` is odd under the swap.** -/
theorem permAt_swap (pt : Pt α Θ) : permAt (swap pt) - 2 = -(permAt pt - 2) := by
  simp only [permAt, swap]; grind

/-- `permAt − 2` as an odd field in the sense of `Obelisk.SwapFields`. -/
theorem permAt_odd : SwapFields.Odd (fun pt : Pt α Θ => permAt pt - 2) := by
  intro pt; exact permAt_swap pt

end Point

section Order
variable {α Θ : Type}
  [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- For `0 ≤ u, 0 ≤ v`: `v² < u² ↔ v < u`. -/
private theorem sq_lt_sq_iff (u v : α) (hu : 0 ≤ u) (hv : 0 ≤ v) : v ^ 2 < u ^ 2 ↔ v < u := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have huv : u ≤ v := by grind
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left huv hu
    have h2 := OrderedRing.mul_le_mul_of_nonneg_right huv hv
    grind
  · intro h
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left (Std.le_of_lt h) hv
    by_cases hv0 : v = 0
    · subst hv0
      have := OrderedRing.mul_pos (by grind : 0 < u) (by grind : 0 < u)
      grind
    · have h2 := OrderedRing.mul_lt_mul_of_pos_right h (by grind : 0 < u)
      grind

/-- **Interior: the permanent is above 2 exactly where `r < 1 − h`.** -/
theorem perm_interior (pt : Pt α Θ) (hr : 0 ≤ pt.r) (hh : pt.h ≤ 1) :
    2 < permAt pt ↔ pt.r < 1 - pt.h := by
  rw [← sq_lt_sq_iff (1 - pt.h) pt.r (by grind) hr]
  simp only [permAt]
  constructor
  · intro h
    apply Classical.byContradiction; intro hn
    have : (1 - pt.h) ^ 2 - pt.r ^ 2 ≤ 0 := by grind
    have := OrderedRing.mul_le_mul_of_nonneg_left this (by grind : (0 : α) ≤ 2)
    grind
  · intro h
    have : 0 < (1 - pt.h) ^ 2 - pt.r ^ 2 := by grind
    have := OrderedRing.mul_pos (by grind : (0 : α) < 2) this
    grind

/-- **Exterior: the permanent is below 2 exactly where `r > 1 − h`.** -/
theorem perm_exterior (pt : Pt α Θ) (hr : 0 ≤ pt.r) (hh : pt.h ≤ 1) :
    permAt pt < 2 ↔ 1 - pt.h < pt.r := by
  rw [← sq_lt_sq_iff pt.r (1 - pt.h) hr (by grind)]
  simp only [permAt]
  constructor
  · intro h
    apply Classical.byContradiction; intro hn
    have : 0 ≤ (1 - pt.h) ^ 2 - pt.r ^ 2 := by grind
    have := OrderedRing.mul_le_mul_of_nonneg_left this (by grind : (0 : α) ≤ 2)
    grind
  · intro h
    have : 0 < pt.r ^ 2 - (1 - pt.h) ^ 2 := by grind
    have := OrderedRing.mul_pos (by grind : (0 : α) < 2) this
    grind

/-- **Boundary: the permanent is 2 exactly on `r = 1 − h`.** -/
theorem perm_boundary (pt : Pt α Θ) (hr : 0 ≤ pt.r) (hh : pt.h ≤ 1) :
    permAt pt = 2 ↔ pt.r = 1 - pt.h := by
  have i := perm_interior pt hr hh
  have e := perm_exterior pt hr hh
  constructor
  · intro h
    rcases Std.lt_trichotomy pt.r (1 - pt.h) with l | q | g
    · have := i.2 l; grind
    · exact q
    · have := e.2 g; grind
  · intro h
    rcases Std.lt_trichotomy (permAt pt) 2 with l | q | g
    · have := e.1 l; grind
    · exact q
    · have := i.1 g; grind

end Order

end Obelisk.Readings.PermanentCone
