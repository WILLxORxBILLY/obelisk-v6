import Obelisk.Readings.IntervalCochains
import Obelisk.Readings.Games.Split

/-!
# Reading: games on the boundary's intervals — the cyclic part is the cohomology obstruction

Lean core only. Adds nothing beyond the payoff tables of `Obelisk.Readings.Games.Split` and the
interval 1-cochain complex of `Obelisk.Readings.IntervalCochains`, joining the two readings.
Read a game table on `n` strategies as a 1-cochain on the simplex of `n` points
(`IntervalCochains`: tables on the boundary's points are 1-cochains, gradients are coboundaries).

* `flat_iff_cyc_zero`: a table is flat (every triangle sum vanishes, `IntervalCochains`) exactly
  when its cyclic part vanishes.
* `sub_cyc_coboundary`: a table minus its cyclic part is the coboundary of its rating. So the
  cyclic part is a representative of the table modulo coboundaries, and it is zero exactly when
  the table is flat.
* `cyc_flat_iff_zero`: a zero-sum table's cyclic part is flat only if it is zero.
-/
namespace Obelisk.Games
open Obelisk

theorem flat_iff_cyc_zero (n : Nat) (hn : 0 < n) (G : Nat → Nat → Rat) :
    (∀ i j k, i < n → j < n → k < n → G i j + G j k + G k i = 0) ↔
      ∀ i j, i < n → j < n → cyc n G i j = 0 :=
  (IntervalCochains.gradient_iff_triangles n G).trans (gradient_iff_cyc_zero n G hn)

theorem sub_cyc_coboundary (n : Nat) (G : Nat → Nat → Rat) (i j : Nat) :
    G i j - cyc n G i j = rating n G i - rating n G j := by
  simp only [cyc]; grind

/-- The rating of a zero-sum table's cyclic part is zero. -/
theorem rating_cyc (n : Nat) (hn : 0 < n) (G : Nat → Nat → Rat) (h : ∀ i j, G i j + G j i = 0)
    (i : Nat) : rating n (cyc n G) i = 0 := by
  simp only [rating]; rw [cyc_row_zero n G hn h i]; grind

theorem cyc_flat_iff_zero (n : Nat) (hn : 0 < n) (G : Nat → Nat → Rat)
    (h : ∀ i j, G i j + G j i = 0) :
    (∀ i j k, i < n → j < n → k < n → cyc n G i j + cyc n G j k + cyc n G k i = 0) ↔
      ∀ i j, i < n → j < n → cyc n G i j = 0 := by
  rw [flat_iff_cyc_zero n hn (cyc n G)]
  have e : ∀ i j, cyc n (cyc n G) i j = cyc n G i j := by
    intro i j
    show cyc n G i j - (rating n (cyc n G) i - rating n (cyc n G) j) = cyc n G i j
    rw [rating_cyc n hn G h i, rating_cyc n hn G h j]; grind
  constructor
  · intro hc i j hi hj; rw [← e i j]; exact hc i j hi hj
  · intro hc i j hi hj; rw [e i j]; exact hc i j hi hj

end Obelisk.Games
