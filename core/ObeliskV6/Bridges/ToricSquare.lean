import ObeliskV6.Bridges.Games.LagrangianSquare
import ObeliskV6.Bridges.Games.SquareCocycle
import ObeliskV6.Bridges.Information.FoldedWall
import ObeliskV6.Bridges.ToricDatum

/-!
# Join: the magic square's spin is two copies of the toric code

Lean core only; the finite statements are closed by `decide`. Joins
`Bridges.Games.SquareCocycle` (the word cocycle on the 16 two-cell words) to
`Bridges.ToricDatum` (the toric code's quadratic form on `ℤ/2 × ℤ/2`).

**The stated choice:** a word `v = a₁ + 2 a₂ + 4 b₁ + 8 b₂` is the pair of cell words
`(a₁, b₁)` and `(a₂, b₂)`.

**Proved.**
* `cell_bijection`: this is a bijection `Fin 16 ≃ K × K`.
* `spin_is_sum`: the diagonal of the word cocycle, which is the topological spin `qN`,
  equals the sum of `toricDatum.qA` on the two cells.
* `symp_is_sum`: the antisymmetrisation of the cocycle, which is `sympN`, equals the sum
  of the polarizations of the two cells.
* `bosonic_vacua`: the identity and the swap lie in the square's bosonic list, they are
  exactly the automorphisms that keep one cell's quadratic form, and exactly two of the
  six graphs are bosonic.

Not built here: the transport of the Hadamard minimal model into the same list.
-/

namespace ObeliskV6.Bridges.ToricSquare

open ObeliskV6.Cocycles.Z2xZ2
open ObeliskV6.Bridges.ManyCells
open ObeliskV6.Bridges.Games.SquareCocycle
open ObeliskV6.Bridges.Games.LagrangianSquare
open ObeliskV6.Bridges.ToricDatum
open ObeliskV6.Bridges.Information.FoldedWall

def k1 (v : Nat) : G := (a1 v, b1 v)

def k2 (v : Nat) : G := (a2 v, b2 v)

def pack (x y : G) : Nat :=
  (if x.1 then 1 else 0) + (if y.1 then 2 else 0) + (if x.2 then 4 else 0) + (if y.2 then 8 else 0)

theorem cell_bijection (v : Fin 16) : pack (k1 v.val) (k2 v.val) = v.val := by
  decide +revert

theorem pack_split_bool (a b c d : Bool) :
    k1 (pack (a, b) (c, d)) = (a, b) ∧ k2 (pack (a, b) (c, d)) = (c, d) := by
  decide +revert

theorem pack_split (x y : G) : k1 (pack x y) = x ∧ k2 (pack x y) = y := by
  cases x with
  | mk a b =>
    cases y with
    | mk c d =>
      simpa using pack_split_bool a b c d

/-- The polarization of one cell, `a₁ b₂ + b₁ a₂`. -/
def polar (x y : G) : Bool := xor (x.1 && y.2) (x.2 && y.1)

theorem spin_is_sum (v : Fin 16) :
    beta v.val v.val =
      ((toricDatum.qA (k1 v.val) + toricDatum.qA (k2 v.val)) % 2 == 1) := by
  decide +revert

theorem symp_is_sum (v w : Fin 16) :
    xor (beta v.val w.val) (beta w.val v.val) =
      xor (polar (k1 v.val) (k1 w.val)) (polar (k2 v.val) (k2 w.val)) := by
  decide +revert

/-- The identity and the swap are bosonic boundaries of the square, and they are the
automorphisms that keep one cell's quadratic form. The other four graphs are not bosonic. -/
theorem bosonic_vacua :
    bosonic.contains (graphOf idK) = true ∧
      bosonic.contains (graphOf swapK) = true ∧
      (auts.filter isometry) = [idK, swapK] ∧
      (auts.filter fun f => bosonic.contains (graphOf f)).length = 2 := by
  decide +kernel

end ObeliskV6.Bridges.ToricSquare
