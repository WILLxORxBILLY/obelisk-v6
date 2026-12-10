import ObeliskV6.Bridges.ManyCells

/-!
# The area law on two cells: a cell's entropy is half the number of independent words crossing
# the cut

Lean core only. Gaussian-integer matrices of `Bridges.ManyCells`; closed by `decide`.

For a Lagrangian subgroup `L` of the two-cell words and a sign choice, `ManyCells.fourP L e e'` is
`4P` with `P` the joint fixed direction (`stabiliser_rank_one`). Its reduction to the first cell is
`ρ₁ = tr₂ P` (`red1`, computed on `4P`); the purity is `tr ρ₁² = purity16 / 16`.

Proved:
* `cell_purity`: for all 15 Lagrangian subgroups and all 4 sign choices, one cell has purity `1`
  for the 9 product subgroups and `½` for the 6 entangled ones. With
  `Analysis.Information.ScaleAndArea` (purity `1` ⇒ entropy `0`, purity `½` ⇒ entropy `log 2`): the
  cell's entropy is `0` or exactly one bit.
* `crossing_count`: the words of `L` that live on one cell alone form a subgroup `L₁` (and `L₂` for
  the other); `|L₁| = |L₂| = 2` for the product subgroups and `|L₁| = |L₂| = 1` for the entangled
  ones. So the cell's entropy in bits is `(dim L − dim L₁ − dim L₂)/2`: **half the number of
  independent words that cross the cut** (`0` crossing words for a product, `2` for an entangled
  pair such as `⟨XX, ZZ⟩`). This is the stabiliser area law at two cells; note the factor `½`: the
  entropy is half the crossing count, not the count itself.
-/
namespace ObeliskV6.Bridges.Information.AreaLaw

open ObeliskV6.Bridges.ManyCells

def normSq (x : GI) : Int := x.1 * x.1 + x.2 * x.2

/-- Entry `(a, b)` of `tr₂ M` (the first cell is the major index of the Kronecker product). -/
def red1 (M : GMat) (a b : Nat) : GI :=
  gadd ((M.getD (2 * a) []).getD (2 * b) (0, 0)) ((M.getD (2 * a + 1) []).getD (2 * b + 1) (0, 0))

/-- `16 · tr ρ₁²` for `ρ₁ = tr₂(4P)/4`. -/
def purity16 (L : List Nat) (e e' : Bool) : Int :=
  normSq (red1 (fourP L e e') 0 0) + normSq (red1 (fourP L e e') 0 1) +
    normSq (red1 (fourP L e e') 1 0) + normSq (red1 (fourP L e e') 1 1)

/-- **One cell has purity `1` (product) or `½` (entangled).** -/
theorem cell_purity :
    lagrangians.all (fun L => bools.all fun e => bools.all fun e' =>
      purity16 L e e' == if isProduct L then 16 else 8) = true := by decide +kernel

/-- Words living on the first cell alone, and on the second alone. -/
def onFirst (L : List Nat) : List Nat := L.filter fun v => !(a2 v) && !(b2 v)
def onSecond (L : List Nat) : List Nat := L.filter fun v => !(a1 v) && !(b1 v)

/-- **The crossing count.** -/
theorem crossing_count :
    lagrangians.all (fun L =>
      if isProduct L then (onFirst L).length == 2 && (onSecond L).length == 2
      else (onFirst L).length == 1 && (onSecond L).length == 1) = true := by decide +kernel

end ObeliskV6.Bridges.Information.AreaLaw
