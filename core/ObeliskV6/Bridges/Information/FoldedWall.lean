import ObeliskV6.Bridges.Information.VacuumWords

/-!
# Join: the two entangled vacua of two cells are the folded walls of the identity and the swap

Lean core only; closed by `decide`. Joins `Bridges.Information.VacuumWords` (the candidates for a
vacuum on two cells) and `Bridges.ManyCells` (the 15 Lagrangian subgroups of the two-cell words,
6 of them bosonic) to the walls between two fields: a wall between two copies of one field,
folded, is a Lagrangian subgroup of the doubled words, and the walls that are invertible are the
graphs of the automorphisms of one cell's words.

**The stated choice.** One cell's words are `K = ℤ/2 × ℤ/2`, written `k = a + 2b` (`a` the `X`
bit, `b` the `Z` bit), with the quadratic form `q(k) = ab` (`Y = XZ` is the one fermionic word).
An automorphism of `K` is given by the images of `X` and of `Z` (`Aut`). Its graph
`{(k, f k)}` is placed on two cells with the first cell's word in `(a₁, b₁)` and the second's in
`(a₂, b₂)` (`graphOf`), the encoding `v = a₁ + 2a₂ + 4b₁ + 8b₂` of `ManyCells`. The quadratic
form on two cells is `q ⊕ q` (`ManyCells.qN`); mod 2 it is also `q ⊕ (−q)`, the form of the
doubled field.

**Proved.**
* `graphs_lagrangian`, `entangled_are_graphs`: the graphs of the 6 automorphisms of `K` are 6
  distinct Lagrangian subgroups, and they are exactly the entangled ones (the other 9 are
  products, `ManyCells.product_lagrangians`). So an entangled joint fixed direction of two cells
  is the same thing as an invertible wall between the two cells.
* `bosonic_count`: 6 of the 15 Lagrangians are bosonic under `q ⊕ q`. `bosonic_products`: 4 of
  the 6 are products (`⟨XI, IX⟩`, `⟨XI, IZ⟩`, `⟨ZI, IX⟩`, `⟨ZI, IZ⟩`).
* `isometries`: the automorphisms that keep `q` are exactly the identity and the swap
  `X ↔ Z` (`O(K, q) = {id, swap}`). `graph_bosonic_iff`: a graph is bosonic exactly for these
  two. `graphOf_id`: the identity's graph is `⟨XX, ZZ⟩` (`{0, 3, 12, 15}`), the folded
  transparent wall. `graphOf_swap`: the swap's graph is `⟨XZ, ZX⟩` (`{0, 6, 9, 15}`), the folded
  wall that exchanges the two dualities, the setpoint swap.
* `bosonic_entangled`: the bosonic entangled Lagrangians are exactly these two graphs.
* `vacua_are_graphs`: of the Lagrangians kept by both symmetries of `VacuumWords` (the swap of
  the two cells and the exchange `X ↔ Z` on every cell), the bosonic ones are exactly the two
  graphs. `exchange_invariant_bosonic`: the exchange alone already picks them out.
  `product_vacuum_fermionic`: the third invariant Lagrangian, `⟨YI, IY⟩`, is fermionic.
* `cell_swap_invariant_bosonic`: the swap of the two cells alone does not: it keeps 4 bosonic
  Lagrangians, the two graphs and the two products `⟨XI, IX⟩`, `⟨ZI, IZ⟩`.

So the two entangled vacua of `VacuumWords` are the two invertible walls a field with words
`(K, q)` has with itself, folded: the transparent wall (`id`) and the duality wall (`X ↔ Z`).

Not built here: the cited correspondence between graph Lagrangians and braided autoequivalences
(Etingof–Nikshych–Ostrik, Kitaev–Kong), the `ℤ/4` winding double, and the overlap table.
-/
namespace ObeliskV6.Bridges.Information.FoldedWall

open ObeliskV6.Bridges.ManyCells ObeliskV6.Bridges.Information.VacuumWords

/-- An automorphism of one cell's words `K`, by the images of `X` (`k = 1`) and `Z` (`k = 2`). -/
abbrev Aut := Nat × Nat

/-- The six automorphisms of `K` (`GL(2, 𝔽₂) ≅ S₃`). -/
def auts : List Aut := [(1, 2), (2, 1), (1, 3), (3, 1), (2, 3), (3, 2)]

def idK : Aut := (1, 2)

/-- The exchange of the two dualities, `X ↔ Z`. -/
def swapK : Aut := (2, 1)

/-- `f` applied to the word `k = a + 2b`. -/
def autApply (f : Aut) (k : Nat) : Nat :=
  (if k % 2 = 1 then f.1 else 0) ^^^ (if (k / 2) % 2 = 1 then f.2 else 0)

/-- `f` is a bijection of `K` that respects addition. -/
theorem auts_are_automorphisms :
    auts.all (fun f => (List.range 4).all fun k => (List.range 4).all fun l =>
      autApply f (k ^^^ l) == (autApply f k ^^^ autApply f l) &&
        (k == l || autApply f k != autApply f l)) = true := by decide

/-- One cell's word on the first cell and on the second. -/
def onCell1 (k : Nat) : Nat := k % 2 + 4 * ((k / 2) % 2)
def onCell2 (k : Nat) : Nat := 2 * (k % 2) + 8 * ((k / 2) % 2)

/-- The graph `{(k, f k)}` of `f` as a subgroup of the two-cell words. -/
def graphOf (f : Aut) : List Nat := isort ((List.range 4).map fun k => onCell1 k + onCell2 (autApply f k))

/-- `q(k) = ab` on one cell. -/
def q1 (k : Nat) : Bool := k == 3

def isometry (f : Aut) : Bool := (List.range 4).all fun k => q1 (autApply f k) == q1 k

def bosonic (L : List Nat) : Bool := L.all fun v => !(qN v)

theorem graphOf_id : graphOf idK = [0, 3, 12, 15] := by decide
theorem graphOf_swap : graphOf swapK = [0, 6, 9, 15] := by decide

/-- **The graphs of the six automorphisms are six distinct Lagrangians.** -/
theorem graphs_lagrangian :
    auts.all (fun f => lagrangians.contains (graphOf f)) = true ∧
      (dedupL (auts.map graphOf)).length = 6 := by decide +kernel

/-- **The entangled Lagrangians are exactly the graphs.** -/
theorem entangled_are_graphs :
    (lagrangians.filter fun L => !(isProduct L)).all (fun L => (auts.map graphOf).contains L) =
        true ∧
      (auts.map graphOf).all (fun L => !(isProduct L)) = true ∧
      (lagrangians.filter fun L => !(isProduct L)).length = 6 := by decide +kernel

theorem bosonic_count : (lagrangians.filter bosonic).length = 6 := by decide +kernel

theorem bosonic_products :
    (lagrangians.filter bosonic).filter isProduct =
      [[0, 1, 2, 3], [0, 2, 4, 6], [0, 1, 8, 9], [0, 4, 8, 12]] := by decide +kernel

/-- **`O(K, q) = {id, swap}`.** -/
theorem isometries : auts.filter isometry = [idK, swapK] := by decide

/-- **A graph is bosonic exactly when its automorphism keeps `q`.** -/
theorem graph_bosonic_iff :
    auts.filter (fun f => bosonic (graphOf f)) = [idK, swapK] ∧
      auts.all (fun f => bosonic (graphOf f) == isometry f) = true := by decide

theorem bosonic_entangled :
    (lagrangians.filter bosonic).filter (fun L => !(isProduct L)) = [graphOf swapK, graphOf idK] := by
  decide +kernel

/-- **The bosonic vacua are the folded transparent wall and the folded duality wall.** -/
theorem vacua_are_graphs :
    lagrangians.filter (fun L => bosonic L && invariant L) = [graphOf swapK, graphOf idK] := by
  decide +kernel

theorem exchange_invariant_bosonic :
    lagrangians.filter (fun L => bosonic L && keeps exchV L) = [graphOf swapK, graphOf idK] := by
  decide +kernel

theorem product_vacuum_fermionic :
    invariant [0, 5, 10, 15] = true ∧ bosonic [0, 5, 10, 15] = false ∧
      isProduct [0, 5, 10, 15] = true := by decide

/-- The swap of the two cells alone keeps two products as well as the two graphs. -/
theorem cell_swap_invariant_bosonic :
    lagrangians.filter (fun L => bosonic L && keeps swapV L) =
      [[0, 1, 2, 3], [0, 4, 8, 12], graphOf swapK, graphOf idK] ∧
      isProduct [0, 1, 2, 3] = true ∧ isProduct [0, 4, 8, 12] = true := by decide +kernel

end ObeliskV6.Bridges.Information.FoldedWall
