import ObeliskV6.Bridges.Games.GHZ

/-!
# Games — the gapped boundaries of three cells, and which of them defeat every classical strategy

Lean core only. Three cells carry the words of `ObeliskV6.Bridges.Games.GHZ` (bit code
`a₁a₂a₃ | b₁b₂b₃`: `X` on cell `i` is bit `i`, `Z` is bit `3 + i`, both is `XZ`). The topological spin
of `D(ℤ/2)^{⊠3}` is `(−1)^{q(v)}`, `q(v)` the number of cells carrying `XZ` mod 2. Of the 135
Lagrangian subgroups, 30 are bosonic (`q ≡ 0`, `engine/games/ghz.py`): the gapped boundaries of the
three-cell sandwich, listed here (`boundaries`) with a joint fixed vector `ψ` of the real words
`W v` and the signs `W v ψ = σ(v) ψ`.

**The boundary game.** For a boundary `L`, the referee asks one of its seven nonzero words; each
player answers `±1` for the letter (`X`, `Z` or `Y = i·XZ`) the word puts on its cell; the players
win when the product of their answers is the word's value on `ψ`, `(−1)^{#XZ/2} σ(v)` (the factor
because `XZ ⊗ XZ = −Y ⊗ Y`).

* `valid`: each listed `L` is a subgroup of order 8, isotropic and bosonic; the 30 are distinct.
* `quantum_certain`: on `ψ` every word has the value `σ(v)`: measuring the letters wins every question.
* **`defect_iff_entangled`: a boundary's game has a perfect classical strategy exactly when the
  boundary condenses a boson on a single cell; on the 10 boundaries entangled across all three
  cells (no condensed boson on one cell alone) every classical strategy loses exactly one of the
  seven questions** (value `6/7`; Mermin's game, `GHZ`, is four of the seven questions of one of them).
* `counts`: 20 boundaries with a perfect classical strategy, 10 without.
So the classical value of a boundary's game detects a datum of the boundary: whether it is
entangled across all three cells. With two cells no single boundary does (`LagrangianSquare`: the
square needs all six); with three, one entangled boundary does.

**Prior work.** The GHZ–Mermin paradox and its game are classical (Mermin 1990; Brassard, Broadbent,
Tapp 2005), and stabilizer-state games are known pseudo-telepathy games; not found in a
mathematics-only search: the classification of the gapped boundaries of `D(ℤ/2)^{⊠3}` by whether
their game admits a perfect classical strategy, and its equivalence with entanglement across all
three cells.
-/

namespace ObeliskV6.Bridges.Games.ThreeCellBoundaries

open ObeliskV6.Bridges.ManyCells ObeliskV6.Bridges.Games.GHZ

/-- The real word on three cells. -/
def W3 (v : Nat) : Mat :=
  kron (kron (oneCell (bt v 0) (bt v 3)) (oneCell (bt v 1) (bt v 4))) (oneCell (bt v 2) (bt v 5))

/-- `q(v)`: cells carrying `XZ`, mod 2 (the topological spin). -/
def q3 (v : Nat) : Bool := xor (xor (bt v 0 && bt v 3) (bt v 1 && bt v 4)) (bt v 2 && bt v 5)

/-- The number of cells carrying `XZ`. -/
def nJ (v : Nat) : Nat := ((List.range 3).filter fun i => bt v i && bt v (3 + i)).length

/-- The 30 bosonic Lagrangian subgroups, each with a joint fixed vector and the signs of its seven
nonzero words (in increasing order). -/
def boundaries : List (List Nat × List Int × List Int) :=
  [([0, 1, 2, 3, 4, 5, 6, 7], [1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1]),
    ([0, 1, 2, 3, 32, 33, 34, 35], [1, 0, 1, 0, 1, 0, 1, 0], [1, 1, 1, 1, 1, 1, 1]),
    ([0, 1, 4, 5, 16, 17, 20, 21], [1, 1, 0, 0, 1, 1, 0, 0], [1, 1, 1, 1, 1, 1, 1]),
    ([0, 1, 6, 7, 48, 49, 54, 55], [1, 0, 0, 1, 1, 0, 0, 1], [1, 1, 1, 1, 1, 1, 1]),
    ([0, 1, 16, 17, 32, 33, 48, 49], [1, 0, 0, 0, 1, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1]),
    ([0, 1, 20, 21, 34, 35, 54, 55], [1, 1, 1, -1, 1, 1, 1, -1], [1, 1, 1, 1, 1, -1, -1]),
    ([0, 2, 4, 6, 8, 10, 12, 14], [1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1]),
    ([0, 2, 5, 7, 40, 42, 45, 47], [1, 0, 1, 0, 0, 1, 0, 1], [1, 1, 1, 1, 1, 1, 1]),
    ([0, 2, 8, 10, 32, 34, 40, 42], [1, 0, 1, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1]),
    ([0, 2, 12, 14, 33, 35, 45, 47], [1, 1, 1, 1, 1, -1, 1, -1], [1, 1, 1, 1, 1, -1, -1]),
    ([0, 3, 4, 7, 24, 27, 28, 31], [1, 1, 0, 0, 0, 0, 1, 1], [1, 1, 1, 1, 1, 1, 1]),
    ([0, 3, 5, 6, 56, 59, 61, 62], [1, 0, 0, 1, 0, 1, 1, 0], [1, 1, 1, 1, 1, 1, 1]),
    ([0, 3, 24, 27, 32, 35, 56, 59], [1, 0, 0, 0, 0, 0, 1, 0], [1, 1, 1, 1, 1, 1, 1]),
    ([0, 3, 28, 31, 33, 34, 61, 62], [1, 1, 1, -1, 1, -1, 1, 1], [1, 1, 1, 1, 1, -1, -1]),
    ([0, 4, 8, 12, 16, 20, 24, 28], [1, 1, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1]),
    ([0, 4, 10, 14, 17, 21, 27, 31], [1, 1, 1, 1, 1, 1, -1, -1], [1, 1, 1, 1, 1, -1, -1]),
    ([0, 5, 16, 21, 40, 45, 56, 61], [1, 0, 0, 0, 0, 1, 0, 0], [1, 1, 1, 1, 1, 1, 1]),
    ([0, 5, 17, 20, 42, 47, 59, 62], [1, 1, 1, -1, 1, 1, -1, 1], [1, 1, 1, 1, 1, -1, -1]),
    ([0, 6, 8, 14, 48, 54, 56, 62], [1, 0, 0, 1, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1]),
    ([0, 6, 10, 12, 49, 55, 59, 61], [1, 1, 1, 1, 1, -1, -1, 1], [1, 1, 1, 1, 1, -1, -1]),
    ([0, 7, 24, 31, 40, 47, 48, 55], [1, 0, 0, 0, 0, 0, 0, 1], [1, 1, 1, 1, 1, 1, 1]),
    ([0, 7, 27, 28, 42, 45, 49, 54], [1, 1, 1, -1, -1, 1, 1, 1], [1, 1, 1, 1, 1, -1, -1]),
    ([0, 8, 16, 24, 32, 40, 48, 56], [1, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1]),
    ([0, 8, 20, 28, 34, 42, 54, 62], [1, 1, 1, -1, 0, 0, 0, 0], [1, 1, 1, 1, 1, -1, -1]),
    ([0, 10, 17, 27, 32, 42, 49, 59], [1, 0, 1, 0, 1, 0, -1, 0], [1, 1, -1, 1, 1, 1, -1]),
    ([0, 10, 21, 31, 34, 40, 55, 61], [1, 0, 1, 0, 0, 1, 0, -1], [1, 1, -1, 1, 1, -1, 1]),
    ([0, 12, 16, 28, 33, 45, 49, 61], [1, 1, 0, 0, 1, -1, 0, 0], [1, 1, 1, 1, -1, 1, -1]),
    ([0, 12, 20, 24, 35, 47, 55, 59], [1, 1, 0, 0, 0, 0, 1, -1], [1, 1, 1, 1, -1, -1, 1]),
    ([0, 14, 17, 31, 33, 47, 48, 62], [1, 0, 0, 1, 1, 0, 0, -1], [1, 1, -1, 1, -1, 1, 1]),
    ([0, 14, 21, 27, 35, 45, 54, 56], [0, 1, 1, 0, 1, 0, 0, -1], [1, 1, -1, 1, -1, -1, -1])]

def words (L : List Nat) : List Nat := L.filter (· != 0)

/-- **Each is a bosonic Lagrangian subgroup of order 8; the 30 are distinct.** -/
theorem valid :
    boundaries.length = 30 ∧ (boundaries.map (·.1)).eraseDups.length = 30 ∧
      boundaries.all (fun B => B.1.length == 8 && B.1.contains 0 &&
        B.1.all (fun v => B.1.all fun w => B.1.contains (v ^^^ w)) &&
        B.1.all (fun v => B.1.all fun w => !(sympN3 v w)) && B.1.all (fun v => !(q3 v))) = true := by
  decide +kernel

/-- **The quantum strategy wins every question**: `W v ψ = σ(v) ψ`, `ψ ≠ 0`. -/
theorem quantum_certain :
    boundaries.all (fun B => B.2.1.any (· != 0) &&
      ((words B.1).zip B.2.2).all fun p => mv (W3 p.1) B.2.1 == B.2.1.map (p.2 * ·)) = true := by
  decide +kernel

/-- The letter index of cell `i` in word `v`: `0` for `X`, `1` for `Z`, `2` for `XZ`, none for `I`. -/
def letter (v i : Nat) : Option Nat :=
  match bt v i, bt v (3 + i) with
  | true, false => some 0
  | false, true => some 1
  | true, true => some 2
  | false, false => none

/-- A classical strategy: a sign for each player and letter (9 bits). -/
def answer (s i l : Nat) : Int := if (s / 2 ^ (3 * i + l)) % 2 == 1 then -1 else 1

def wordValue (s v : Nat) : Int :=
  ((List.range 3).map fun i => match letter v i with | some l => answer s i l | none => 1).foldl (· * ·) 1

/-- The questions won by strategy `s` on boundary `B`. -/
def wins (B : List Nat × List Int × List Int) (s : Nat) : Nat :=
  (((words B.1).zip B.2.2).filter fun p =>
    wordValue s p.1 == (if (nJ p.1 / 2) % 2 == 1 then -p.2 else p.2)).length

/-- Entangled across all three cells: no nonzero word on one cell alone (`GHZ.ghz_entangled`). -/
def entangled3 (L : List Nat) : Bool := (words L).all fun v => 2 ≤ support3 v

/-- **The defect is entanglement**: a perfect classical strategy exists exactly on the boundaries
not entangled across all three cells; on the others the best loses exactly one question. -/
theorem defect_iff_entangled :
    boundaries.all (fun B =>
      if entangled3 B.1 then
        (List.range 512).all (fun s => decide (wins B s ≤ 6)) && (List.range 512).any (fun s => wins B s == 6)
      else (List.range 512).any (fun s => wins B s == 7)) = true := by
  decide +kernel

/-- **20 boundaries admit a perfect classical strategy; 10 do not.** -/
theorem counts :
    (boundaries.filter fun B => entangled3 B.1).length = 10 ∧
      (boundaries.filter fun B => !(entangled3 B.1)).length = 20 := by
  decide +kernel

/-- Mermin's boundary: `⟨XXX, XZZ, ZXZ⟩` (`GHZ.ghzL`) is one of the 10. -/
theorem mermin_boundary :
    (boundaries.filter fun B => entangled3 B.1).any (fun B => B.1 == isort ghzL) = true := by
  decide +kernel

end ObeliskV6.Bridges.Games.ThreeCellBoundaries
