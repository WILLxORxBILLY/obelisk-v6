import ObeliskV6.Bridges.Games.MagicSquare

/-!
# Games — the magic square is the gapped boundaries of the two-cell sandwich

Lean core only. Two cells carry the words `W v` of `ObeliskV6.Bridges.ManyCells` (bit code
`a₁ a₂ b₁ b₂`); a real word squares to `(−1)^{q(v)}` (`ManyCells.sq_sign`), with `q` the number of
cells carrying `XZ`, mod 2: the topological spin of `D(ℤ/2) ⊠ D(ℤ/2)` (`X` the boson `e`, `Z` the
boson `m`, `XZ` the fermion). Of the 15 Lagrangian subgroups, 6 are bosonic (`q ≡ 0`:
`ManyCells.bosonic_count`): the condensable ones, the gapped boundaries of the two-cell sandwich.

* **`bosonic_are_lines`: the six bosonic Lagrangian subgroups are exactly the three rows and three
  columns of the magic square** (`MagicSquare.sq`).
* `bosons_twice`: the nine nonzero bosons each lie in exactly two of them, a row and a column; the
  fermions lie in none.
* `boundary_signs`: on each boundary the three bosons multiply to `±I` (the sign the boundary
  carries); five carry `+I` and one carries `−I`, and `sign_product`: **the six signs multiply to
  `−1`**.
So the magic-square game is the game of the two-cell gapped boundaries: the referee names a boundary
for each player (a row, a column) and the players answer the bosons condensed on it. Since every
boson is on two boundaries, a classical assignment makes the six products multiply to `+1`; the
boundary signs multiply to `−1`, so every classical strategy loses one question
(`MagicSquare.classical_eight_of_nine`, value `8/9`), while measuring the condensed bosons on two
copies of the real Bell state wins every question (`MagicSquare.quantum_certain`). The classical
defect is the product of the signs carried by the gapped boundaries.

**Prior work.** Known: the nine operators of the Mermin–Peres square form the hyperbolic quadric of
the two-qubit symplectic polar space (the even-`Y` Paulis; Holweck, arXiv:2101.03812, and the
Saniga–Lévay finite-geometry programme); `D(ℤ/2 × ℤ/2)` has six gapped boundaries from its Lagrangian
algebras (Li, Yang, Dong, Phys. Rev. B 113, 035150 (2026), arXiv:2504.19512); nonlocal games are won
with certainty from toric-code ground states (Bulchandani, Burnell, Sondhi, Phys. Rev. B 107, 035409
(2023)). Not found in a mathematics-only search: that the square's six lines are exactly the bosonic
Lagrangian subgroups (the gapped boundaries) of the two-cell sandwich, and that the classical defect
is the product of the signs those boundaries carry; this module states and proves both.
-/

namespace ObeliskV6.Bridges.Games.LagrangianSquare

open ObeliskV6.Bridges.ManyCells ObeliskV6.Bridges.Games.MagicSquare

/-- The bosonic Lagrangian subgroups (`q ≡ 0`): the gapped boundaries. -/
def bosonic : List (List Nat) := lagrangians.filter fun S => S.all fun v => !(qN v)

/-- The columns of the magic square. -/
def cols : List (List Nat) := (List.range 3).map fun c => (List.range 3).map fun r => (sq.getD r []).getD c 0

/-- The six lines of the square, each with `0`, as sorted lists. -/
def lines : List (List Nat) := (sq ++ cols).map fun l => isort (0 :: l)

/-- **The six bosonic Lagrangian subgroups are the six lines of the magic square.** -/
theorem bosonic_are_lines :
    bosonic.length = 6 ∧ lines.length = 6 ∧ bosonic.all (fun S => lines.contains S) = true ∧
      lines.all (fun S => bosonic.contains S) = true := by
  decide +kernel

/-- The nonzero bosons. -/
def bosons : List Nat := (List.range 16).filter fun v => v != 0 && !(qN v)

/-- **Every boson is condensed on exactly two boundaries; no fermion on any.** -/
theorem bosons_twice :
    bosons.length = 9 ∧ bosons.all (fun v => (bosonic.filter (·.contains v)).length == 2) = true ∧
      ((List.range 16).filter qN).all (fun v => !(bosonic.any (·.contains v))) = true := by
  decide +kernel

/-- The sign a boundary carries: the product of its three bosons is `+I` (`1`) or `−I` (`−1`). -/
def boundarySign (S : List Nat) : Int :=
  let P := mmul (mmul (W (S.getD 1 0)) (W (S.getD 2 0))) (W (S.getD 3 0))
  if P == I4 then 1 else if P == smulM (-1) I4 then -1 else 0

/-- **Five boundaries carry `+I`, one carries `−I`.** -/
theorem boundary_signs :
    (bosonic.map boundarySign).all (fun s => s == 1 || s == -1) = true ∧
      ((bosonic.map boundarySign).filter (· == -1)).length = 1 := by
  decide +kernel

/-- **The signs carried by the gapped boundaries multiply to `−1`**: the classical defect. -/
theorem sign_product : (bosonic.map boundarySign).foldl (· * ·) 1 = -1 := by decide +kernel

/-- The negative boundary is the third row, `{XZ, ZX, J ⊗ J}`, the one through the corner `Q`. -/
theorem negative_boundary :
    (bosonic.filter fun S => boundarySign S == -1) = [isort [0, 9, 6, 15]] := by decide +kernel

end ObeliskV6.Bridges.Games.LagrangianSquare
