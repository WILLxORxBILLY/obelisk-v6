import ObeliskV6.Bridges.Games.ThreeCellBoundaries
import ObeliskV6.Bridges.Games.SquareCocycle

/-!
# Games — the classical defect as a class modulo local cochains

Lean core only. A classical strategy assigns each player a sign for each letter (`X`, `Z`, `Y`) on
its own cell: a cochain on the words that is a **sum over the cells** of a function of that cell's
letter (a *local* cochain). Winning every question of a boundary `L` means the word values are such
a local cochain on `L`; and since the word values `t` on a joint fixed vector satisfy
`t(v) + t(w) + t(v + w) = β'(v, w)` on `L` (the word cocycle, with the letter `Y` for `XZ`), winning
every question is the same as `β'|_L` being the coboundary of a local cochain (the difference of two
trivialisations is a homomorphism `L → ℤ/2`, and every homomorphism is local). So **the classical
defect of a boundary's game is the class of the word cocycle on the boundary modulo coboundaries of
local cochains.**

* Three cells: `beta3` is the word cocycle (`beta3_cocycle`), with `β'` its `Y`-letter form
  (`betaY`, real on every bosonic boundary). `local_split_iff`: **`β'|_L` is the coboundary of a
  local cochain exactly when the boundary condenses a boson on a single cell**; on the 10 boundaries
  entangled across all three cells the local class is nonzero
  (`ThreeCellBoundaries.defect_iff_entangled` is the same fact as a game).
* Two cells: `two_cell_local`: every one of the six gapped boundaries splits `β` locally: no single
  two-cell boundary carries a defect. The two-cell obstruction is global: the pairing of `[β]` with
  the 2-cycle of all six boundaries (`SquareCocycle.sign_product`, `gauge_invariant`).
So the obstruction moves from the global pairing (two cells, the magic square) to a single boundary
(three cells, Mermin), and in both it is the word cocycle measured against what the cells can do
separately.
-/

namespace ObeliskV6.Bridges.Games.BoundaryCocycle

open ObeliskV6.Bridges.ManyCells ObeliskV6.Bridges.Games.GHZ
  ObeliskV6.Bridges.Games.ThreeCellBoundaries

/-- The three-cell word cocycle `β(v, w) = Σᵢ bᵢ(v) aᵢ(w)`: `W3 v · W3 w = (−1)^β W3 (v + w)`. -/
def beta3 (v w : Nat) : Bool :=
  xor (xor (bt v 3 && bt w 0) (bt v 4 && bt w 1)) (bt v 5 && bt w 2)

theorem beta3_cocycle : (List.range 64).all (fun v => (List.range 64).all fun w =>
    (List.range 64).all fun u =>
      !(xor (xor (beta3 w u) (beta3 (v ^^^ w) u)) (xor (beta3 v (w ^^^ u)) (beta3 v w)))) = true := by
  decide +kernel

/-- The product rule for the real three-cell words, on the words of the boundaries. -/
theorem product_rule :
    boundaries.all (fun B => B.1.all fun v => B.1.all fun w =>
      mmul (W3 v) (W3 w) == smulM (if beta3 v w then -1 else 1) (W3 (v ^^^ w))) = true := by
  decide +kernel

/-- The cocycle in the `Y`-letter form (`Y = i·XZ`, so `XZ ⊗ XZ = −Y ⊗ Y`):
`β'(v, w) = β(v, w) + ⌊n_J(v)/2⌋ + ⌊n_J(w)/2⌋ + ⌊n_J(v + w)/2⌋` mod `2`. -/
def jParity (n : Nat) : Bool := (n / 2) % 2 == 1

def betaY (v w : Nat) : Bool :=
  xor (beta3 v w) (xor (xor (jParity (nJ v)) (jParity (nJ w))) (jParity (nJ (v ^^^ w))))

/-- A local cochain: strategy `s` (9 bits) gives each word the sum over cells of its letters' bits. -/
def loc (s v : Nat) : Bool := wordValue s v == -1

/-- `β'|_L` is the coboundary of the local cochain of strategy `s`. -/
def splitsBy (L : List Nat) (s : Nat) : Bool :=
  L.all fun v => L.all fun w => betaY v w == xor (xor (loc s v) (loc s w)) (loc s (v ^^^ w))

/-- **The local class vanishes exactly on the boundaries that condense a single-cell boson.** -/
theorem local_split_iff :
    boundaries.all (fun B => ((List.range 512).any (splitsBy B.1)) == !(entangled3 B.1)) = true := by
  decide +kernel

/-! ## Two cells: every boundary splits locally -/

/-- A two-cell local cochain: 6 bits, a sign per player and letter. -/
def ans2 (s i l : Nat) : Bool := (s / 2 ^ (3 * i + l)) % 2 == 1

def letter2 (v i : Nat) : Option Nat :=
  match bt v i, bt v (2 + i) with
  | true, false => some 0
  | false, true => some 1
  | true, true => some 2
  | false, false => none

def loc2 (s v : Nat) : Bool :=
  (List.range 2).foldl (fun acc i => match letter2 v i with | some l => xor acc (ans2 s i l) | none => acc) false

/-- The number of cells carrying `XZ` on two cells. -/
def nJ2 (v : Nat) : Nat := ((List.range 2).filter fun i => bt v i && bt v (2 + i)).length

def betaY2 (v w : Nat) : Bool :=
  xor (signN v w) (xor (xor (jParity (nJ2 v)) (jParity (nJ2 w))) (jParity (nJ2 (v ^^^ w))))

/-- **Every two-cell gapped boundary splits the cocycle locally.** -/
theorem two_cell_local :
    LagrangianSquare.bosonic.all (fun L => (List.range 64).any fun s =>
      L.all fun v => L.all fun w => betaY2 v w == xor (xor (loc2 s v) (loc2 s w)) (loc2 s (v ^^^ w))) =
      true := by
  decide +kernel

end ObeliskV6.Bridges.Games.BoundaryCocycle
