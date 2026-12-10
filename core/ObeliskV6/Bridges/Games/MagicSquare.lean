import ObeliskV6.Bridges.Games.TwoCells
import ObeliskV6.Bridges.Games.GHZ

/-!
# Games — the magic square on the derivation's words: its corner is the observable real local tomography misses

Lean core only. The two-cell signed words `W v` of `ObeliskV6.Bridges.ManyCells` (bit code
`a₁ a₂ b₁ b₂`: `X` on a cell is `a`, `Z` is `b`, both is `J = XZ`); every finite statement is closed by
`decide`.

**The square, in the real slice.**
```
  XI   IX   XX        (W 1, W 2,  W 3)
  IZ   ZI   ZZ        (W 8, W 4,  W 12)
  XZ   ZX   Q         (W 9, W 6,  W 15),   Q = J ⊗ J = −(Y ⊗ Y)
```
* `rows_commute`, `cols_commute`: the words in every row and every column commute.
* `row_products`, `col_products`: the rows multiply to `+I, +I, −I` and the columns to `+I, +I, +I`.
  (The usual table has `YY` in the corner, row 3 at `+I` and column 3 at `−I`; with the real corner
  `Q = −YY` the one `−I` moves from a column to a row. Either way the rows and the columns disagree
  in sign, which is what defeats every classical strategy.) Every word is real: **the whole square
  lives in the real slice.**

**The game.** Alice is given a row and answers three signs whose product is that row's sign; Bob is
given a column and answers three signs whose product is that column's sign. They win when they agree
on the shared cell.
* `classical_eight_of_nine`: every pair of deterministic strategies wins at most `8` of the `9`
  questions, and some pair wins `8`: classical value `8/9`.
* `quantum_certain`: on two copies of the real Bell state (`ψ`, Alice's cell `i` paired with Bob's
  cell `i`), `(O ⊗ O) ψ = ψ` for each of the nine words `O`: Alice's and Bob's readings of the
  shared word agree with certainty, and each party's three readings multiply to the row's (column's)
  sign because the three words commute and multiply to it. The square is won with certainty.

**The corner.**
* `corner_forced`: with `XZ` and `ZX` in the third row, only `J ⊗ J` among the 16 two-cell words
  closes it (`XZ · ZX · w = ±I`). Given two entries the third is fixed up to sign, so this says
  nothing about other squares or other assignments of observables.
* `corner_not_local`: `J ⊗ J` is no multiple `c (A ⊗ B)` of a product of real symmetric one-cell
  readings `A`, `B` (`tr(Q(A ⊗ B)) = tr(JA)tr(JB) = 0` by `TwoCells.tr_Q_kron`, `tr_J_symm`, while
  `tr(QQ) = 4`).
So in this square each party reads, on its own two rebits, the one two-rebit observable that real
local tomography of those two rebits misses (`TwoCells.local_blind`, where the two cells are one
party's). In the game this is a single-party measurement; that every certain win must measure a
non-product observable would need a rigidity theorem for the real square, which is not proved or
cited here.

Exact certificate: `engine/games/magic_square.py`.

**Prior work.** The magic square is Mermin, Phys. Rev. Lett. 65 (1990) 3373 and Peres, Phys. Lett.
A 151 (1990) 107; its classical value `8/9` and certain quantum win are in Brassard, Broadbent,
Tapp, Found. Phys. 35 (2005) 1877 (arXiv:quant-ph/0407221); that the square lives on two rebits is
Delfosse, Allard Guerin, Bian, Raussendorf, Phys. Rev. X 5 (2015) 021003 (arXiv:1409.5170); and
that `Y ⊗ Y` is the one two-rebit direction local real measurements miss is Hardy and Wootters,
Found. Phys. 42 (2012) 454 (arXiv:1005.4870). All of this is classical. What this module adds is
the joining of the two facts as theorems: with `XZ` and `ZX` in the third row the corner is
`Q = J ⊗ J` (`corner_forced`), which no product of real one-cell readings gives
(`corner_not_local`): each party reads, on its own two rebits, the observable real local tomography
of those two rebits misses.
-/
namespace ObeliskV6.Bridges.Games.MagicSquare
open ObeliskV6.Bridges.ManyCells

def I4 : Mat := W 0

/-- The square, row by row. -/
def sq : List (List Nat) := [[1, 2, 3], [8, 4, 12], [9, 6, 15]]

def rowW (r c : Nat) : Mat := W ((sq.getD r []).getD c 0)

theorem rows_commute :
    [0, 1, 2].all (fun r => [0, 1, 2].all fun c => [0, 1, 2].all fun c' =>
      mmul (rowW r c) (rowW r c') == mmul (rowW r c') (rowW r c)) = true := by
  decide +kernel

theorem cols_commute :
    [0, 1, 2].all (fun c => [0, 1, 2].all fun r => [0, 1, 2].all fun r' =>
      mmul (rowW r c) (rowW r' c) == mmul (rowW r' c) (rowW r c)) = true := by
  decide +kernel

theorem row_products :
    mmul (mmul (W 1) (W 2)) (W 3) = I4 ∧ mmul (mmul (W 8) (W 4)) (W 12) = I4 ∧
      mmul (mmul (W 9) (W 6)) (W 15) = smulM (-1) I4 := by
  decide +kernel

theorem col_products :
    mmul (mmul (W 1) (W 8)) (W 9) = I4 ∧ mmul (mmul (W 2) (W 4)) (W 6) = I4 ∧
      mmul (mmul (W 3) (W 12)) (W 15) = I4 := by
  decide +kernel

/-- The corner is `J ⊗ J`. -/
theorem corner_is_Q : W 15 = ObeliskV6.Bridges.RelationalCoordinate.Q := by decide +kernel

/-! ## The game -/

def rowSign : Nat → Bool := fun r => r == 2          -- `true` is `−1`
def colSign : Nat → Bool := fun _ => false

/-- Alice's answer in row `r`, column `c`, from two free bits per row (the third fixed by parity). -/
def aliceAns (s : Nat) (r c : Nat) : Bool :=
  let b0 := ObeliskV6.Bridges.ManyCells.bt s (2 * r)
  let b1 := ObeliskV6.Bridges.ManyCells.bt s (2 * r + 1)
  if c = 0 then b0 else if c = 1 then b1 else xor (xor b0 b1) (rowSign r)

def bobAns (t : Nat) (r c : Nat) : Bool :=
  let b0 := ObeliskV6.Bridges.ManyCells.bt t (2 * c)
  let b1 := ObeliskV6.Bridges.ManyCells.bt t (2 * c + 1)
  if r = 0 then b0 else if r = 1 then b1 else xor (xor b0 b1) (colSign c)

def winsCount (s t : Nat) : Nat :=
  ((List.range 3).flatMap fun r => (List.range 3).map fun c => (r, c)).countP
    fun rc => aliceAns s rc.1 rc.2 == bobAns t rc.1 rc.2

/-- **Classical value `8/9`.** -/
theorem classical_eight_of_nine :
    (List.range 64).all (fun s => (List.range 64).all fun t => winsCount s t ≤ 8) = true ∧
      winsCount 0 0 = 8 := by
  decide +kernel

/-- Matrix times vector. -/
def mv (A : Mat) (v : List Int) : List Int :=
  A.map fun row => (List.range row.length).foldl (fun acc k => acc + row.getD k 0 * v.getD k 0) 0

/-- Two copies of the real Bell state: Alice's cell `i` paired with Bob's cell `i`. -/
def psi : List Int := (List.range 16).map fun i => if i / 4 = i % 4 then 1 else 0

/-- **The quantum strategy wins with certainty**: `(O ⊗ O) ψ = ψ` for each of the nine words. -/
theorem quantum_certain :
    [1, 2, 3, 8, 4, 12, 9, 6, 15].all (fun v => mv (kron (W v) (W v)) psi == psi) = true := by
  decide +kernel

/-! ## The corner -/

/-- **Only `Q` closes the third row.** -/
theorem corner_forced :
    (List.range 16).filter (fun v => mmul (mmul (W 9) (W 6)) (W v) == I4 ||
        mmul (mmul (W 9) (W 6)) (W v) == smulM (-1) I4) = [15] := by
  decide +kernel

/-- **`Q` is not a product of real local readings.** -/
theorem corner_not_local (A B : TwoCells.M2 Rat) (hA : A false true = A true false)
    (_hB : B false true = B true false) (c : Rat) :
    ¬ (∀ p q, (TwoCells.Q : TwoCells.M4 Rat) p q = c * TwoCells.kron A B p q) := by
  intro h
  have h0 := TwoCells.tr_Q_kron A B
  rw [TwoCells.tr_J_symm A hA] at h0
  have hQQ : TwoCells.tr4 (TwoCells.mul4 (TwoCells.Q : TwoCells.M4 Rat) TwoCells.Q) = 4 := by
    simp only [TwoCells.tr4, TwoCells.mul4, TwoCells.Q, TwoCells.kron, TwoCells.sumB, TwoCells.J]
    simp; grind
  have e : TwoCells.tr4 (TwoCells.mul4 (TwoCells.Q : TwoCells.M4 Rat) TwoCells.Q) =
      c * TwoCells.tr4 (TwoCells.mul4 (TwoCells.Q : TwoCells.M4 Rat) (TwoCells.kron A B)) := by
    simp only [TwoCells.tr4, TwoCells.mul4, TwoCells.sumB, h]; grind
  rw [h0] at e
  grind

end ObeliskV6.Bridges.Games.MagicSquare
