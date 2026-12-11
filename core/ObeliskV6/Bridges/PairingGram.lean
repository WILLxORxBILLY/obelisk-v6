/-!
# Join: a pairing is a configuration of cells and a vector of a fusion space, by loop counting

Lean core only. Rational arithmetic. Joins the cell reading of a pairing (which endpoints of a
row of cells go together) to the fusion-space reading (`Analysis.Substrate.PairingClifford`,
where the two pairings of four endpoints are two vectors of a two-dimensional space and the law
of their channel signs is `XZ + ZX = 2c` with `c = 2/d² − 1`). The map between the readings is
Temperley–Lieb evaluation: glue one pairing to the mirror image of the other and count closed
loops; each loop is worth `d`. The join with the Mathlib layer is
`Analysis.Substrate.PairingGramJoin`.

**The stated choice.** `m` cells in a row, each with its two setpoints; the endpoint of setpoint
`s` of cell `c` is `2c + s`. A pairing is a list of partners: `p[i]` is the endpoint joined to
`i`. On two cells, `p₁` joins the two setpoints of each cell (`(0,1)`, `(2,3)`), and `p₂` joins
the setpoints across the two cells, nested (`(0,3)`, `(1,2)`).

**Proved.**
* `nonCrossing_four`: of the 3 pairings of four endpoints, exactly `p₁` and `p₂` are
  non-crossing. `nonCrossing_six_count`: on six endpoints (three cells), 5 of the 15 are.
* `loops_table`: gluing gives `loops p₁ p₁ = 2`, `loops p₁ p₂ = loops p₂ p₁ = 1`,
  `loops p₂ p₂ = 2`.
* `overlapSq_eq`: the normalised overlap squared of the two pairings as vectors,
  `⟨p₁,p₂⟩² / (⟨p₁,p₁⟩⟨p₂,p₂⟩)`, with `⟨p,q⟩ = d ^ loops p q`, is `1/d²` for `d ≠ 0`.
  `gram_two_overlap`: the same with `D = d²`: `D^(loops p₁ p₂) / D^((loops p₁ p₁ +
  loops p₂ p₂)/2) = 1/D`.
* `gramC_eq`: `gramC d = 2 · overlap² − 1 = 2/d² − 1`, the parameter `twoChanC d` of
  `PairingClifford`. Read as an angle: `cos² θ = 1/d²` and `c = cos 2θ`.
* `gram_two_det`: the Gram determinant of the two pairings is `d²(d − 1)(d + 1)`; it vanishes
  for `d ≠ 0` exactly at `d = ±1` (`gram_two_det_zero_iff`), where the two pairings are the same
  vector (`n = 3`, `twoChan_three_degenerate`).
* `loops_table_six`, `gram_three_det`: on three cells the 5 × 5 Gram matrix of the non-crossing
  pairings has determinant `d⁵ (d − 1)⁴ (d + 1)⁴ (d² − 2)`. For `d > 0` its zeros are `d = 1`
  (`n = 3`) and `d² = 2` (`n = 4`, the Ising line), the first two values of `2cos(π/n)`
  (`gram_three_det_zero_iff`).

So the OPEN.md question whether a pairing is a configuration of cells or a vector of a fusion
space has the answer: both, and loop counting is the map; the constant `c` of the channel-sign
law is the cosine of twice the angle between the two cell configurations as vectors.

Not built here: positivity of the Gram matrix for all numbers of cells (Jones; cited, not
proved), the four-cell matrix, and the derivation of the Clifford law from confluence.
-/
namespace ObeliskV6.Bridges.PairingGram

/-- A pairing of endpoints `0, …, n − 1`, as the list of partners. -/
abbrev Pairing := List Nat

/-- The endpoint joined to `i`. -/
def partner (p : Pairing) (i : Nat) : Nat := p.getD i i

/-- Every endpoint has a partner other than itself, and partners are mutual. -/
def isPairing (p : Pairing) : Bool :=
  (List.range p.length).all fun i =>
    partner p i < p.length && partner p i != i && partner p (partner p i) == i

/-- No two arcs cross: there are no `i < j < p i < p j`. -/
def nonCrossing (p : Pairing) : Bool :=
  (List.range p.length).all fun i => (List.range p.length).all fun j =>
    !(i < j && j < partner p i && partner p i < partner p j)

/-- All perfect matchings of a list of endpoints, as lists of arcs (`fuel` bounds the length). -/
def matchingsF : Nat → List Nat → List (List (Nat × Nat))
  | _, [] => [[]]
  | 0, _ :: _ => []
  | fuel + 1, a :: rest =>
      rest.flatMap fun b => (matchingsF fuel (rest.erase b)).map ((a, b) :: ·)

/-- A list of arcs as a list of partners. -/
def toPartner (n : Nat) (m : List (Nat × Nat)) : Pairing :=
  (List.range n).map fun i =>
    match m.find? (fun e => e.1 == i || e.2 == i) with
    | some e => if e.1 == i then e.2 else e.1
    | none => i

/-- All pairings of `n` endpoints. -/
def pairings (n : Nat) : List Pairing := (matchingsF n (List.range n)).map (toPartner n)

/-- The non-crossing pairings of `n` endpoints. -/
def ncPairings (n : Nat) : List Pairing := (pairings n).filter nonCrossing

/-- Within each of two cells: `(0,1)`, `(2,3)`. -/
def p₁ : Pairing := [1, 0, 3, 2]

/-- Across two cells, nested: `(0,3)`, `(1,2)`. -/
def p₂ : Pairing := [3, 2, 1, 0]

theorem p₁_isPairing : isPairing p₁ = true := by decide
theorem p₂_isPairing : isPairing p₂ = true := by decide

/-- **The two non-crossing pairings of four endpoints are the two configurations of two
cells.** -/
theorem nonCrossing_four : (pairings 4).length = 3 ∧ ncPairings 4 = [p₁, p₂] := by decide

theorem nonCrossing_six_count : (pairings 6).length = 15 ∧ (ncPairings 6).length = 5 := by decide

/-- Gluing `p` to the mirror image of `q`: one step of the walk along a loop, `i ↦ p (q i)`. -/
def step (p q : Pairing) (i : Nat) : Nat := partner p (partner q i)

def stepIter (p q : Pairing) : Nat → Nat → Nat
  | 0, i => i
  | k + 1, i => step p q (stepIter p q k i)

/-- `i` is the least endpoint on its loop. The loop through `i` meets the endpoints
`(p q)^k i` and `q (p q)^k i`. -/
def loopMin (p q : Pairing) (i : Nat) : Bool :=
  (List.range p.length).all fun k =>
    i ≤ stepIter p q k i && i ≤ partner q (stepIter p q k i)

/-- **The number of closed loops of `p` glued to the mirror image of `q`.** -/
def loops (p q : Pairing) : Nat := ((List.range p.length).filter (loopMin p q)).length

/-- **Loop counting on two cells.** -/
theorem loops_table :
    loops p₁ p₁ = 2 ∧ loops p₁ p₂ = 1 ∧ loops p₂ p₁ = 1 ∧ loops p₂ p₂ = 2 := by decide

theorem loops_p₁_p₁ : loops p₁ p₁ = 2 := loops_table.1
theorem loops_p₁_p₂ : loops p₁ p₂ = 1 := loops_table.2.1
theorem loops_p₂_p₂ : loops p₂ p₂ = 2 := loops_table.2.2.2

/-- The normalised overlap squared of the two configurations as vectors, `⟨p,q⟩ = d^loops`. -/
def overlapSq (d : Rat) : Rat :=
  (d ^ loops p₁ p₂) ^ 2 / (d ^ loops p₁ p₁ * d ^ loops p₂ p₂)

/-- **The overlap squared is `1/d²`.** -/
theorem overlapSq_eq (d : Rat) (hd : d ≠ 0) : overlapSq d = 1 / d ^ 2 := by
  rw [overlapSq, loops_p₁_p₁, loops_p₁_p₂, loops_p₂_p₂]
  have h2 : d ^ 2 ≠ 0 := by grind
  grind

/-- The same with `D = d²`, the form of the statement in the short list. -/
theorem gram_two_overlap (D : Rat) (hD : D ≠ 0) :
    D ^ loops p₁ p₂ / D ^ ((loops p₁ p₁ + loops p₂ p₂) / 2) = 1 / D := by
  rw [loops_p₁_p₁, loops_p₁_p₂, loops_p₂_p₂]
  grind

/-- The constant of the channel-sign law from the Gram form: `2 · overlap² − 1`. -/
def gramC (d : Rat) : Rat := 2 * overlapSq d - 1

/-- **`c = 2/d² − 1` from loop counting.** -/
theorem gramC_eq (d : Rat) (hd : d ≠ 0) : gramC d = 2 / d ^ 2 - 1 := by
  rw [gramC, overlapSq_eq d hd]
  grind

/-- The Gram matrix of a list of pairings: entries `d ^ loops p q`. -/
def loopTable (ps : List Pairing) : List (List Nat) := ps.map fun p => ps.map fun q => loops p q

def gram (d : Rat) (ps : List Pairing) : List (List Rat) := (loopTable ps).map (·.map (d ^ ·))

/-- Determinant by expansion along the first row (`fuel` bounds the size). -/
def detF : Nat → List (List Rat) → Rat
  | _, [] => 1
  | 0, _ :: _ => 0
  | fuel + 1, r :: rows =>
      ((List.range r.length).map fun j =>
        (if j % 2 = 0 then 1 else -1) * r.getD j 0 * detF fuel (rows.map (·.eraseIdx j))).sum

def det (M : List (List Rat)) : Rat := detF M.length M

theorem loopTable_four : loopTable [p₁, p₂] = [[2, 1], [1, 2]] := by decide

/-- **The Gram determinant of the two configurations is `d²(d − 1)(d + 1)`.** -/
theorem gram_two_det (d : Rat) : det (gram d [p₁, p₂]) = d ^ 2 * (d - 1) * (d + 1) := by
  simp only [gram, loopTable_four, det, detF, List.map, List.length, List.range, List.range.loop,
    List.getD, List.eraseIdx, List.sum, List.foldr, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  grind

theorem gram_two_det_zero_iff (d : Rat) (hd : d ≠ 0) :
    det (gram d [p₁, p₂]) = 0 ↔ d = 1 ∨ d = -1 := by
  rw [gram_two_det]
  constructor
  · intro h
    have : d ^ 2 ≠ 0 := by grind
    have h' : (d - 1) * (d + 1) = 0 := by grind
    rcases Rat.mul_eq_zero.mp h' with h1 | h1
    · left; grind
    · right; grind
  · rintro (rfl | rfl) <;> grind

/-- The 5 non-crossing pairings of three cells, in the order `pairings` lists them. -/
theorem ncPairings_six :
    ncPairings 6 = [[1, 0, 3, 2, 5, 4], [1, 0, 5, 4, 3, 2], [3, 2, 1, 0, 5, 4],
      [5, 2, 1, 4, 3, 0], [5, 4, 3, 2, 1, 0]] := by decide

theorem loops_table_six :
    loopTable (ncPairings 6) =
      [[3, 2, 2, 1, 2], [2, 3, 1, 2, 1], [2, 1, 3, 2, 1], [1, 2, 2, 3, 2], [2, 1, 1, 2, 3]] := by
  decide

/-- **On three cells the Gram determinant is `d⁵ (d − 1)⁴ (d + 1)⁴ (d² − 2)`.** -/
theorem gram_three_det (d : Rat) :
    det (gram d (ncPairings 6)) = d ^ 5 * (d - 1) ^ 4 * (d + 1) ^ 4 * (d ^ 2 - 2) := by
  simp only [gram, loops_table_six, det, detF, List.map, List.length, List.range, List.range.loop,
    List.getD, List.eraseIdx, List.sum, List.foldr, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  grind

theorem pow_pos (d : Rat) (hd : 0 < d) : ∀ n : Nat, 0 < d ^ n
  | 0 => by rw [Rat.pow_zero]; decide
  | n + 1 => by rw [Rat.pow_succ]; exact Rat.mul_pos (pow_pos d hd n) hd

/-- For `d > 0` the three-cell Gram determinant vanishes exactly at `d = 1` and `d² = 2`. Over
the rationals the second never happens; the factor is the Ising line of `PairingClifford`. -/
theorem gram_three_det_zero_iff (d : Rat) (hd : 0 < d) :
    det (gram d (ncPairings 6)) = 0 ↔ d = 1 ∨ d ^ 2 = 2 := by
  rw [gram_three_det]
  constructor
  · intro h
    have h5 : d ^ 5 ≠ 0 := fun e => by
      have := pow_pos d hd 5
      rw [e] at this
      exact absurd this (by decide)
    have hp : (d + 1) ^ 4 ≠ 0 := fun e => by
      have := pow_pos (d + 1) (by grind) 4
      rw [e] at this
      exact absurd this (by decide)
    rcases Rat.mul_eq_zero.mp h with h1 | h1
    · rcases Rat.mul_eq_zero.mp h1 with h2 | h2
      · rcases Rat.mul_eq_zero.mp h2 with h3 | h3
        · exact absurd h3 h5
        · left
          have : d - 1 = 0 := by
            rcases Classical.em (d - 1 = 0) with e | e
            · exact e
            · exact absurd h3 (by grind)
          grind
      · exact absurd h2 hp
    · right; grind
  · rintro (rfl | h) <;> grind

end ObeliskV6.Bridges.PairingGram
