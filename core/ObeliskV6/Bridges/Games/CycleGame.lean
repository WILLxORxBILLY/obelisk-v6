import ObeliskV6.Forms.SignedCycle
import ObeliskV6.Bridges.Games.CHSH
import ObeliskV6.Bridges.Games.GHZ

/-!
# Games — the signed cycle as a game: frustration is the classical defect, saturation the value

Lean core only. Joins `ObeliskV6.Forms.SignedCycle` (a signed cycle of ports, its sum-of-squares
bounds and its frustration counts) to the games of this lane.

**The cycle game.** `n` ports on a cycle with signs `εᵢ` (a bitmask `e`). The referee asks one edge
`(i, i + 1)` uniformly; the answers `aᵢ, aᵢ₊₁ ∈ {±1}` win when `aᵢ aᵢ₊₁ = εᵢ`.
* `cycleSum_wins`: for classical answers the signed cycle sum is `S = 2·wins − n`, so the win
  probability is `½ + S/(2n)` (`value_of_sum`, for expected correlations too).
* `classical_value` (`n = 3, …, 6`): in the positive sign class some strategy wins every edge; in the
  negative class every strategy loses at least one edge and some loses exactly one: **classical
  value `(n − 1)/n`, and the frustration `n − 2` of `SignedCycle.frustration` is this defect.**
* `triangle_value`: the triangle's bound `S₃ ≤ 3/2` (`SignedCycle.triangle_sos`) is the value
  `3/4 = cos²(π/6)` against the classical `2/3`.
* `square_value`: reading the square's bound in `ℤ[√2]`, `4P = 2 + √2` is the same element as
  `CHSH.chsh_game_quantum`. That is an identity in the ring. It is not an instance of
  `CHSH.optimum_anticommute`: no rational squares to `8` (`CHSHDefect.rat_sq_ne_eight`).
* **`chsh_is_square`: the CHSH game is the negative square.** Ports `A₀, B₀, A₁, B₁` in cycle order,
  the edge `A₁B₁` (questions `x = y = 1`) negative: for every deterministic strategy the CHSH
  win count equals the cycle game's (`chsh_win_count`).

**One invariant behind three games.** In each, every classical variable occurs in exactly two
constraints, so the product of the constraints' left sides is `+1` identically, while the required
signs multiply to `−1` (`sign class −1`): no classical strategy satisfies all, and the best loses one.
* `cycle_frustrated`: the negative cycle (each `aᵢ` in two edges).
* `mermin_frustrated`: Mermin's four constraints (`GHZ.no_classical`): signs `+, −, −, −`.
* `square_frustrated`: the magic square's six constraints (`MagicSquare`): rows `+, +, −`, columns
  `+, +, +`.
Classical values `(n − 1)/n`, `3/4`, `8/9`; the quantum strategies saturate (`n cos(π/n)` for the
cycle, certainty for Mermin and the square).
-/

namespace ObeliskV6.Bridges.Games.CycleGame

open ObeliskV6.Forms.SignedCycle ObeliskV6.Fusion

/-- The term of edge `i`: `εᵢ aᵢ aᵢ₊₁`. -/
def term (n e a i : Nat) : Int := sgnAt e i * sgnAt a i * sgnAt a ((i + 1) % n)

theorem sgnAt_pm (b i : Nat) : sgnAt b i = 1 ∨ sgnAt b i = -1 := by
  unfold sgnAt; split <;> simp

theorem term_pm (n e a i : Nat) : term n e a i = 1 ∨ term n e a i = -1 := by
  unfold term
  rcases sgnAt_pm e i with h1 | h1 <;> rcases sgnAt_pm a i with h2 | h2 <;>
    rcases sgnAt_pm a ((i + 1) % n) with h3 | h3 <;> simp [h1, h2, h3]

/-- The number of edges a strategy wins. -/
def wins (n e a : Nat) : Nat := ((List.range n).filter fun i => term n e a i == 1).length

theorem sum_pm (l : List Nat) (f : Nat → Int) (hf : ∀ i, f i = 1 ∨ f i = -1) :
    (l.map f).sum = 2 * ((l.filter fun i => f i == 1).length : Int) - l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons, ih]
    rcases hf x with h | h <;> simp [h] <;> omega

/-- **The signed cycle sum is `2·wins − n`.** -/
theorem cycleSum_wins (n e a : Nat) : cycleSum n e a = 2 * (wins n e a : Int) - n := by
  unfold cycleSum wins
  have := sum_pm (List.range n) (term n e a) (term_pm n e a)
  simp only [List.length_range] at this
  rw [← this]
  rfl

/-- **The classical value is `(n − 1)/n` in the negative class** (and `1` in the positive class),
for `n = 3, …, 6`. -/
theorem classical_value :
    [3, 4, 5, 6].all (fun n => (List.range (2 ^ n)).all fun e =>
      if signClass n e == 1 then (List.range (2 ^ n)).any fun a => wins n e a == n
      else ((List.range (2 ^ n)).all fun a => decide (wins n e a ≤ n - 1)) &&
        ((List.range (2 ^ n)).any fun a => wins n e a == n - 1)) = true := by
  decide +kernel

/-- The win probability of expected correlations: `P = ½ + S/(2n)`. -/
theorem value_of_sum (n : Nat) (hn : 0 < n) (S : Rat) :
    ((n : Rat) + S) / (2 * n) = 1 / 2 + S / (2 * n) := by
  have : (n : Rat) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]
  have h2 : (2 * (n : Rat))⁻¹ = 2⁻¹ * (n : Rat)⁻¹ := Rat.inv_mul_rev _ _ ▸ by rw [Rat.mul_comm]
  rw [h2]
  have : (n : Rat) * (n : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ this
  grind

/-- **The triangle**: `S₃ ≤ 3/2` is the value `3/4`, against the classical `2/3`. -/
theorem triangle_value : ((3 : Rat) + 3 / 2) / (2 * 3) = 3 / 4 ∧ ((3 : Rat) + 1) / (2 * 3) = 2 / 3 := by
  constructor <;> decide +kernel

/-- **The square**: `S₄ = 2√2` gives `8P = 4 + 2√2`, i.e. `4P = 2 + √2`, the CHSH value. -/
theorem square_value :
    Quad.add (⟨4, 0⟩ : Quad 2 0) ⟨0, 2⟩ = Quad.mul ⟨2, 0⟩ ⟨2, 1⟩ ∧
      (⟨2, 1⟩ : Quad 2 0) = Quad.add ⟨2, 0⟩ ⟨0, 1⟩ := by decide

/-- The CHSH win count of a deterministic strategy (`a ⊕ b = x ∧ y`). -/
def chshWins (a0 a1 b0 b1 : Bool) : Nat :=
  (if (a0 ^^ b0) = (false && false) then 1 else 0) + (if (a0 ^^ b1) = (false && true) then 1 else 0) +
    (if (a1 ^^ b0) = (true && false) then 1 else 0) + (if (a1 ^^ b1) = (true && true) then 1 else 0)

/-- Ports in cycle order `A₀, B₀, A₁, B₁` (bits `0, 1, 2, 3`). -/
def enc (a0 b0 a1 b1 : Bool) : Nat := a0.toNat + 2 * b0.toNat + 4 * a1.toNat + 8 * b1.toNat

/-- **CHSH is the negative square**: the edge `A₁B₁` (bit `2`) carries the sign `−1`. -/
theorem chsh_is_square : signClass 4 4 = -1 ∧
    ∀ a0 a1 b0 b1 : Bool, chshWins a0 a1 b0 b1 = wins 4 4 (enc a0 b0 a1 b1) := by
  refine ⟨by decide, ?_⟩
  decide +kernel

/-- So the CHSH classical bound `3` of `4` (`CHSH.chsh_game_classical`) is the square's defect. -/
theorem chsh_win_count : ∀ a0 a1 b0 b1 : Bool, chshWins a0 a1 b0 b1 ≤ 3 := by
  decide

/-! ## One invariant behind three games -/

/-- `±1` from a Boolean. -/
def sg (b : Bool) : Int := if b then -1 else 1

/-- **The negative triangle**: each answer in two edges; the left sides multiply to `+1`, the
signs to `−1`. -/
theorem cycle_frustrated : ∀ a1 a2 a3 : Bool,
    (sg a1 * sg a2) * (sg a2 * sg a3) * (sg a3 * sg a1) = 1 ∧ ¬ (sg a1 * sg a2 = 1 ∧ sg a2 * sg a3 = 1 ∧
      sg a3 * sg a1 = -1) := by
  decide

/-- **Mermin's game**: `x₁x₂x₃ · x₁z₂z₃ · z₁x₂z₃ · z₁z₂x₃ = +1` while the signs multiply to `−1`. -/
theorem mermin_frustrated : ∀ x1 z1 x2 z2 x3 z3 : Bool,
    (sg x1 * sg x2 * sg x3) * (sg x1 * sg z2 * sg z3) * (sg z1 * sg x2 * sg z3) *
      (sg z1 * sg z2 * sg x3) = 1 ∧ (1 : Int) * (-1) * (-1) * (-1) = -1 := by
  decide

/-- **The magic square**: the nine entries, each in one row and one column; the six products multiply
to `+1` while the required signs (rows `+, +, −`, columns `+, +, +`) multiply to `−1`. -/
theorem square_frustrated : ∀ m0 m1 m2 m3 m4 m5 m6 m7 m8 : Bool,
    ((sg m0 * sg m1 * sg m2) * (sg m3 * sg m4 * sg m5) * (sg m6 * sg m7 * sg m8)) *
      ((sg m0 * sg m3 * sg m6) * (sg m1 * sg m4 * sg m7) * (sg m2 * sg m5 * sg m8)) = 1 ∧
      (1 : Int) * 1 * (-1) * (1 * 1 * 1) = -1 := by
  decide

end ObeliskV6.Bridges.Games.CycleGame
