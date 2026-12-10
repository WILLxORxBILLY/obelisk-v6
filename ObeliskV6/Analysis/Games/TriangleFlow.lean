import ObeliskV6.Analysis.Games.Replicator

/-!
# The flow of a triangle of agents conserves relative entropy; a star does not move

Reading, on Mathlib: real numbers, logarithms and derivatives in time.

Three agents that meet pairwise play the game of `Obelisk.Readings.Games.Triangle`: each pair
plays through the third, `X` receiving `ω(X, Y, Z)` against `Y`. Up to the one number `w = ω`,
the table is `w` times the cyclic table `cyc3` (`0` against `1`, `1` against `2` and `2` against
`0` pay `1`): `triangleTable w = w · cyc3`. On a star `w = 0`; on a triangle of distinct ports
`w = −8 [a,b][b,c][c,a] ≠ 0`.

* `triangleTable_zeroSum`: the game is zero-sum.
* `uniform_rest`: the even mix of the three agents is a rest point (`A p = 0`).
* `triangle_relEnt_const` (**conservation with a triangle**): along the replicator flow the
  relative entropy `Shannon.relEnt` of the even mix to the population is constant. The triangle
  does not break the conservation: it is what makes the flow turn round the even mix instead of
  settling.
* `star_still`: on a star (`w = 0`) the payoffs vanish and every population is at rest.

The three-agent term does not depend on which port an agent uses, so on the agents' choice of
port it adds nothing to the congestion flow (`Obelisk.Readings.Games.Linking.orientation_free_field`),
which runs down its potential and conserves nothing.
-/
namespace ObeliskV6.Analysis.Games
open Finset
open ObeliskV6.Analysis.Information.Shannon (relEnt)

/-- The cyclic table on three agents: `0` against `1`, `1` against `2`, `2` against `0` pay `1`. -/
def cyc3 (i j : Fin 3) : ℝ :=
  if j = i + 1 then 1 else if i = j + 1 then -1 else 0

/-- The three-agent game with triple number `w`. -/
def triangleTable (w : ℝ) : Fin 3 → Fin 3 → ℝ := fun i j => w * cyc3 i j

theorem triangleTable_zeroSum (w : ℝ) : ZeroSum (triangleTable w) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [triangleTable, cyc3]

/-- The even mix is at rest. -/
theorem uniform_rest (w : ℝ) : ∀ i, payoff (triangleTable w) (fun _ => 1 / 3) i = 0 := by
  intro i
  fin_cases i <;> simp [payoff, triangleTable, cyc3, Fin.sum_univ_three]

/-- **Conservation with a triangle.** -/
theorem triangle_relEnt_const (w : ℝ) (x : ℝ → Fin 3 → ℝ) (hx : ∀ t i, 0 < x t i)
    (hflow : ∀ t i, HasDerivAt (fun s => x s i)
      (x t i * (payoff (triangleTable w) (x t) i - meanPayoff (triangleTable w) (x t))) t)
    (s t : ℝ) : relEnt (fun _ => (1 : ℝ) / 3) (x s) = relEnt (fun _ => (1 : ℝ) / 3) (x t) :=
  relEnt_const (triangleTable w) (triangleTable_zeroSum w) (fun _ => 1 / 3) (uniform_rest w) x hx
    hflow (fun _ => by norm_num) s t

/-- **On a star nothing moves.** -/
theorem star_still (x : Fin 3 → ℝ) (i : Fin 3) :
    x i * (payoff (triangleTable 0) x i - meanPayoff (triangleTable 0) x) = 0 := by
  simp [payoff, meanPayoff, triangleTable]

end ObeliskV6.Analysis.Games
