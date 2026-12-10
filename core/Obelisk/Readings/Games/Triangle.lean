import Obelisk.SharedPorts
import Obelisk.Readings.Games.Split

/-!
# Three agents: the cyclic part of their game is the triple number, zero on a star

Lean core only. Reading: it adds a payoff. Plus, minus and times on the ports of
`Obelisk.ExteriorField`; no distance, angle or measure.

An agent is an excitation `E = (p, q)`; as a traceless element (the Emergence lane's
`ObeliskV6/Forms`, and `ObeliskV6.Bridges.Games.CrossRatio.portTraceless`) it is
`el E = [[a, b], [c, −a]]` with `a = −(p_u q_v + q_u p_v)`, `b = 2 p_u q_u`, `c = −2 p_v q_v`. For
three agents the number that first appears is the triple `ω(A, B, C) = tr(A [B, C])`
(`ObeliskV6.Bridges.Ladder.triple_is_det`).

* `triple_cyclic`, `triple_swap`: `ω` is unchanged by a cyclic turn of the three agents and
  changes sign when two are exchanged; `el_flip`: it does not see the order of an agent's ports.
* `triple_star`: three agents with one common port have `ω = 0`.
* `triple_triangle`: three agents `{a, b}, {b, c}, {c, a}` (a triangle in the graph of agents)
  have `ω = −8 [a,b][b,c][c,a]`, nonzero when the three ports are distinct (`triangle_ne_zero`).
* `cyc_three`: on three strategies the cyclic part of every zero-sum table is
  `−(triangle sum / 3)` times rock–paper–scissors. **The cyclic part of a three-agent game is
  exactly its triangle term.**
* `medium`, `medium_zeroSum`, `medium_triangle`, `medium_gradient_iff`: the game of three agents
  in which each pair plays through the third (`X` receives `ω(X, Y, Z)` against `Y`, `Z` the third
  agent) is zero-sum with triangle sum `3 ω`. So it is a coboundary (a gradient,
  `Obelisk.Readings.IntervalCochains`) exactly when `ω = 0`: `star_gradient`, it is one on every
  star; `triangle_not_gradient`, it is purely cyclic on every triangle of distinct ports.

For a population, each pair of agents that meet plays through every third agent meeting both;
on a simple graph that third agent closes a star (contributing `0`) or a triangle. The population's
game is a coboundary exactly when the graph of agents has no triangle, for every finite simple
graph on ports in general position: `Obelisk.Games.Population.pop_gradient_iff`; the exact
certificate `engine/games/triangle_graph.py` checks every graph on at most five ports.
-/
namespace Obelisk.Games
open Obelisk.ExteriorField

section Triple
variable {α : Type} [Lean.Grind.CommRing α]

/-- The traceless coordinates `(a, b, c)` of an agent. -/
structure TL (α : Type) where
  a : α
  b : α
  c : α

/-- The agent `(p, q)` as a traceless element. -/
def el (E : Excitation α) : TL α :=
  ⟨-(E.p.u * E.q.v + E.q.u * E.p.v), 2 * E.p.u * E.q.u, -(2 * E.p.v * E.q.v)⟩

/-- The commutator of two traceless elements. -/
def comm (A B : TL α) : TL α :=
  ⟨A.b * B.c - A.c * B.b, 2 * (A.a * B.b - A.b * B.a), 2 * (A.c * B.a - A.a * B.c)⟩

/-- `tr(A N)` for traceless `A`, `N`. -/
def trMul (A N : TL α) : α := 2 * A.a * N.a + A.b * N.c + A.c * N.b

/-- The triple number `ω(A, B, C) = tr(A [B, C])`. -/
def triple (A B C : TL α) : α := trMul A (comm B C)

theorem triple_cyclic (A B C : TL α) : triple B C A = triple A B C := by
  simp only [triple, trMul, comm]; grind

theorem triple_swap (A B C : TL α) : triple A C B = -triple A B C := by
  simp only [triple, trMul, comm]; grind

theorem el_flip (p q : Port α) : el ⟨q, p⟩ = el ⟨p, q⟩ := by
  simp only [el, TL.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> grind

/-- **A star.** Three agents with one common port. -/
theorem triple_star (a b c d : Port α) : triple (el ⟨a, b⟩) (el ⟨a, c⟩) (el ⟨a, d⟩) = 0 := by
  simp only [triple, trMul, comm, el]; grind

/-- **A triangle.** -/
theorem triple_triangle (a b c : Port α) :
    triple (el ⟨a, b⟩) (el ⟨b, c⟩) (el ⟨c, a⟩) = -8 * (bracket a b * bracket b c * bracket c a) := by
  simp only [triple, trMul, comm, el, bracket]; grind

end Triple

theorem triangle_ne_zero (a b c : Port Rat) (hab : bracket a b ≠ 0) (hbc : bracket b c ≠ 0)
    (hca : bracket c a ≠ 0) : triple (el ⟨a, b⟩) (el ⟨b, c⟩) (el ⟨c, a⟩) ≠ 0 := by
  rw [triple_triangle]
  intro h
  have h1 : bracket a b * bracket b c * bracket c a = 0 := by grind
  rcases Rat.mul_eq_zero.1 h1 with h2 | h2
  · rcases Rat.mul_eq_zero.1 h2 with h3 | h3
    · exact hab h3
    · exact hbc h3
  · exact hca h2

/-! ## The cyclic part of three strategies -/

/-- Rock–paper–scissors over `ℚ` on `0, 1, 2`: `i + 1` beats `i`. -/
def rpsQ (i j : Nat) : Rat :=
  if j = (i + 1) % 3 then -1 else if i = (j + 1) % 3 then 1 else 0

/-- **On three strategies the cyclic part is the triangle term.** -/
theorem cyc_three (G : Nat → Nat → Rat) (h : ∀ i j, G i j + G j i = 0) (i j : Nat)
    (hi : i < 3) (hj : j < 3) :
    cyc 3 G i j = -(triangle G 0 1 2 / 3) * rpsQ i j := by
  have d0 := h 0 0; have d1 := h 1 1; have d2 := h 2 2
  have a01 := h 0 1; have a12 := h 1 2; have a20 := h 2 0
  simp only [cyc, rating, triangle, sumTo]
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;>
    simp [rpsQ] <;> grind

/-! ## Three agents, each pair playing through the third -/

section Medium
variable {α : Type} [Lean.Grind.CommRing α]

/-- The game of three agents `X, Y, Z` (strategies `0, 1, 2`): each pair plays through the third. -/
def medium (X Y Z : TL α) : Table (Fin 3) α := fun i j =>
  match i.val, j.val with
  | 0, 1 => triple X Y Z
  | 1, 0 => -triple X Y Z
  | 1, 2 => triple Y Z X
  | 2, 1 => -triple Y Z X
  | 2, 0 => triple Z X Y
  | 0, 2 => -triple Z X Y
  | _, _ => 0

theorem medium_zeroSum (X Y Z : TL α) : ZeroSum (medium X Y Z) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
    simp [medium] <;> grind

theorem medium_triangle (X Y Z : TL α) : triangle (medium X Y Z) 0 1 2 = 3 * triple X Y Z := by
  simp only [triangle, medium]
  rw [triple_cyclic X Y Z, show triple Z X Y = triple X Y Z from by
    rw [← triple_cyclic X Y Z]; exact triple_cyclic Y Z X]
  grind

variable [Lean.Grind.NoNatZeroDivisors α]

/-- The three-agent game is a coboundary exactly when the triple number vanishes. -/
theorem medium_gradient_iff (X Y Z : TL α) : Gradient (medium X Y Z) ↔ triple X Y Z = 0 := by
  rw [gradient_iff_cocycle]
  constructor
  · intro h
    have := h 0 1 2
    rw [medium_triangle] at this
    grind
  · intro h0 i j k
    have hc1 : triple Y Z X = 0 := by rw [triple_cyclic]; exact h0
    have hc2 : triple Z X Y = 0 := by rw [triple_cyclic]; exact hc1
    obtain ⟨i, hi⟩ := i; obtain ⟨j, hj⟩ := j; obtain ⟨k, hk⟩ := k
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
      simp [triangle, medium, h0, hc1, hc2] <;> grind

/-- **On a star the game is a coboundary.** -/
theorem star_gradient (a b c d : Port α) : Gradient (medium (el ⟨a, b⟩) (el ⟨a, c⟩) (el ⟨a, d⟩)) :=
  (medium_gradient_iff _ _ _).2 (triple_star a b c d)

end Medium

/-- **On a triangle of distinct ports the game is purely cyclic.** -/
theorem triangle_not_gradient (a b c : Port Rat) (hab : bracket a b ≠ 0) (hbc : bracket b c ≠ 0)
    (hca : bracket c a ≠ 0) : ¬ Gradient (medium (el ⟨a, b⟩) (el ⟨b, c⟩) (el ⟨c, a⟩)) := by
  rw [medium_gradient_iff]; exact triangle_ne_zero a b c hab hbc hca

end Obelisk.Games
