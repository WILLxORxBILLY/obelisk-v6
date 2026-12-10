import Obelisk.Readings.Games.TwoPort

/-!
# Agents as pairs of ports: a population is a graph

Lean core only. Reading: it adds agents (exterior elements up to scale) and their populations.
Uses equality of directions only; no distance, angle or measure.

An exterior element has exactly two fixed directions, its *ports*; up to scale it is the unordered
pair of its ports (`ObeliskV6/Forms` and the Emergence lane carry that algebra). Here a direction
is a point of any type `P`, an *agent* is a pair of distinct directions read without order, and a
population of agents is a graph whose vertices are directions and whose edges are agents.

* `same_iff`, `flip_same`: two agents are the same exactly when their pairs agree in some order;
  exchanging an agent's two ports gives the same agent.
* `two_shared_same`: two agents that share two different ports are the same agent. So two
  different agents share at most one port (`shareOne_unique`): the edges of the graph meet in
  at most one vertex. Sharing exactly one port is the incidence the commutator detects.
* `mixAt`, `mixAt_flip`: an agent's two strategies are its two ports, and a mixed strategy is the
  share `s` on its first port. Exchanging the agent's ports and the share `s ↦ 1 − s` gives the
  same mix at every direction.
* `flip_ess`: so a two-port game played by one agent is `Obelisk.Readings.Games.TwoPort` with
  its two ports as the ports, and reading the agent the other way round is `portSwap`: the stable
  set follows the exchange.
-/
namespace Obelisk.Games

/-- An agent: two distinct directions, its ports. -/
structure Agent (P : Type) where
  p : P
  q : P
  ne : p ≠ q

namespace Agent
variable {P : Type}

/-- `v` is a port of `A`. -/
def Has (A : Agent P) (v : P) : Prop := v = A.p ∨ v = A.q

/-- The same agent read the other way round. -/
def flip (A : Agent P) : Agent P := ⟨A.q, A.p, fun h => A.ne h.symm⟩

/-- Two agents are the same: the same unordered pair of ports. -/
def Same (A B : Agent P) : Prop := ∀ v, A.Has v ↔ B.Has v

/-- Two agents meet: they share a port. -/
def Meet (A B : Agent P) : Prop := ∃ v, A.Has v ∧ B.Has v

/-- Two agents share exactly one port. -/
def ShareOne (A B : Agent P) : Prop := Meet A B ∧ ¬ A.Same B

theorem same_iff (A B : Agent P) :
    A.Same B ↔ (A.p = B.p ∧ A.q = B.q) ∨ (A.p = B.q ∧ A.q = B.p) := by
  have hA := A.ne
  have hB := B.ne
  constructor
  · intro h
    have h1 := (h A.p).1 (Or.inl rfl)
    have h2 := (h A.q).1 (Or.inr rfl)
    simp only [Has] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hA
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) hA
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) v
    · simp only [Has, h1, h2]
    · simp only [Has, h1, h2]; exact Or.comm

theorem flip_same (A : Agent P) : A.flip.Same A := by
  intro v; simp only [Has, flip]; exact Or.comm

/-- **Two shared ports make one agent.** -/
theorem two_shared_same (A B : Agent P) (v w : P) (hvw : v ≠ w)
    (hv : A.Has v ∧ B.Has v) (hw : A.Has w ∧ B.Has w) : A.Same B := by
  rw [same_iff]
  obtain ⟨hAv, hBv⟩ := hv
  obtain ⟨hAw, hBw⟩ := hw
  simp only [Has] at *
  have hA := A.ne
  have hB := B.ne
  rcases hAv with h1 | h1 <;> rcases hAw with h2 | h2 <;> rcases hBv with h3 | h3 <;>
    rcases hBw with h4 | h4 <;> subst h1 <;> first
      | exact absurd h2.symm hvw
      | exact absurd h2 hvw
      | exact absurd (h3.symm.trans h4) hvw
      | (left; constructor <;> assumption)
      | (left; exact ⟨h3, h4⟩)
      | (right; exact ⟨h3, h4⟩)
      | (left; subst h2; exact ⟨h3, h4⟩)
      | (right; subst h2; exact ⟨h3, h4⟩)
      | (exfalso; subst h2; exact hvw (h3.symm.trans h4))
      | (exfalso; exact hvw (h3.symm.trans h4))
      | skip
  all_goals grind

/-- Two different agents share at most one port. -/
theorem shareOne_unique (A B : Agent P) (h : ¬ A.Same B) (v w : P)
    (hv : A.Has v ∧ B.Has v) (hw : A.Has w ∧ B.Has w) : v = w :=
  Classical.byContradiction fun hvw => h (two_shared_same A B v w hvw hv hw)

/-! ## The two strategies of an agent are its two ports -/

variable [DecidableEq P]

/-- The chance that an agent with share `s` on its first port is on the direction `v`. -/
def mixAt (A : Agent P) (s : Rat) (v : P) : Rat :=
  (if v = A.p then s else 0) + (if v = A.q then 1 - s else 0)

theorem mixAt_flip (A : Agent P) (s : Rat) (v : P) : A.flip.mixAt (1 - s) v = A.mixAt s v := by
  simp only [mixAt, flip]
  by_cases h1 : v = A.p <;> by_cases h2 : v = A.q <;> simp only [h1, h2, ↓reduceIte] <;> grind

end Agent

/-- Reading an agent the other way round is `portSwap`: the stable set follows. -/
theorem flip_ess (G : TwoPort) (s : Rat) : IsESS (portSwap G) s ↔ IsESS G (1 - s) :=
  ess_portSwap G s

end Obelisk.Games
