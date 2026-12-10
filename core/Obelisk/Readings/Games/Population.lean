import Obelisk.Readings.Games.Triangle

/-!
# A population of agents: its game is a coboundary exactly when its graph has no triangle

Lean core only. Reading: it adds a payoff (the triple number of `Obelisk.Readings.Games.Triangle`).

**The population.** Ports are labelled by numbers and placed by `pt : Nat → Port Rat`, in general
position (`General`: distinct labels have nonzero bracket). An agent is an edge `(a, b)` of labels; a
population is a list of agents forming a finite simple graph (`Simple`: no loops, no two agents on
the same pair of ports). Two agents meet when they share a port.

**The game.** Agents `X ≠ Y` that meet play through every third agent `Z` meeting both:
`T(X, Y) = Σ_Z ω(X, Y, Z)` (`pop`), and `T(X, Y) = 0` when they do not meet.

* `star_zero`: if `X, Y, Z` have a common port, `ω(X, Y, Z) = 0`.
* `triangle_ne`: if they meet pairwise with no common port, their ports are three distinct labels
  `a, b, c` joined pairwise, and `ω(X, Y, Z) = ±8 [a,b][b,c][c,a] ≠ 0`.
* `closer_unique`: in a simple graph two agents meeting at a port have at most one agent closing a
  triangle with them.
* `pop_on_triangle`: on a triangle `(i, j, k)` of agents, `T(i, j) = ω(i, j, k)`.
* `pop_zero_of_free`: with no triangle every entry of `T` is `0`.
* **`pop_gradient_iff`: for every finite simple graph of agents on ports in general position, the
  population's game is a coboundary exactly when the graph has no triangle.**

This is the statement `engine/games/triangle_graph.py` checks on every graph on at most five ports,
now for every finite graph.
-/
namespace Obelisk.Games.Population
open Obelisk Obelisk.Games Obelisk.ExteriorField

/-- An agent: a pair of port labels. -/
abbrev Edge := Nat × Nat

/-- Label `v` is a port of `e`. -/
def inE (v : Nat) (e : Edge) : Prop := v = e.1 ∨ v = e.2

/-- Two agents meet when they share a port. -/
def meet (e f : Edge) : Prop := inE e.1 f ∨ inE e.2 f

/-- Three agents have a common port (any common port is a port of the first). -/
def common (e f g : Edge) : Prop := (inE e.1 f ∧ inE e.1 g) ∨ (inE e.2 f ∧ inE e.2 g)

/-- Two agents sit on the same pair of ports. -/
def sameEdge (e f : Edge) : Prop := (e.1 = f.1 ∧ e.2 = f.2) ∨ (e.1 = f.2 ∧ e.2 = f.1)

instance (v : Nat) (e : Edge) : Decidable (inE v e) := by unfold inE; infer_instance
instance (e f : Edge) : Decidable (meet e f) := by unfold meet; infer_instance
instance (e f g : Edge) : Decidable (common e f g) := by unfold common; infer_instance

/-- Distinct labels are placed in distinct directions. -/
def General (pt : Nat → Port Rat) : Prop := ∀ a b, a ≠ b → bracket (pt a) (pt b) ≠ 0

/-- The agent as a traceless element. -/
def agentEl (pt : Nat → Port Rat) (e : Edge) : TL Rat := el ⟨pt e.1, pt e.2⟩

/-! ## Three agents -/

/-- An agent through port `v` is `el (pt v, pt x)` for its other port `x`. -/
theorem agentEl_at (pt : Nat → Port Rat) (v : Nat) (e : Edge) (h : inE v e) :
    ∃ x, agentEl pt e = el ⟨pt v, pt x⟩ := by
  rcases h with h | h
  · exact ⟨e.2, by rw [h]; rfl⟩
  · exact ⟨e.1, by rw [h, agentEl, el_flip]⟩

/-- **A common port gives `ω = 0`.** -/
theorem star_zero (pt : Nat → Port Rat) (e f g : Edge) (h : common e f g) :
    triple (agentEl pt e) (agentEl pt f) (agentEl pt g) = 0 := by
  have go : ∀ v, inE v e → inE v f → inE v g →
      triple (agentEl pt e) (agentEl pt f) (agentEl pt g) = 0 := by
    intro v he hf hg
    obtain ⟨x, hx⟩ := agentEl_at pt v e he
    obtain ⟨y, hy⟩ := agentEl_at pt v f hf
    obtain ⟨z, hz⟩ := agentEl_at pt v g hg
    rw [hx, hy, hz]; exact triple_star _ _ _ _
  rcases h with ⟨hf, hg⟩ | ⟨hf, hg⟩
  · exact go e.1 (Or.inl rfl) hf hg
  · exact go e.2 (Or.inr rfl) hf hg

/-- The third agent of a triangle: it holds `a` and `c` but not `b`. -/
theorem shape_case (b a c : Nat) (g : Edge) (hb : ¬ inE b g) (ha : inE a g) (hcg : inE c g)
    (hca : c ≠ a) : a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ (g = (c, a) ∨ g = (a, c)) := by
  obtain ⟨g1, g2⟩ := g
  simp only [inE, Prod.mk.injEq] at *
  omega

/-- Three agents meeting pairwise with no common port sit on three distinct labels joined
pairwise. -/
theorem triangle_shape (e f g : Edge) (hef : meet e f) (hfg : meet f g) (hge : meet g e)
    (hc : ¬ common e f g) (sef : ¬ sameEdge e f) :
    ∃ a b c, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ (e = (a, b) ∨ e = (b, a)) ∧ (f = (b, c) ∨ f = (c, b)) ∧
      (g = (c, a) ∨ g = (a, c)) := by
  unfold meet at hef
  rcases hef with (h | h) | (h | h)
  · -- `e.1 = f.1` is the shared port
    have hb : ¬ inE e.1 g := fun hb => hc (Or.inl ⟨Or.inl h, hb⟩)
    have ha : inE e.2 g := by unfold meet inE at hge; unfold inE at hb ⊢; omega
    have hcg : inE f.2 g := by unfold meet inE at hfg; unfold inE at hb ⊢; omega
    have hca : f.2 ≠ e.2 := fun h2 => sef (Or.inl ⟨h, h2.symm⟩)
    obtain ⟨x, y, z, w⟩ := shape_case e.1 e.2 f.2 g hb ha hcg hca
    exact ⟨e.2, e.1, f.2, x, y, z, Or.inr (Prod.ext rfl rfl), Or.inl (Prod.ext h.symm rfl), w⟩
  · -- `e.1 = f.2`
    have hb : ¬ inE e.1 g := fun hb => hc (Or.inl ⟨Or.inr h, hb⟩)
    have ha : inE e.2 g := by unfold meet inE at hge; unfold inE at hb ⊢; omega
    have hcg : inE f.1 g := by unfold meet inE at hfg; unfold inE at hb ⊢; omega
    have hca : f.1 ≠ e.2 := fun h2 => sef (Or.inr ⟨h, h2.symm⟩)
    obtain ⟨x, y, z, w⟩ := shape_case e.1 e.2 f.1 g hb ha hcg hca
    exact ⟨e.2, e.1, f.1, x, y, z, Or.inr (Prod.ext rfl rfl), Or.inr (Prod.ext rfl h.symm), w⟩
  · -- `e.2 = f.1`
    have hb : ¬ inE e.2 g := fun hb => hc (Or.inr ⟨Or.inl h, hb⟩)
    have ha : inE e.1 g := by unfold meet inE at hge; unfold inE at hb ⊢; omega
    have hcg : inE f.2 g := by unfold meet inE at hfg; unfold inE at hb ⊢; omega
    have hca : f.2 ≠ e.1 := fun h2 => sef (Or.inr ⟨h2.symm, h⟩)
    obtain ⟨x, y, z, w⟩ := shape_case e.2 e.1 f.2 g hb ha hcg hca
    exact ⟨e.1, e.2, f.2, x, y, z, Or.inl (Prod.ext rfl rfl), Or.inl (Prod.ext h.symm rfl), w⟩
  · -- `e.2 = f.2`
    have hb : ¬ inE e.2 g := fun hb => hc (Or.inr ⟨Or.inr h, hb⟩)
    have ha : inE e.1 g := by unfold meet inE at hge; unfold inE at hb ⊢; omega
    have hcg : inE f.1 g := by unfold meet inE at hfg; unfold inE at hb ⊢; omega
    have hca : f.1 ≠ e.1 := fun h2 => sef (Or.inl ⟨h2.symm, h⟩)
    obtain ⟨x, y, z, w⟩ := shape_case e.2 e.1 f.1 g hb ha hcg hca
    exact ⟨e.1, e.2, f.1, x, y, z, Or.inl (Prod.ext rfl rfl), Or.inr (Prod.ext rfl h.symm), w⟩

/-- **A triangle gives `ω ≠ 0`.** -/
theorem triangle_ne (pt : Nat → Port Rat) (hpt : General pt) (e f g : Edge) (he : e.1 ≠ e.2)
    (hf : f.1 ≠ f.2) (hg : g.1 ≠ g.2) (hef : meet e f) (hfg : meet f g) (hge : meet g e)
    (hc : ¬ common e f g) (sef : ¬ sameEdge e f) :
    triple (agentEl pt e) (agentEl pt f) (agentEl pt g) ≠ 0 := by
  obtain ⟨a, b, c, hab, hbc, hca, h1, h2, h3⟩ :=
    triangle_shape e f g hef hfg hge hc sef
  have key : triple (agentEl pt e) (agentEl pt f) (agentEl pt g) =
      triple (el ⟨pt a, pt b⟩) (el ⟨pt b, pt c⟩) (el ⟨pt c, pt a⟩) := by
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
      simp only [agentEl, el_flip]
  rw [key]
  exact triangle_ne_zero _ _ _ (hpt a b hab) (hpt b c hbc) (hpt c a hca)

/-! ## The population -/

section Pop
variable (es : List Edge) (pt : Nat → Port Rat)

/-- The `k`-th agent. -/
def E (k : Nat) : Edge := es.getD k (0, 0)

/-- A finite simple graph of agents: no loops, no two agents on the same pair of ports. -/
def Simple : Prop :=
  (∀ k, k < es.length → (E es k).1 ≠ (E es k).2) ∧
    ∀ i j, i < es.length → j < es.length → i ≠ j → ¬ sameEdge (E es i) (E es j)

/-- The term `Z = k` contributes to `T(i, j)`. -/
def term (i j k : Nat) : Rat :=
  if k ≠ i ∧ k ≠ j ∧ meet (E es k) (E es i) ∧ meet (E es k) (E es j) then
    triple (agentEl pt (E es i)) (agentEl pt (E es j)) (agentEl pt (E es k))
  else 0

/-- `T(i, j)` on agent numbers. -/
def popN (i j : Nat) : Rat :=
  if i ≠ j ∧ meet (E es i) (E es j) then sumTo es.length (term es pt i j) else 0

/-- **The population's game**, a table on its agents. -/
def pop : Table (Fin es.length) Rat := fun i j => popN es pt i.val j.val

/-- Three agents of the population form a triangle. -/
def HasTriangle : Prop :=
  ∃ i j k, i < es.length ∧ j < es.length ∧ k < es.length ∧ i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
    meet (E es i) (E es j) ∧ meet (E es j) (E es k) ∧ meet (E es k) (E es i) ∧
    ¬ common (E es i) (E es j) (E es k)

end Pop

theorem meet_symm (e f : Edge) : meet e f ↔ meet f e := by
  obtain ⟨e1, e2⟩ := e; obtain ⟨f1, f2⟩ := f
  simp only [meet, inE]; omega

theorem common_rot (e f g : Edge) (hef : meet e f) (hfg : meet f g) (hge : meet g e) :
    common e f g ↔ common f g e := by
  obtain ⟨e1, e2⟩ := e; obtain ⟨f1, f2⟩ := f; obtain ⟨g1, g2⟩ := g
  simp only [common, meet, inE] at *; omega

/-- **At most one agent closes a triangle with two given agents.** -/
theorem closer_unique (es : List Edge) (hs : Simple es) (i j k k' : Nat) (hk : k < es.length) (hk' : k' < es.length)
    (hij : meet (E es i) (E es j)) (hki : meet (E es k) (E es i)) (hkj : meet (E es k) (E es j))
    (hk'i : meet (E es k') (E es i)) (hk'j : meet (E es k') (E es j))
    (hc : ¬ common (E es i) (E es j) (E es k)) (hc' : ¬ common (E es i) (E es j) (E es k'))
    (sij : ¬ sameEdge (E es i) (E es j)) : k = k' := by
  apply Classical.byContradiction; intro hne
  apply hs.2 k k' hk hk' hne
  obtain ⟨a, b, c, hab, hbc, hca, h1, h2, h3⟩ :=
    triangle_shape _ _ _ hij ((meet_symm _ _).1 hkj) hki hc sij
  obtain ⟨a', b', c', hab', hbc', hca', h1', h2', h3'⟩ :=
    triangle_shape _ _ _ hij ((meet_symm _ _).1 hk'j) hk'i hc' sij
  generalize E es i = e at *
  generalize E es j = f at *
  generalize E es k = g at *
  generalize E es k' = g' at *
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
    rcases h3' with rfl | rfl <;> simp only [Prod.mk.injEq] at h1' h2' <;>
    simp only [sameEdge] <;> omega

/-- On a triangle `(i, j, k)`, `T(i, j) = ω(i, j, k)`. -/
theorem pop_on_triangle (es : List Edge) (pt : Nat → Port Rat) (hs : Simple es) (i j k : Nat)
    (hi : i < es.length) (hj : j < es.length) (hk : k < es.length) (hij : i ≠ j) (hjk : j ≠ k)
    (hki : k ≠ i) (mij : meet (E es i) (E es j)) (mjk : meet (E es j) (E es k))
    (mki : meet (E es k) (E es i)) (hc : ¬ common (E es i) (E es j) (E es k)) :
    popN es pt i j = triple (agentEl pt (E es i)) (agentEl pt (E es j)) (agentEl pt (E es k)) := by
  have sij := hs.2 i j hi hj hij
  have mkj : meet (E es k) (E es j) := (meet_symm _ _).1 mjk
  have g1 : (i ≠ j ∧ meet (E es i) (E es j)) = True := eq_true ⟨hij, mij⟩
  have g2 : (k ≠ i ∧ k ≠ j ∧ meet (E es k) (E es i) ∧ meet (E es k) (E es j)) = True :=
    eq_true ⟨hki, fun e => hjk e.symm, mki, mkj⟩
  unfold popN
  simp only [g1, ite_true]
  rw [Obelisk.sumTo_single _ k _ hk]
  · unfold term; simp only [g2, ite_true]
  · intro k' hk' hne
    unfold term
    split
    · rename_i hcond
      obtain ⟨h1, h2, h3, h4⟩ := hcond
      by_cases hc' : common (E es i) (E es j) (E es k')
      · exact star_zero pt _ _ _ hc'
      · exact absurd (closer_unique es hs i j k k' hk hk' mij mki mkj h3 h4 hc hc' sij).symm hne
    · rfl

/-- With no triangle every entry of the population's game is `0`. -/
theorem pop_zero_of_free (es : List Edge) (pt : Nat → Port Rat) (hfree : ¬ HasTriangle es)
    (i j : Nat) (hi : i < es.length) (hj : j < es.length) : popN es pt i j = 0 := by
  unfold popN
  split
  · rename_i hg
    apply sumTo_zero
    intro k hk
    unfold term
    split
    · rename_i hcond
      obtain ⟨h1, h2, h3, h4⟩ := hcond
      by_cases hc : common (E es i) (E es j) (E es k)
      · exact star_zero pt _ _ _ hc
      · exact absurd ⟨i, j, k, hi, hj, hk, hg.1, fun e => h2 e.symm, h1, hg.2,
          (meet_symm _ _).1 h4, h3, hc⟩ hfree
    · rfl
  · rfl

/-- **The population's game is a coboundary exactly when its graph has no triangle.** -/
theorem pop_gradient_iff (es : List Edge) (pt : Nat → Port Rat) (hs : Simple es)
    (hpt : General pt) : Gradient (pop es pt) ↔ ¬ HasTriangle es := by
  constructor
  · intro hg ⟨i, j, k, hi, hj, hk, hij, hjk, hki, mij, mjk, mki, hc⟩
    have hcyc := (gradient_iff_cocycle _).1 hg ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩
    simp only [triangle, pop] at hcyc
    have hc2 : ¬ common (E es j) (E es k) (E es i) := fun h =>
      hc ((common_rot _ _ _ mij mjk mki).2 h)
    have hc3 : ¬ common (E es k) (E es i) (E es j) := fun h =>
      hc2 ((common_rot _ _ _ mjk mki mij).2 h)
    rw [pop_on_triangle es pt hs i j k hi hj hk hij hjk hki mij mjk mki hc,
      pop_on_triangle es pt hs j k i hj hk hi hjk hki hij mjk mki mij hc2,
      pop_on_triangle es pt hs k i j hk hi hj hki hij hjk mki mij mjk hc3] at hcyc
    have c1 := triple_cyclic (agentEl pt (E es i)) (agentEl pt (E es j)) (agentEl pt (E es k))
    have c2 := triple_cyclic (agentEl pt (E es j)) (agentEl pt (E es k)) (agentEl pt (E es i))
    have hne := triangle_ne pt hpt (E es i) (E es j) (E es k) (hs.1 i hi) (hs.1 j hj) (hs.1 k hk)
      mij mjk mki hc (hs.2 i j hi hj hij)
    apply hne
    grind
  · intro hfree
    refine ⟨fun _ => 0, fun i j => ?_⟩
    simp only [pop]
    rw [pop_zero_of_free es pt hfree i.val j.val i.isLt j.isLt]
    grind

end Obelisk.Games.Population
