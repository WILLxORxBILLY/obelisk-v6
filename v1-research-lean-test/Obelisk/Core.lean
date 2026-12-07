import Mathlib

/-!
# Axiom, local space, content, agents, states (RULES.md §A–B)

Sources: S10, S11, S23, S41 (A defines its space; the model does not select A); S24 (content
filling the space; unexpressed content is stateless); S28 item 2 (state is the configuration at
a moment); Will's answers of 2026-10-11 in GAPS.md: G04 (moments), G06 (invocation), G07, G21
(a state is the expressions present at its moment), G25 (H1), G27 and Q10b (agents).

Status: PROPOSED encoding.
-/

namespace Obelisk

/-! ## A and its space -/

/-- Each A defines its local space, and each space has the A that defines it (S10, S11, S41).
Nothing here computes an A from anything else: the model does not select or set A (S41;
Will 10-10). -/
structure Spaces (Ax Sp : Type*) where
  space : Ax → Sp
  axiomOf : Sp → Ax
  axiomOf_space : ∀ a, axiomOf (space a) = a

/-- **A1 as a theorem.** If A changes, the space changes (S10, S11, S23). -/
theorem Spaces.space_injective {Ax Sp : Type*} (S : Spaces Ax Sp) : Function.Injective S.space :=
  fun a b h => by rw [← S.axiomOf_space a, ← S.axiomOf_space b, h]

/-! ## Invocations (G06) -/

/-- One use of the model on one A's space over a stretch of moments; it names that A, or none. -/
structure Invocation (M Ax : Type*) [LinearOrder M] where
  axiomA : Option Ax
  span : Set M
  span_ordConnected : span.OrdConnected

/-! ## Content, agents, expressions, states -/

/-- Content and its agents (G27, revised by Q10b; formal wording by Will, 2026-10-11): an agent is
a cluster of content whose expressions together form a pattern with a reference state as an
attractor: the pattern tends toward that state and returns to it when disturbed ("goal-directed"
means the same thing). Agents may contain smaller agents. The theory names no smallest unit of
content. `GoalDirected` names that attractor property; no test for it is given, as for
operativity (§1). L2 is never computed from agents (G14). -/
structure Agents (Content Agent : Type*) where
  cluster : Agent → Set Content
  cluster_nonempty : ∀ g, (cluster g).Nonempty
  nestedIn : Agent → Agent → Prop
  /-- The agent's pattern has a reference state as an attractor: it tends toward that state and
  returns to it when disturbed. -/
  GoalDirected : Agent → Prop

/-- Expressions at moments, and the configuration at each moment (S28 item 2; G07, G21). -/
structure Configurations (M Content Expression : Type*) where
  expresses : Expression → Content
  moment : Expression → M
  /-- The expressions present at a moment: the state at that moment. -/
  config : M → Set Expression
  config_moment : ∀ s e, e ∈ config s → moment e = s

namespace Configurations

variable {M Ct Ex : Type*} (C : Configurations M Ct Ex)

/-- Content has a state at a moment only through an expression present then (S24). -/
def HasState (c : Ct) (s : M) : Prop := ∃ e ∈ C.config s, C.expresses e = c

/-- "The content, if not expressed, is stateless" (S24), as a theorem of the definition. -/
theorem stateless_of_unexpressed (c : Ct) (s : M) (h : ∀ e ∈ C.config s, C.expresses e ≠ c) :
    ¬ C.HasState c s := by
  rintro ⟨e, he, hc⟩; exact h e he hc

end Configurations

/-! ## Separate objects with no selected law -/

/-- The governing dynamics: the law that drives the change in the gap, a separate object from L3
(S27). Modelled only as a property of state histories; no law is selected. -/
def Dynamics (M St : Type*) := (M → St) → Prop

/-- The section 5 quantities are distinct (S30): separate types, so no equation between them can
even be written. No laws are given. -/
structure Capacity where val : ℝ
structure SuppliedWork where val : ℝ
structure RequiredWork where val : ℝ
/-- Density: the energy required to reduce a unit of residual space (S30). No unit or
aggregation rule is selected. -/
structure Density where val : ℝ

/-! ## Open conjectures and hypotheses: named, never asserted (S34, S41; G25) -/

/-- **H1 (Will, G25):** "the surface is an asymptotic limit". As a property of a gap history:
the gap is never zero. It is used only as a stated hypothesis. -/
def H1_SurfaceAsymptoticLimit {M : Type*} (gap : M → ℝ) : Prop := ∀ s, 0 < gap s

end Obelisk
