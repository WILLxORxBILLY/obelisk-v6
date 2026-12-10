import Mathlib

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/Core.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Axiom, local space, content, agents, states (RULES.md §A–B)

Sources: S10, S11, S23, S41 (A defines its space; the model does not select A); S24 (content
filling the space; unexpressed content is stateless); S28 item 2 (state is the configuration at
a moment); Will's answers of 2026-10-11 in GAPS.md: G04 (moments), G06 (invocation), G07, G21
(a state is the expressions present at its moment), G25 (H1), G27 and Q10b (agents).

Status: approved encoding, not ratified. Will approved the formal encoding in five items (S52,
2026-10-11/12, [the owner's words; kept in the source repository]); the original header said
[the owner's words; kept in the source repository]. Later rulings are applied by TC-020 (2026-10-22) and TC-030 (2026-10-29; Will,
W-071: [the owner's words; kept in the source repository]; tracker #107), which edits this file. The original is kept byte-for-byte at
`history/2026-10-29-canonicle-originals/Obelisk/Core.lean`.

TC-030 changes here: `Agents` no longer says that an agent is a cluster of content; it encodes
Will's reading of 2026-10-29 (W-054, "3": an agent [the owner's words; kept in the source repository]). `Configurations`, `HasState` and
`stateless_of_unexpressed` are kept, marked as the encoding of the older units: content and
expression are no longer units, cells are (W-018: [the owner's words; kept in the source repository]), and whether a cell with activation 0 is present is not yet said.
-/

namespace ObeliskV1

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

/-! ## Agents (W-054), and the older units: content, expressions, states -/

/-- Agents (Will, 2026-10-29, W-054, answering "3"): an agent [the owner's words; kept in the source repository]. Its reference
configuration is the target pattern, an attractor: the cells it moves tend toward it and return to
it when disturbed. `Agent` is its own type and no field maps an agent to a cell or to a set of
cells, so an agent is not one cell and not a cluster of cells. The target is a separate field, so
it is a separate role from the present configuration (S54); it is given per moment with no law
for how it changes, so no target-adaptation law is selected and the fixed target is the case of a
constant field (S54). What a target pattern is made of is left as the type `Pattern`.
`GoalDirected` names the defining property; no test for it is given, as for operativity (§1).
Nothing here says how cells move (W-050). `nestedIn` carries S48's words [the owner's words; kept in the source repository]; what containment means for agents that are not sets of cells is not yet said.
L2 is never computed from agents (G14; S48; W-055: [the owner's words; kept in the source repository]).

TC-030 (tracker #107) removed the 2026-10-11 fields `cluster : Agent → Set Content` and
`cluster_nonempty` (an agent as a cluster of content, G27/Q10b), which W-008 had already reworded
and W-054 sets aside ([the owner's words; kept in the source repository]); the original is in the dated copy. No theorem used
them. -/
structure Agents (M Agent Pattern : Type*) where
  /-- The agent's target pattern (its reference configuration) at each moment. -/
  target : Agent → M → Pattern
  nestedIn : Agent → Agent → Prop
  /-- The agent moves cells toward its target pattern and back to it when disturbed (W-054). -/
  GoalDirected : Agent → Prop

/-- Expressions at moments, and the configuration at each moment (S28 item 2; G07, G21).
Older units (TC-030 note): content and expression are no longer units (W-018); in the cell era the
configuration is the cells present at the moment, each at its position (`Cells.present` and
`Cells.place` in `Obelisk/Cells.lean`). Kept as the encoding of the older units. -/
structure Configurations (M Content Expression : Type*) where
  expresses : Expression → Content
  moment : Expression → M
  /-- The expressions present at a moment: the state at that moment. -/
  config : M → Set Expression
  config_moment : ∀ s e, e ∈ config s → moment e = s

namespace Configurations

variable {M Ct Ex : Type*} (C : Configurations M Ct Ex)

/-- Content has a state at a moment only through an expression present then (S24). Older units;
see `stateless_of_unexpressed`. -/
def HasState (c : Ct) (s : M) : Prop := ∃ e ∈ C.config s, C.expresses e = c

/-- "The content, if not expressed, is stateless" (S24), as a theorem of the definition.
Older units (TC-030 note): it has no referent for cells (W-018; register row CL-119); it stays true
of the older encoding, and whether a cell with activation 0 is present is not yet said. -/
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

/-- **H1 (Will, G25):** [the owner's words; kept in the source repository]. As a property of a gap history:
the gap is never zero. It is used only as a stated hypothesis. -/
def H1_SurfaceAsymptoticLimit {M : Type*} (gap : M → ℝ) : Prop := ∀ s, 0 < gap s

end ObeliskV1
