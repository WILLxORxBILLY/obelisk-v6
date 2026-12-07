
/-! **Carried into v6** from obelisk-v3 `lean/Canon/Obelisk/State.lean` (Lean 4.34, Mathlib v4.34.0). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels such as `R-026` are v3's. -/

/-
Obelisk Stage 3, Slice 2: `canon/state.md`, the parts that can be checked.

Lean 4.34.0 core, no dependencies.

`canon/state.md` contains no derived theorem and no corollary. What can be checked is:

* state 3.4 with measurement 2.4, 3.4 and 7.5: the gap is defined from configuration, so two
  complete states with the same configuration have the same gap. Proved for every drawing
  rule and every volume function.
* The clauses of state 2.3, 3.2 and 3.3 that say something can happen or need not happen.
  Each is shown by a witness.

The witnesses use `ToyState`, a two-bit model declared here for these proofs only. It is not
a realization of Obelisk and nothing about any realization follows from it. A witness shows
that a clause is consistent: that the thing it calls possible does occur in some model in
which the next complete state is a function of the present complete state (state 4.3, in its
deterministic reading).
-/

namespace ObeliskV3

/-! ### The gap depends on configuration only -/

section Gap

variable {State Config Region α : Type} [Sub α]

/-- `G(X) = vol(S(Cfg(X))) - vol(C)` (measurement 3.4), for an arbitrary configuration map
`Cfg`, an arbitrary drawing rule `S` and an arbitrary volume function. -/
def gapOf (Cfg : State → Config) (S : Config → Region) (vol : Region → α) (volC : α)
    (X : State) : α := vol (S (Cfg X)) - volC

/-- state 3.4, measurement 2.4 and 7.5: complete states with the same configuration have the
same gap, whatever else differs between them. -/
theorem gap_depends_on_configuration_only (Cfg : State → Config) (S : Config → Region)
    (vol : Region → α) (volC : α) (X Y : State) (h : Cfg X = Cfg Y) :
    gapOf Cfg S vol volC X = gapOf Cfg S vol volC Y := by
  simp only [gapOf, h]

end Gap

/-! ### Witness models -/

/-- A two-bit model of a complete state: a configuration bit and a trace bit. Declared for
the witnesses below only. -/
structure ToyState where
  cfg : Bool
  trace : Bool
  deriving DecidableEq

/-- A transition in which the trace bit affects the next configuration. -/
def ToyState.stepWithHistory (x : ToyState) : ToyState := ⟨xor x.cfg x.trace, x.trace⟩

/-- A transition in which the trace bit affects nothing. -/
def ToyState.stepWithoutHistory (x : ToyState) : ToyState := ⟨!x.cfg, x.trace⟩

/-- state 3.2: two complete states can agree in present configuration while differing in
trace and in their subsequent transitions. -/
theorem same_configuration_different_trace_and_future :
    ∃ x y : ToyState, x.cfg = y.cfg ∧ x.trace ≠ y.trace ∧
      x.stepWithHistory.cfg ≠ y.stepWithHistory.cfg :=
  ⟨⟨false, false⟩, ⟨false, true⟩, by decide⟩

/-- state 3.2: trace need not be recoverable from the present configuration. No function of
the configuration returns the trace. -/
theorem trace_not_recoverable_from_configuration :
    ¬ ∃ f : Bool → Bool, ∀ x : ToyState, x.trace = f x.cfg := by
  intro ⟨f, hf⟩
  have h1 := hf ⟨false, false⟩
  have h2 := hf ⟨false, true⟩
  simp only at h1 h2
  rw [← h1] at h2
  exact absurd h2 (by decide)

/-- state 2.3: a configuration need not be sufficient to determine what happens later. No
function of the configuration returns the next configuration. -/
theorem configuration_not_sufficient :
    ¬ ∃ f : Bool → Bool, ∀ x : ToyState, x.stepWithHistory.cfg = f x.cfg := by
  intro ⟨f, hf⟩
  have h1 := hf ⟨false, false⟩
  have h2 := hf ⟨false, true⟩
  simp only [ToyState.stepWithHistory, Bool.xor_false, Bool.false_xor] at h1 h2
  rw [← h1] at h2
  exact absurd h2 (by decide)

/-- state 3.3: history dependence is not required. In this second model the next
configuration is a function of the present configuration. -/
theorem history_dependence_not_required :
    ∀ x y : ToyState, x.cfg = y.cfg → x.stepWithoutHistory.cfg = y.stepWithoutHistory.cfg := by
  intro x y h
  simp only [ToyState.stepWithoutHistory, h]

/-- state 3.4: trace can affect a later gap through the transition while the present gap is
the same. Here the "gap" is any function `g` of the configuration that separates the two
configurations. -/
theorem trace_reaches_later_gap_through_transition (g : Bool → Nat) (hg : g false ≠ g true) :
    ∃ x y : ToyState, g x.cfg = g y.cfg ∧ g x.stepWithHistory.cfg ≠ g y.stepWithHistory.cfg :=
  ⟨⟨false, false⟩, ⟨false, true⟩, rfl, by
    simp only [ToyState.stepWithHistory, Bool.xor_false, Bool.false_xor]; exact hg⟩

end ObeliskV3
