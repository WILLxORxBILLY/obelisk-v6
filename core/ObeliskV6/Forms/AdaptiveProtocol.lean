import Init

/-!
# Exact transport of finite adaptive protocols

Lean core only. This is the generic operational part of REP-001: a representation that
intertwines every declared primitive branch also intertwines every finite adaptive tree.
Branch states are unnormalized, so zero-weight branches require no division or convention.
The same tree is used on the two state spaces. Its future action may depend on every
previous recorded outcome; it may not depend on an unrecorded carrier label.

The hypotheses explicitly supply an embedding, a retraction, primitive intertwining and
effect compatibility. This module does not construct the Clifford representation, prove
positivity or normalization, or choose a composite-system state cone. Those are separate
obligations for an instance of `Representation`. The result applies to local adaptive
protocols on a declared composite when its primitive maps satisfy these hypotheses;
it makes no claim that feedforward preserves independence of records.

An indexed tree has a finite depth budget and may stop early. For a terminal record its
`eval` is the final effect on the unnormalized branch state; a nonterminal or overlong
record returns `none`. Thus equality of `eval` includes stopping and all terminal effects.
When the final effect is normalization, it is equality of exact record weights.

Classification: CLASSICAL finite-tree induction, organized as the operational JOIN used
by the representation theorem. No external theorem or probabilistic assumption is hidden
in the abstract interface.
-/

namespace ObeliskV6.Forms.AdaptiveProtocol

universe uS uT uA uO uE uW uZ

/-- A history-controlled protocol with a finite depth budget. Each outcome chooses its
own continuation. The same outcome alphabet can include recorded settings or random seeds. -/
inductive Protocol (Action : Type uA) (Outcome : Type uO) (Effect : Type uE) :
    Nat → Type (max uA uO uE) where
  | finish {n : Nat} (effect : Effect) : Protocol Action Outcome Effect n
  | branch {n : Nat} (action : Action)
      (next : Outcome → Protocol Action Outcome Effect n) :
      Protocol Action Outcome Effect (n + 1)

/-- Exact unnormalized branch evaluation, including a terminal effect. -/
def eval {State : Type uS} {Action : Type uA} {Outcome : Type uO}
    {Effect : Type uE} {Weight : Type uW}
    (step : Action → Outcome → State → State)
    (observe : Effect → State → Weight) {n : Nat}
    (protocol : Protocol Action Outcome Effect n) : List Outcome → State → Option Weight :=
  match protocol with
  | .finish effect => fun record state =>
      match record with
      | [] => some (observe effect state)
      | _ :: _ => none
  | .branch action next => fun record state =>
      match record with
      | [] => none
      | outcome :: tail => eval step observe (next outcome) tail (step action outcome state)

/-- Primitive state and effect intertwinings suffice at every finite adaptive depth. -/
theorem eval_intertwines {Source : Type uS} {Target : Type uT}
    {Action : Type uA} {Outcome : Type uO} {Effect : Type uE} {Weight : Type uW}
    (sourceStep : Action → Outcome → Source → Source)
    (targetStep : Action → Outcome → Target → Target)
    (sourceObserve : Effect → Source → Weight)
    (targetObserve : Effect → Target → Weight)
    (map : Source → Target)
    (hstep : ∀ action outcome state,
      targetStep action outcome (map state) = map (sourceStep action outcome state))
    (hobserve : ∀ effect state, targetObserve effect (map state) = sourceObserve effect state)
    {n : Nat} (protocol : Protocol Action Outcome Effect n)
    (record : List Outcome) (state : Source) :
    eval targetStep targetObserve protocol record (map state) =
      eval sourceStep sourceObserve protocol record state := by
  induction protocol generalizing record state with
  | finish effect =>
      cases record with
      | nil => exact congrArg some (hobserve effect state)
      | cons outcome tail => rfl
  | branch action next ih =>
      cases record with
      | nil => simp only [eval]
      | cons outcome tail =>
          simp only [eval]
          rw [hstep]
          exact ih outcome tail (sourceStep action outcome state)

/-- Retain the unnormalized state at a terminal record instead of applying its effect. -/
def terminalState {State : Type uS} {Action : Type uA} {Outcome : Type uO}
    {Effect : Type uE} (step : Action → Outcome → State → State) {n : Nat}
    (protocol : Protocol Action Outcome Effect n) (record : List Outcome)
    (state : State) : Option State :=
  eval step (fun _ state => state) protocol record state

/-- Primitive intertwining also transports the entire terminal branch state. -/
theorem terminalState_intertwines {Source : Type uS} {Target : Type uT}
    {Action : Type uA} {Outcome : Type uO} {Effect : Type uE}
    (sourceStep : Action → Outcome → Source → Source)
    (targetStep : Action → Outcome → Target → Target) (map : Source → Target)
    (hstep : ∀ action outcome state,
      targetStep action outcome (map state) = map (sourceStep action outcome state))
    {n : Nat} (protocol : Protocol Action Outcome Effect n)
    (record : List Outcome) (state : Source) :
    terminalState targetStep protocol record (map state) =
      (terminalState sourceStep protocol record state).map map := by
  induction protocol generalizing record state with
  | finish effect =>
      cases record with
      | nil => rfl
      | cons outcome tail => rfl
  | branch action next ih =>
      cases record with
      | nil => simp only [terminalState, eval, Option.map_none]
      | cons outcome tail =>
          simp only [terminalState, eval]
          rw [hstep]
          exact ih outcome tail (sourceStep action outcome state)

/-- An operational representation with an exact carrier-to-boundary reduction.
Its geometric, order-theoretic and physical validity is an obligation of each instance. -/
structure Representation (Boundary : Type uS) (Carrier : Type uT)
    (Action : Type uA) (Outcome : Type uO) (Effect : Type uE) (Weight : Type uW) where
  boundaryStep : Action → Outcome → Boundary → Boundary
  carrierStep : Action → Outcome → Carrier → Carrier
  boundaryObserve : Effect → Boundary → Weight
  carrierObserve : Effect → Carrier → Weight
  embed : Boundary → Carrier
  retract : Carrier → Boundary
  retract_embed : ∀ state, retract (embed state) = state
  embed_step : ∀ action outcome state,
    carrierStep action outcome (embed state) = embed (boundaryStep action outcome state)
  retract_step : ∀ action outcome state,
    retract (carrierStep action outcome state) = boundaryStep action outcome (retract state)
  observe_retract : ∀ effect state,
    carrierObserve effect state = boundaryObserve effect (retract state)

namespace Representation

variable {Boundary : Type uS} {Carrier : Type uT} {Action : Type uA}
  {Outcome : Type uO} {Effect : Type uE} {Weight : Type uW}
  (R : Representation Boundary Carrier Action Outcome Effect Weight)

/-- A terminal record/effect weight in the boundary description. -/
def boundaryLaw {n : Nat} (protocol : Protocol Action Outcome Effect n)
    (record : List Outcome) (state : Boundary) : Option Weight :=
  eval R.boundaryStep R.boundaryObserve protocol record state

/-- The same terminal record/effect weight in the carrier description. -/
def carrierLaw {n : Nat} (protocol : Protocol Action Outcome Effect n)
    (record : List Outcome) (state : Carrier) : Option Weight :=
  eval R.carrierStep R.carrierObserve protocol record state

/-- The representative intertwines the whole unnormalized terminal branch state. -/
theorem embed_terminalState {n : Nat} (protocol : Protocol Action Outcome Effect n)
    (record : List Outcome) (state : Boundary) :
    terminalState R.carrierStep protocol record (R.embed state) =
      (terminalState R.boundaryStep protocol record state).map R.embed := by
  exact terminalState_intertwines R.boundaryStep R.carrierStep R.embed
    R.embed_step protocol record state

/-- The reduction intertwines the whole unnormalized state on arbitrary carrier inputs. -/
theorem retract_terminalState {n : Nat} (protocol : Protocol Action Outcome Effect n)
    (record : List Outcome) (state : Carrier) :
    (terminalState R.carrierStep protocol record state).map R.retract =
      terminalState R.boundaryStep protocol record (R.retract state) := by
  symm
  apply terminalState_intertwines R.carrierStep R.boundaryStep R.retract
  intro action outcome state
  exact (R.retract_step action outcome state).symm

/-- The chosen representative preserves every finite adaptive record/effect weight. -/
theorem embed_law {n : Nat} (protocol : Protocol Action Outcome Effect n)
    (record : List Outcome) (state : Boundary) :
    R.carrierLaw protocol record (R.embed state) = R.boundaryLaw protocol record state := by
  apply eval_intertwines R.boundaryStep R.carrierStep
    R.boundaryObserve R.carrierObserve R.embed R.embed_step
  intro effect state
  rw [R.observe_retract, R.retract_embed]

/-- The retraction preserves all finite adaptive predictions even off the chosen image. -/
theorem retract_law {n : Nat} (protocol : Protocol Action Outcome Effect n)
    (record : List Outcome) (state : Carrier) :
    R.carrierLaw protocol record state = R.boundaryLaw protocol record (R.retract state) := by
  symm
  apply eval_intertwines R.carrierStep R.boundaryStep
    R.carrierObserve R.boundaryObserve R.retract
  · intro action outcome state
    exact (R.retract_step action outcome state).symm
  · intro effect state
    exact (R.observe_retract effect state).symm

/-- Equality of the complete terminal-record function, not only a selected record. -/
theorem retract_law_function {n : Nat} (protocol : Protocol Action Outcome Effect n)
    (state : Carrier) :
    (fun record => R.carrierLaw protocol record state) =
      (fun record => R.boundaryLaw protocol record (R.retract state)) := by
  funext record
  exact R.retract_law protocol record state

/-- Every deterministic postprocessing of the same record law is preserved. This includes
finite event aggregation once a concrete addition/weight structure is supplied. -/
theorem postprocessing_preserved {Result : Type uZ} {n : Nat}
    (protocol : Protocol Action Outcome Effect n) (state : Carrier)
    (process : (List Outcome → Option Weight) → Result) :
    process (fun record => R.carrierLaw protocol record state) =
      process (fun record => R.boundaryLaw protocol record (R.retract state)) := by
  exact congrArg process (R.retract_law_function protocol state)

/-- Carrier states agree on every declared finite adaptive protocol and terminal effect. -/
def SamePredictions (left right : Carrier) : Prop :=
  ∀ (n : Nat) (protocol : Protocol Action Outcome Effect n) (record : List Outcome),
    R.carrierLaw protocol record left = R.carrierLaw protocol record right

/-- Equality of the boundary reduction is always sufficient for predictive equivalence. -/
theorem same_predictions_of_retract_eq {left right : Carrier}
    (h : R.retract left = R.retract right) : R.SamePredictions left right := by
  intro n protocol record
  rw [R.retract_law, R.retract_law, h]

/-- Separating terminal effects make the boundary reduction exactly the predictive quotient.
No nonempty action alphabet is needed: depth-zero protocols already test the effects. -/
theorem same_predictions_iff_retract_eq
    (separates : ∀ left right : Boundary,
      (∀ effect, R.boundaryObserve effect left = R.boundaryObserve effect right) → left = right)
    (left right : Carrier) :
    R.SamePredictions left right ↔ R.retract left = R.retract right := by
  constructor
  · intro h
    apply separates
    intro effect
    have hzero := h 0 (Protocol.finish effect) []
    change some (R.carrierObserve effect left) = some (R.carrierObserve effect right) at hzero
    have heffect := Option.some.inj hzero
    simpa only [R.observe_retract] using heffect
  · exact R.same_predictions_of_retract_eq

/-- The chosen representative cannot identify distinct boundary states. -/
theorem embed_injective {left right : Boundary} (h : R.embed left = R.embed right) :
    left = right := by
  have h' := congrArg R.retract h
  simpa only [R.retract_embed] using h'

/-- Primitive dynamics descend to the predictive quotient. -/
theorem retract_step_congr (action : Action) (outcome : Outcome) {left right : Carrier}
    (h : R.retract left = R.retract right) :
    R.retract (R.carrierStep action outcome left) =
      R.retract (R.carrierStep action outcome right) := by
  rw [R.retract_step, R.retract_step, h]

/-- Separating effects detect exactly equality of boundary maps through the representation. -/
theorem boundary_maps_eq_iff
    (separates : ∀ left right : Boundary,
      (∀ effect, R.boundaryObserve effect left = R.boundaryObserve effect right) → left = right)
    (first second : Boundary → Boundary) :
    first = second ↔ ∀ state effect,
      R.carrierObserve effect (R.embed (first state)) =
        R.carrierObserve effect (R.embed (second state)) := by
  constructor
  · intro h state effect
    rw [h]
  · intro h
    funext state
    apply separates
    intro effect
    have h' := h state effect
    simpa only [R.observe_retract, R.retract_embed] using h'

/-- Equality of carrier action on canonical representatives is exactly equality of the
induced boundary maps, when both carrier maps intertwine the representatives. -/
theorem image_action_iff_boundary_maps_eq
    (first second : Boundary → Boundary) (carrierFirst carrierSecond : Carrier → Carrier)
    (hfirst : ∀ state, carrierFirst (R.embed state) = R.embed (first state))
    (hsecond : ∀ state, carrierSecond (R.embed state) = R.embed (second state)) :
    (∀ state, carrierFirst (R.embed state) = carrierSecond (R.embed state)) ↔ first = second := by
  constructor
  · intro h
    funext state
    apply R.embed_injective
    rw [← hfirst, ← hsecond]
    exact h state
  · intro h state
    rw [hfirst, hsecond, h]

/-- Equality of observable carrier action on every input is exactly equality of induced
boundary maps. This permits distinct full carrier implementations of the same boundary map. -/
theorem observable_action_iff_boundary_maps_eq
    (first second : Boundary → Boundary) (carrierFirst carrierSecond : Carrier → Carrier)
    (hfirst : ∀ state, R.retract (carrierFirst state) = first (R.retract state))
    (hsecond : ∀ state, R.retract (carrierSecond state) = second (R.retract state)) :
    (∀ state, R.retract (carrierFirst state) = R.retract (carrierSecond state)) ↔
      first = second := by
  constructor
  · intro h
    funext state
    have h' := h (R.embed state)
    simpa only [hfirst, hsecond, R.retract_embed] using h'
  · intro h state
    rw [hfirst, hsecond, h]

end Representation
end ObeliskV6.Forms.AdaptiveProtocol
