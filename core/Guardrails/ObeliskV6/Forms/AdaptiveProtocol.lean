import ObeliskV6.Forms.AdaptiveProtocol

/-! # Guard entries for `ObeliskV6.Forms.AdaptiveProtocol`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.AdaptiveProtocol — `core/ObeliskV6/Forms/AdaptiveProtocol.lean` -/

/--
info: inductive ObeliskV6.Forms.AdaptiveProtocol.Protocol.{uA, uO, uE} : Type uA →
  Type uO → Type uE → Nat → Type (max uA uO uE)
number of parameters: 3
constructors:
ObeliskV6.Forms.AdaptiveProtocol.Protocol.finish : {Action : Type uA} →
  {Outcome : Type uO} →
    {Effect : Type uE} → {n : Nat} → Effect → ObeliskV6.Forms.AdaptiveProtocol.Protocol Action Outcome Effect n
ObeliskV6.Forms.AdaptiveProtocol.Protocol.branch : {Action : Type uA} →
  {Outcome : Type uO} →
    {Effect : Type uE} →
      {n : Nat} →
        Action →
          (Outcome → ObeliskV6.Forms.AdaptiveProtocol.Protocol Action Outcome Effect n) →
            ObeliskV6.Forms.AdaptiveProtocol.Protocol Action Outcome Effect (n + 1)
-/
#guard_msgs in
#print ObeliskV6.Forms.AdaptiveProtocol.Protocol

/--
info: def ObeliskV6.Forms.AdaptiveProtocol.eval.{uS, uA, uO, uE, uW} : {State : Type uS} →
  {Action : Type uA} →
    {Outcome : Type uO} →
      {Effect : Type uE} →
        {Weight : Type uW} →
          (Action → Outcome → State → State) →
            (Effect → State → Weight) →
              {n : Nat} →
                ObeliskV6.Forms.AdaptiveProtocol.Protocol Action Outcome Effect n →
                  List Outcome → State → Option Weight :=
fun {State : Type uS} {Action : Type uA} {Outcome : Type uO} {Effect : Type uE} {Weight : Type uW}
    (step : Action → Outcome → State → State) (observe : Effect → State → Weight) {n : Nat}
    (protocol : ObeliskV6.Forms.AdaptiveProtocol.Protocol Action Outcome Effect n) =>
  ObeliskV6.Forms.AdaptiveProtocol.Protocol.brecOn (motive :=
    fun {n : Nat} (protocol : ObeliskV6.Forms.AdaptiveProtocol.Protocol Action Outcome Effect n) =>
    List Outcome → State → Option Weight) protocol
    (@ObeliskV6.Forms.AdaptiveProtocol.eval._f State Action Outcome Effect Weight step observe)
-/
#guard_msgs in
#print ObeliskV6.Forms.AdaptiveProtocol.eval

/--
info: 'ObeliskV6.Forms.AdaptiveProtocol.eval_intertwines' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.AdaptiveProtocol.eval_intertwines

/--
info: ObeliskV6.Forms.AdaptiveProtocol.eval_intertwines.{uS, uT, uA, uO, uE, uW} {Source : Type uS} {Target : Type uT}
  {Action : Type uA} {Outcome : Type uO} {Effect : Type uE} {Weight : Type uW}
  (sourceStep : Action → Outcome → Source → Source) (targetStep : Action → Outcome → Target → Target)
  (sourceObserve : Effect → Source → Weight) (targetObserve : Effect → Target → Weight) (map : Source → Target)
  (hstep :
    ∀ (action : Action) (outcome : Outcome) (state : Source),
      targetStep action outcome (map state) = map (sourceStep action outcome state))
  (hobserve : ∀ (effect : Effect) (state : Source), targetObserve effect (map state) = sourceObserve effect state)
  {n : Nat} (protocol : ObeliskV6.Forms.AdaptiveProtocol.Protocol Action Outcome Effect n) (record : List Outcome)
  (state : Source) :
  ObeliskV6.Forms.AdaptiveProtocol.eval targetStep targetObserve protocol record (map state) =
    ObeliskV6.Forms.AdaptiveProtocol.eval sourceStep sourceObserve protocol record state
-/
#guard_msgs in
#check ObeliskV6.Forms.AdaptiveProtocol.eval_intertwines

/--
info: def ObeliskV6.Forms.AdaptiveProtocol.terminalState.{uS, uA, uO, uE} : {State : Type uS} →
  {Action : Type uA} →
    {Outcome : Type uO} →
      {Effect : Type uE} →
        (Action → Outcome → State → State) →
          {n : Nat} →
            ObeliskV6.Forms.AdaptiveProtocol.Protocol Action Outcome Effect n → List Outcome → State → Option State :=
fun {State : Type uS} {Action : Type uA} {Outcome : Type uO} {Effect : Type uE}
    (step : Action → Outcome → State → State) {n : Nat}
    (protocol : ObeliskV6.Forms.AdaptiveProtocol.Protocol Action Outcome Effect n) (record : List Outcome)
    (state : State) =>
  ObeliskV6.Forms.AdaptiveProtocol.eval step (fun (x : Effect) (state : State) => state) protocol record state
-/
#guard_msgs in
#print ObeliskV6.Forms.AdaptiveProtocol.terminalState

/--
info: 'ObeliskV6.Forms.AdaptiveProtocol.terminalState_intertwines' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.AdaptiveProtocol.terminalState_intertwines

/--
info: ObeliskV6.Forms.AdaptiveProtocol.terminalState_intertwines.{uS, uT, uA, uO, uE} {Source : Type uS} {Target : Type uT}
  {Action : Type uA} {Outcome : Type uO} {Effect : Type uE} (sourceStep : Action → Outcome → Source → Source)
  (targetStep : Action → Outcome → Target → Target) (map : Source → Target)
  (hstep :
    ∀ (action : Action) (outcome : Outcome) (state : Source),
      targetStep action outcome (map state) = map (sourceStep action outcome state))
  {n : Nat} (protocol : ObeliskV6.Forms.AdaptiveProtocol.Protocol Action Outcome Effect n) (record : List Outcome)
  (state : Source) :
  ObeliskV6.Forms.AdaptiveProtocol.terminalState targetStep protocol record (map state) =
    Option.map map (ObeliskV6.Forms.AdaptiveProtocol.terminalState sourceStep protocol record state)
-/
#guard_msgs in
#check ObeliskV6.Forms.AdaptiveProtocol.terminalState_intertwines

/--
info: structure ObeliskV6.Forms.AdaptiveProtocol.Representation.{uS, uT, uA, uO, uE, uW} (Boundary : Type uS)
  (Carrier : Type uT) (Action : Type uA) (Outcome : Type uO) (Effect : Type uE) (Weight : Type uW) :
  Type (max (max (max (max (max uA uE) uO) uS) uT) uW)
number of parameters: 6
fields:
  ObeliskV6.Forms.AdaptiveProtocol.Representation.boundaryStep : Action → Outcome → Boundary → Boundary
  ObeliskV6.Forms.AdaptiveProtocol.Representation.carrierStep : Action → Outcome → Carrier → Carrier
  ObeliskV6.Forms.AdaptiveProtocol.Representation.boundaryObserve : Effect → Boundary → Weight
  ObeliskV6.Forms.AdaptiveProtocol.Representation.carrierObserve : Effect → Carrier → Weight
  ObeliskV6.Forms.AdaptiveProtocol.Representation.embed : Boundary → Carrier
  ObeliskV6.Forms.AdaptiveProtocol.Representation.retract : Carrier → Boundary
  ObeliskV6.Forms.AdaptiveProtocol.Representation.retract_embed : ∀ (state : Boundary),
      self.retract (self.embed state) = state
  ObeliskV6.Forms.AdaptiveProtocol.Representation.embed_step : ∀ (action : Action) (outcome : Outcome)
      (state : Boundary),
      self.carrierStep action outcome (self.embed state) = self.embed (self.boundaryStep action outcome state)
  ObeliskV6.Forms.AdaptiveProtocol.Representation.retract_step : ∀ (action : Action) (outcome : Outcome)
      (state : Carrier),
      self.retract (self.carrierStep action outcome state) = self.boundaryStep action outcome (self.retract state)
  ObeliskV6.Forms.AdaptiveProtocol.Representation.observe_retract : ∀ (effect : Effect) (state : Carrier),
      self.carrierObserve effect state = self.boundaryObserve effect (self.retract state)
constructor:
  ObeliskV6.Forms.AdaptiveProtocol.Representation.mk.{uS, uT, uA, uO, uE, uW} {Boundary : Type uS} {Carrier : Type uT}
    {Action : Type uA} {Outcome : Type uO} {Effect : Type uE} {Weight : Type uW}
    (boundaryStep : Action → Outcome → Boundary → Boundary) (carrierStep : Action → Outcome → Carrier → Carrier)
    (boundaryObserve : Effect → Boundary → Weight) (carrierObserve : Effect → Carrier → Weight)
    (embed : Boundary → Carrier) (retract : Carrier → Boundary)
    (retract_embed : ∀ (state : Boundary), retract (embed state) = state)
    (embed_step :
      ∀ (action : Action) (outcome : Outcome) (state : Boundary),
        carrierStep action outcome (embed state) = embed (boundaryStep action outcome state))
    (retract_step :
      ∀ (action : Action) (outcome : Outcome) (state : Carrier),
        retract (carrierStep action outcome state) = boundaryStep action outcome (retract state))
    (observe_retract :
      ∀ (effect : Effect) (state : Carrier), carrierObserve effect state = boundaryObserve effect (retract state)) :
    ObeliskV6.Forms.AdaptiveProtocol.Representation Boundary Carrier Action Outcome Effect Weight
-/
#guard_msgs in
#print ObeliskV6.Forms.AdaptiveProtocol.Representation

/--
info: def ObeliskV6.Forms.AdaptiveProtocol.Representation.boundaryLaw.{uS, uT, uA, uO, uE, uW} : {Boundary : Type uS} →
  {Carrier : Type uT} →
    {Action : Type uA} →
      {Outcome : Type uO} →
        {Effect : Type uE} →
          {Weight : Type uW} →
            ObeliskV6.Forms.AdaptiveProtocol.Representation Boundary Carrier Action Outcome Effect Weight →
              {n : Nat} →
                ObeliskV6.Forms.AdaptiveProtocol.Protocol Action Outcome Effect n →
                  List Outcome → Boundary → Option Weight :=
fun {Boundary : Type uS} {Carrier : Type uT} {Action : Type uA} {Outcome : Type uO} {Effect : Type uE}
    {Weight : Type uW}
    (R : ObeliskV6.Forms.AdaptiveProtocol.Representation Boundary Carrier Action Outcome Effect Weight) {n : Nat}
    (protocol : ObeliskV6.Forms.AdaptiveProtocol.Protocol Action Outcome Effect n) (record : List Outcome)
    (state : Boundary) =>
  ObeliskV6.Forms.AdaptiveProtocol.eval R.boundaryStep R.boundaryObserve protocol record state
-/
#guard_msgs in
#print ObeliskV6.Forms.AdaptiveProtocol.Representation.boundaryLaw

/--
info: def ObeliskV6.Forms.AdaptiveProtocol.Representation.carrierLaw.{uS, uT, uA, uO, uE, uW} : {Boundary : Type uS} →
  {Carrier : Type uT} →
    {Action : Type uA} →
      {Outcome : Type uO} →
        {Effect : Type uE} →
          {Weight : Type uW} →
            ObeliskV6.Forms.AdaptiveProtocol.Representation Boundary Carrier Action Outcome Effect Weight →
              {n : Nat} →
                ObeliskV6.Forms.AdaptiveProtocol.Protocol Action Outcome Effect n →
                  List Outcome → Carrier → Option Weight :=
fun {Boundary : Type uS} {Carrier : Type uT} {Action : Type uA} {Outcome : Type uO} {Effect : Type uE}
    {Weight : Type uW}
    (R : ObeliskV6.Forms.AdaptiveProtocol.Representation Boundary Carrier Action Outcome Effect Weight) {n : Nat}
    (protocol : ObeliskV6.Forms.AdaptiveProtocol.Protocol Action Outcome Effect n) (record : List Outcome)
    (state : Carrier) =>
  ObeliskV6.Forms.AdaptiveProtocol.eval R.carrierStep R.carrierObserve protocol record state
-/
#guard_msgs in
#print ObeliskV6.Forms.AdaptiveProtocol.Representation.carrierLaw

/--
info: 'ObeliskV6.Forms.AdaptiveProtocol.Representation.embed_terminalState' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.AdaptiveProtocol.Representation.embed_terminalState

/--
info: ObeliskV6.Forms.AdaptiveProtocol.Representation.embed_terminalState.{uS, uT, uA, uO, uE, uW} {Boundary : Type uS}
  {Carrier : Type uT} {Action : Type uA} {Outcome : Type uO} {Effect : Type uE} {Weight : Type uW}
  (R : ObeliskV6.Forms.AdaptiveProtocol.Representation Boundary Carrier Action Outcome Effect Weight) {n : Nat}
  (protocol : ObeliskV6.Forms.AdaptiveProtocol.Protocol Action Outcome Effect n) (record : List Outcome)
  (state : Boundary) :
  ObeliskV6.Forms.AdaptiveProtocol.terminalState R.carrierStep protocol record (R.embed state) =
    Option.map R.embed (ObeliskV6.Forms.AdaptiveProtocol.terminalState R.boundaryStep protocol record state)
-/
#guard_msgs in
#check ObeliskV6.Forms.AdaptiveProtocol.Representation.embed_terminalState

/--
info: 'ObeliskV6.Forms.AdaptiveProtocol.Representation.retract_terminalState' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.AdaptiveProtocol.Representation.retract_terminalState

/--
info: ObeliskV6.Forms.AdaptiveProtocol.Representation.retract_terminalState.{uS, uT, uA, uO, uE, uW} {Boundary : Type uS}
  {Carrier : Type uT} {Action : Type uA} {Outcome : Type uO} {Effect : Type uE} {Weight : Type uW}
  (R : ObeliskV6.Forms.AdaptiveProtocol.Representation Boundary Carrier Action Outcome Effect Weight) {n : Nat}
  (protocol : ObeliskV6.Forms.AdaptiveProtocol.Protocol Action Outcome Effect n) (record : List Outcome)
  (state : Carrier) :
  Option.map R.retract (ObeliskV6.Forms.AdaptiveProtocol.terminalState R.carrierStep protocol record state) =
    ObeliskV6.Forms.AdaptiveProtocol.terminalState R.boundaryStep protocol record (R.retract state)
-/
#guard_msgs in
#check ObeliskV6.Forms.AdaptiveProtocol.Representation.retract_terminalState

/--
info: 'ObeliskV6.Forms.AdaptiveProtocol.Representation.embed_law' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.AdaptiveProtocol.Representation.embed_law

/--
info: ObeliskV6.Forms.AdaptiveProtocol.Representation.embed_law.{uS, uT, uA, uO, uE, uW} {Boundary : Type uS}
  {Carrier : Type uT} {Action : Type uA} {Outcome : Type uO} {Effect : Type uE} {Weight : Type uW}
  (R : ObeliskV6.Forms.AdaptiveProtocol.Representation Boundary Carrier Action Outcome Effect Weight) {n : Nat}
  (protocol : ObeliskV6.Forms.AdaptiveProtocol.Protocol Action Outcome Effect n) (record : List Outcome)
  (state : Boundary) : R.carrierLaw protocol record (R.embed state) = R.boundaryLaw protocol record state
-/
#guard_msgs in
#check ObeliskV6.Forms.AdaptiveProtocol.Representation.embed_law

/--
info: 'ObeliskV6.Forms.AdaptiveProtocol.Representation.retract_law' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.AdaptiveProtocol.Representation.retract_law

/--
info: ObeliskV6.Forms.AdaptiveProtocol.Representation.retract_law.{uS, uT, uA, uO, uE, uW} {Boundary : Type uS}
  {Carrier : Type uT} {Action : Type uA} {Outcome : Type uO} {Effect : Type uE} {Weight : Type uW}
  (R : ObeliskV6.Forms.AdaptiveProtocol.Representation Boundary Carrier Action Outcome Effect Weight) {n : Nat}
  (protocol : ObeliskV6.Forms.AdaptiveProtocol.Protocol Action Outcome Effect n) (record : List Outcome)
  (state : Carrier) : R.carrierLaw protocol record state = R.boundaryLaw protocol record (R.retract state)
-/
#guard_msgs in
#check ObeliskV6.Forms.AdaptiveProtocol.Representation.retract_law

/--
info: 'ObeliskV6.Forms.AdaptiveProtocol.Representation.retract_law_function' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.AdaptiveProtocol.Representation.retract_law_function

/--
info: ObeliskV6.Forms.AdaptiveProtocol.Representation.retract_law_function.{uS, uT, uA, uO, uE, uW} {Boundary : Type uS}
  {Carrier : Type uT} {Action : Type uA} {Outcome : Type uO} {Effect : Type uE} {Weight : Type uW}
  (R : ObeliskV6.Forms.AdaptiveProtocol.Representation Boundary Carrier Action Outcome Effect Weight) {n : Nat}
  (protocol : ObeliskV6.Forms.AdaptiveProtocol.Protocol Action Outcome Effect n) (state : Carrier) :
  (fun (record : List Outcome) => R.carrierLaw protocol record state) = fun (record : List Outcome) =>
    R.boundaryLaw protocol record (R.retract state)
-/
#guard_msgs in
#check ObeliskV6.Forms.AdaptiveProtocol.Representation.retract_law_function

/--
info: 'ObeliskV6.Forms.AdaptiveProtocol.Representation.postprocessing_preserved' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.AdaptiveProtocol.Representation.postprocessing_preserved

/--
info: ObeliskV6.Forms.AdaptiveProtocol.Representation.postprocessing_preserved.{uS, uT, uA, uO, uE, uW, uZ}
  {Boundary : Type uS} {Carrier : Type uT} {Action : Type uA} {Outcome : Type uO} {Effect : Type uE} {Weight : Type uW}
  (R : ObeliskV6.Forms.AdaptiveProtocol.Representation Boundary Carrier Action Outcome Effect Weight) {Result : Type uZ}
  {n : Nat} (protocol : ObeliskV6.Forms.AdaptiveProtocol.Protocol Action Outcome Effect n) (state : Carrier)
  (process : (List Outcome → Option Weight) → Result) :
  (process fun (record : List Outcome) => R.carrierLaw protocol record state) =
    process fun (record : List Outcome) => R.boundaryLaw protocol record (R.retract state)
-/
#guard_msgs in
#check ObeliskV6.Forms.AdaptiveProtocol.Representation.postprocessing_preserved

/--
info: def ObeliskV6.Forms.AdaptiveProtocol.Representation.SamePredictions.{uS, uT, uA, uO, uE, uW} : {Boundary : Type uS} →
  {Carrier : Type uT} →
    {Action : Type uA} →
      {Outcome : Type uO} →
        {Effect : Type uE} →
          {Weight : Type uW} →
            ObeliskV6.Forms.AdaptiveProtocol.Representation Boundary Carrier Action Outcome Effect Weight →
              Carrier → Carrier → Prop :=
fun {Boundary : Type uS} {Carrier : Type uT} {Action : Type uA} {Outcome : Type uO} {Effect : Type uE}
    {Weight : Type uW}
    (R : ObeliskV6.Forms.AdaptiveProtocol.Representation Boundary Carrier Action Outcome Effect Weight)
    (left right : Carrier) =>
  ∀ (n : Nat) (protocol : ObeliskV6.Forms.AdaptiveProtocol.Protocol Action Outcome Effect n) (record : List Outcome),
    R.carrierLaw protocol record left = R.carrierLaw protocol record right
-/
#guard_msgs in
#print ObeliskV6.Forms.AdaptiveProtocol.Representation.SamePredictions

/--
info: 'ObeliskV6.Forms.AdaptiveProtocol.Representation.same_predictions_of_retract_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.AdaptiveProtocol.Representation.same_predictions_of_retract_eq

/--
info: ObeliskV6.Forms.AdaptiveProtocol.Representation.same_predictions_of_retract_eq.{uS, uT, uA, uO, uE, uW}
  {Boundary : Type uS} {Carrier : Type uT} {Action : Type uA} {Outcome : Type uO} {Effect : Type uE} {Weight : Type uW}
  (R : ObeliskV6.Forms.AdaptiveProtocol.Representation Boundary Carrier Action Outcome Effect Weight)
  {left right : Carrier} (h : R.retract left = R.retract right) : R.SamePredictions left right
-/
#guard_msgs in
#check ObeliskV6.Forms.AdaptiveProtocol.Representation.same_predictions_of_retract_eq

/--
info: 'ObeliskV6.Forms.AdaptiveProtocol.Representation.same_predictions_iff_retract_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.AdaptiveProtocol.Representation.same_predictions_iff_retract_eq

/--
info: ObeliskV6.Forms.AdaptiveProtocol.Representation.same_predictions_iff_retract_eq.{uS, uT, uA, uO, uE, uW}
  {Boundary : Type uS} {Carrier : Type uT} {Action : Type uA} {Outcome : Type uO} {Effect : Type uE} {Weight : Type uW}
  (R : ObeliskV6.Forms.AdaptiveProtocol.Representation Boundary Carrier Action Outcome Effect Weight)
  (separates :
    ∀ (left right : Boundary),
      (∀ (effect : Effect), R.boundaryObserve effect left = R.boundaryObserve effect right) → left = right)
  (left right : Carrier) : R.SamePredictions left right ↔ R.retract left = R.retract right
-/
#guard_msgs in
#check ObeliskV6.Forms.AdaptiveProtocol.Representation.same_predictions_iff_retract_eq

/--
info: 'ObeliskV6.Forms.AdaptiveProtocol.Representation.embed_injective' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.AdaptiveProtocol.Representation.embed_injective

/--
info: ObeliskV6.Forms.AdaptiveProtocol.Representation.embed_injective.{uS, uT, uA, uO, uE, uW} {Boundary : Type uS}
  {Carrier : Type uT} {Action : Type uA} {Outcome : Type uO} {Effect : Type uE} {Weight : Type uW}
  (R : ObeliskV6.Forms.AdaptiveProtocol.Representation Boundary Carrier Action Outcome Effect Weight)
  {left right : Boundary} (h : R.embed left = R.embed right) : left = right
-/
#guard_msgs in
#check ObeliskV6.Forms.AdaptiveProtocol.Representation.embed_injective

/--
info: 'ObeliskV6.Forms.AdaptiveProtocol.Representation.retract_step_congr' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.AdaptiveProtocol.Representation.retract_step_congr

/--
info: ObeliskV6.Forms.AdaptiveProtocol.Representation.retract_step_congr.{uS, uT, uA, uO, uE, uW} {Boundary : Type uS}
  {Carrier : Type uT} {Action : Type uA} {Outcome : Type uO} {Effect : Type uE} {Weight : Type uW}
  (R : ObeliskV6.Forms.AdaptiveProtocol.Representation Boundary Carrier Action Outcome Effect Weight) (action : Action)
  (outcome : Outcome) {left right : Carrier} (h : R.retract left = R.retract right) :
  R.retract (R.carrierStep action outcome left) = R.retract (R.carrierStep action outcome right)
-/
#guard_msgs in
#check ObeliskV6.Forms.AdaptiveProtocol.Representation.retract_step_congr

/--
info: 'ObeliskV6.Forms.AdaptiveProtocol.Representation.boundary_maps_eq_iff' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.AdaptiveProtocol.Representation.boundary_maps_eq_iff

/--
info: ObeliskV6.Forms.AdaptiveProtocol.Representation.boundary_maps_eq_iff.{uS, uT, uA, uO, uE, uW} {Boundary : Type uS}
  {Carrier : Type uT} {Action : Type uA} {Outcome : Type uO} {Effect : Type uE} {Weight : Type uW}
  (R : ObeliskV6.Forms.AdaptiveProtocol.Representation Boundary Carrier Action Outcome Effect Weight)
  (separates :
    ∀ (left right : Boundary),
      (∀ (effect : Effect), R.boundaryObserve effect left = R.boundaryObserve effect right) → left = right)
  (first second : Boundary → Boundary) :
  first = second ↔
    ∀ (state : Boundary) (effect : Effect),
      R.carrierObserve effect (R.embed (first state)) = R.carrierObserve effect (R.embed (second state))
-/
#guard_msgs in
#check ObeliskV6.Forms.AdaptiveProtocol.Representation.boundary_maps_eq_iff

/--
info: 'ObeliskV6.Forms.AdaptiveProtocol.Representation.image_action_iff_boundary_maps_eq' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.AdaptiveProtocol.Representation.image_action_iff_boundary_maps_eq

/--
info: ObeliskV6.Forms.AdaptiveProtocol.Representation.image_action_iff_boundary_maps_eq.{uS, uT, uA, uO, uE, uW}
  {Boundary : Type uS} {Carrier : Type uT} {Action : Type uA} {Outcome : Type uO} {Effect : Type uE} {Weight : Type uW}
  (R : ObeliskV6.Forms.AdaptiveProtocol.Representation Boundary Carrier Action Outcome Effect Weight)
  (first second : Boundary → Boundary) (carrierFirst carrierSecond : Carrier → Carrier)
  (hfirst : ∀ (state : Boundary), carrierFirst (R.embed state) = R.embed (first state))
  (hsecond : ∀ (state : Boundary), carrierSecond (R.embed state) = R.embed (second state)) :
  (∀ (state : Boundary), carrierFirst (R.embed state) = carrierSecond (R.embed state)) ↔ first = second
-/
#guard_msgs in
#check ObeliskV6.Forms.AdaptiveProtocol.Representation.image_action_iff_boundary_maps_eq

/--
info: 'ObeliskV6.Forms.AdaptiveProtocol.Representation.observable_action_iff_boundary_maps_eq' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.AdaptiveProtocol.Representation.observable_action_iff_boundary_maps_eq

/--
info: ObeliskV6.Forms.AdaptiveProtocol.Representation.observable_action_iff_boundary_maps_eq.{uS, uT, uA, uO, uE, uW}
  {Boundary : Type uS} {Carrier : Type uT} {Action : Type uA} {Outcome : Type uO} {Effect : Type uE} {Weight : Type uW}
  (R : ObeliskV6.Forms.AdaptiveProtocol.Representation Boundary Carrier Action Outcome Effect Weight)
  (first second : Boundary → Boundary) (carrierFirst carrierSecond : Carrier → Carrier)
  (hfirst : ∀ (state : Carrier), R.retract (carrierFirst state) = first (R.retract state))
  (hsecond : ∀ (state : Carrier), R.retract (carrierSecond state) = second (R.retract state)) :
  (∀ (state : Carrier), R.retract (carrierFirst state) = R.retract (carrierSecond state)) ↔ first = second
-/
#guard_msgs in
#check ObeliskV6.Forms.AdaptiveProtocol.Representation.observable_action_iff_boundary_maps_eq
