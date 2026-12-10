import ObeliskV6.Analysis.Information.LiftChain

/-! # Guard entries for `ObeliskV6.Analysis.Information.LiftChain`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.LiftChain — `ObeliskV6/Analysis/Information/LiftChain.lean` -/

/--
info: def ObeliskV6.Analysis.Information.LiftChain.push.{u_1, u_2} : {X : Type u_1} →
  {B : Type u_2} → [Fintype X] → [DecidableEq B] → (X → B) → (X → ℝ) → B → ℝ :=
fun {X : Type u_1} {B : Type u_2} [Fintype X] [DecidableEq B] (q : X → B) (p : X → ℝ) (b : B) =>
  ∑ x : X with q x = b, p x
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.LiftChain.push

/--
info: def ObeliskV6.Analysis.Information.LiftChain.lift.{u_1, u_2} : {X : Type u_1} →
  {B : Type u_2} → [Fintype X] → [DecidableEq B] → (X → B) → (B → ℝ) → X → ℝ :=
fun {X : Type u_1} {B : Type u_2} [Fintype X] [DecidableEq B] (q : X → B) (r : B → ℝ) (x : X) =>
  r (q x) / (↑(ObeliskV6.Analysis.Information.Shannon.fibre q x).card : ℝ)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.LiftChain.lift

/--
info: 'ObeliskV6.Analysis.Information.LiftChain.fibre_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.LiftChain.fibre_sum

/--
info: ObeliskV6.Analysis.Information.LiftChain.fibre_sum.{u_1, u_2} {X : Type u_1} {B : Type u_2} [Fintype X] [DecidableEq B]
  (q : X → B) (p : X → ℝ) (x : X) :
  ∑ y ∈ ObeliskV6.Analysis.Information.Shannon.fibre q x, p y = ObeliskV6.Analysis.Information.LiftChain.push q p (q x)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.LiftChain.fibre_sum

/--
info: 'ObeliskV6.Analysis.Information.LiftChain.lift_push' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.LiftChain.lift_push

/--
info: ObeliskV6.Analysis.Information.LiftChain.lift_push.{u_1, u_2} {X : Type u_1} {B : Type u_2} [Fintype X] [DecidableEq B]
  (q : X → B) (p : X → ℝ) :
  ObeliskV6.Analysis.Information.LiftChain.lift q (ObeliskV6.Analysis.Information.LiftChain.push q p) =
    ObeliskV6.Analysis.Information.Shannon.avg q p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.LiftChain.lift_push

/--
info: 'ObeliskV6.Analysis.Information.LiftChain.push_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.LiftChain.push_nonneg

/--
info: ObeliskV6.Analysis.Information.LiftChain.push_nonneg.{u_1, u_2} {X : Type u_1} {B : Type u_2} [Fintype X]
  [DecidableEq B] (q : X → B) {p : X → ℝ} (hp : ∀ (x : X), 0 ≤ p x) (b : B) :
  0 ≤ ObeliskV6.Analysis.Information.LiftChain.push q p b
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.LiftChain.push_nonneg

/--
info: 'ObeliskV6.Analysis.Information.LiftChain.sum_class' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.LiftChain.sum_class

/--
info: ObeliskV6.Analysis.Information.LiftChain.sum_class.{u_1, u_2} {X : Type u_1} {B : Type u_2} [Fintype X] [Fintype B]
  [DecidableEq B] (q : X → B) (p : X → ℝ) (h : B → ℝ) :
  ∑ x : X, p x * h (q x) = ∑ b : B, ObeliskV6.Analysis.Information.LiftChain.push q p b * h b
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.LiftChain.sum_class

/--
info: 'ObeliskV6.Analysis.Information.LiftChain.lift_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.LiftChain.lift_chain

/--
info: ObeliskV6.Analysis.Information.LiftChain.lift_chain.{u_1, u_2} {X : Type u_1} {B : Type u_2} [Fintype X] [Fintype B]
  [DecidableEq B] (q : X → B) {p : X → ℝ} (hp : ∀ (x : X), 0 ≤ p x) {r : B → ℝ} (hr : ∀ (b : B), 0 < r b) :
  ObeliskV6.Analysis.Information.Shannon.relEnt p (ObeliskV6.Analysis.Information.LiftChain.lift q r) =
    ObeliskV6.Analysis.Information.Shannon.loss q p +
      ObeliskV6.Analysis.Information.Shannon.relEnt (ObeliskV6.Analysis.Information.LiftChain.push q p) r
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.LiftChain.lift_chain

/--
info: 'ObeliskV6.Analysis.Information.LiftChain.lift_loss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.LiftChain.lift_loss

/--
info: ObeliskV6.Analysis.Information.LiftChain.lift_loss.{u_1, u_2} {X : Type u_1} {B : Type u_2} [Fintype X] [Fintype B]
  [DecidableEq B] (q : X → B) {p : X → ℝ} (hp : ∀ (x : X), 0 ≤ p x) :
  ObeliskV6.Analysis.Information.Shannon.loss q p =
    ObeliskV6.Analysis.Information.Shannon.ent (ObeliskV6.Analysis.Information.LiftChain.push q p) +
        ∑ x : X, p x * Real.log (↑(ObeliskV6.Analysis.Information.Shannon.fibre q x).card : ℝ) -
      ObeliskV6.Analysis.Information.Shannon.ent p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.LiftChain.lift_loss
