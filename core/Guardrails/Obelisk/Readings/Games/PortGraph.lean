import Obelisk.Readings.Games.PortGraph

/-! # Guard entries for `Obelisk.Readings.Games.PortGraph`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Games.PortGraph — `Obelisk/Readings/Games/PortGraph.lean` -/

/--
info: structure Obelisk.Games.Agent (P : Type) : Type
number of parameters: 1
fields:
  Obelisk.Games.Agent.p : P
  Obelisk.Games.Agent.q : P
  Obelisk.Games.Agent.ne : self.p ≠ self.q
constructor:
  Obelisk.Games.Agent.mk {P : Type} (p q : P) (ne : p ≠ q) : Obelisk.Games.Agent P
-/
#guard_msgs in
#print Obelisk.Games.Agent

/--
info: def Obelisk.Games.Agent.Has : {P : Type} → Obelisk.Games.Agent P → P → Prop :=
fun {P : Type} (A : Obelisk.Games.Agent P) (v : P) => v = A.p ∨ v = A.q
-/
#guard_msgs in
#print Obelisk.Games.Agent.Has

/--
info: def Obelisk.Games.Agent.flip : {P : Type} → Obelisk.Games.Agent P → Obelisk.Games.Agent P :=
fun {P : Type} (A : Obelisk.Games.Agent P) => { p := A.q, q := A.p, ne := ⋯ }
-/
#guard_msgs in
#print Obelisk.Games.Agent.flip

/--
info: def Obelisk.Games.Agent.Same : {P : Type} → Obelisk.Games.Agent P → Obelisk.Games.Agent P → Prop :=
fun {P : Type} (A B : Obelisk.Games.Agent P) => ∀ (v : P), A.Has v ↔ B.Has v
-/
#guard_msgs in
#print Obelisk.Games.Agent.Same

/--
info: def Obelisk.Games.Agent.Meet : {P : Type} → Obelisk.Games.Agent P → Obelisk.Games.Agent P → Prop :=
fun {P : Type} (A B : Obelisk.Games.Agent P) => ∃ (v : P), A.Has v ∧ B.Has v
-/
#guard_msgs in
#print Obelisk.Games.Agent.Meet

/--
info: def Obelisk.Games.Agent.ShareOne : {P : Type} → Obelisk.Games.Agent P → Obelisk.Games.Agent P → Prop :=
fun {P : Type} (A B : Obelisk.Games.Agent P) => A.Meet B ∧ ¬A.Same B
-/
#guard_msgs in
#print Obelisk.Games.Agent.ShareOne

/--
info: 'Obelisk.Games.Agent.same_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Games.Agent.same_iff

/--
info: Obelisk.Games.Agent.same_iff {P : Type} (A B : Obelisk.Games.Agent P) :
  A.Same B ↔ A.p = B.p ∧ A.q = B.q ∨ A.p = B.q ∧ A.q = B.p
-/
#guard_msgs in
#check Obelisk.Games.Agent.same_iff

/--
info: 'Obelisk.Games.Agent.flip_same' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Games.Agent.flip_same

/--
info: Obelisk.Games.Agent.flip_same {P : Type} (A : Obelisk.Games.Agent P) : A.flip.Same A
-/
#guard_msgs in
#check Obelisk.Games.Agent.flip_same

/--
info: 'Obelisk.Games.Agent.two_shared_same' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.Agent.two_shared_same

/--
info: Obelisk.Games.Agent.two_shared_same {P : Type} (A B : Obelisk.Games.Agent P) (v w : P) (hvw : v ≠ w)
  (hv : A.Has v ∧ B.Has v) (hw : A.Has w ∧ B.Has w) : A.Same B
-/
#guard_msgs in
#check Obelisk.Games.Agent.two_shared_same

/--
info: 'Obelisk.Games.Agent.shareOne_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.Agent.shareOne_unique

/--
info: Obelisk.Games.Agent.shareOne_unique {P : Type} (A B : Obelisk.Games.Agent P) (h : ¬A.Same B) (v w : P)
  (hv : A.Has v ∧ B.Has v) (hw : A.Has w ∧ B.Has w) : v = w
-/
#guard_msgs in
#check Obelisk.Games.Agent.shareOne_unique

/--
info: def Obelisk.Games.Agent.mixAt : {P : Type} → [DecidableEq P] → Obelisk.Games.Agent P → Rat → P → Rat :=
fun {P : Type} [DecidableEq P] (A : Obelisk.Games.Agent P) (s : Rat) (v : P) =>
  (if v = A.p then s else 0) + if v = A.q then 1 - s else 0
-/
#guard_msgs in
#print Obelisk.Games.Agent.mixAt

/--
info: 'Obelisk.Games.Agent.mixAt_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.Agent.mixAt_flip

/--
info: Obelisk.Games.Agent.mixAt_flip {P : Type} [DecidableEq P] (A : Obelisk.Games.Agent P) (s : Rat) (v : P) :
  A.flip.mixAt (1 - s) v = A.mixAt s v
-/
#guard_msgs in
#check Obelisk.Games.Agent.mixAt_flip

/--
info: 'Obelisk.Games.flip_ess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.flip_ess

/--
info: Obelisk.Games.flip_ess (G : Obelisk.Games.TwoPort) (s : Rat) :
  Obelisk.Games.IsESS (Obelisk.Games.portSwap G) s ↔ Obelisk.Games.IsESS G (1 - s)
-/
#guard_msgs in
#check Obelisk.Games.flip_ess
