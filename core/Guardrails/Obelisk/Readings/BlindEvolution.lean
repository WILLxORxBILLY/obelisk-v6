import Obelisk.Readings.BlindEvolution

/-! # Guard entries for `Obelisk.Readings.BlindEvolution`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/BlindEvolution.lean` -/

/--
info: def Obelisk.evolve : {X : Type} → (X → X) → Nat → X → X :=
fun {X : Type} (step : X → X) (x : Nat) (x_1 : X) =>
  Nat.brecOn (motive := fun (x : Nat) => X → X) x (Obelisk.evolve._f step) x_1
-/
#guard_msgs in
#print Obelisk.evolve

/--
info: 'Obelisk.evolve_commutes' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.evolve_commutes

/--
info: Obelisk.evolve_commutes {X : Type} (s step : X → X) (comm : ∀ (x : X), step (s x) = s (step x)) (n : Nat) (x : X) :
  Obelisk.evolve step n (s x) = s (Obelisk.evolve step n x)
-/
#guard_msgs in
#check Obelisk.evolve_commutes

/--
info: 'Obelisk.future_reading_blind' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.future_reading_blind

/--
info: Obelisk.future_reading_blind {X Y : Type} (s step : X → X) (read : X → Y) (comm : ∀ (x : X), step (s x) = s (step x))
  (blind : ∀ (x : X), read (s x) = read x) (n : Nat) (x : X) :
  read (Obelisk.evolve step n (s x)) = read (Obelisk.evolve step n x)
-/
#guard_msgs in
#check Obelisk.future_reading_blind

/--
info: def Obelisk.transcript : {X A Y : Type} → (A → X → X) → (X → Y) → (List Y → A) → Nat → X → List Y → List Y :=
fun {X A Y : Type} (step : A → X → X) (read : X → Y) (policy : List Y → A) (x : Nat) (x_1 : X) (x_2 : List Y) =>
  Nat.brecOn (motive := fun (x : Nat) => X → List Y → List Y) x (Obelisk.transcript._f step read policy) x_1 x_2
-/
#guard_msgs in
#print Obelisk.transcript

/--
info: 'Obelisk.adaptive_transcript_blind' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.adaptive_transcript_blind

/--
info: Obelisk.adaptive_transcript_blind {X A Y : Type} (s : X → X) (step : A → X → X) (read : X → Y) (policy : List Y → A)
  (comm : ∀ (a : A) (x : X), step a (s x) = s (step a x)) (blind : ∀ (x : X), read (s x) = read x) (n : Nat) (x : X)
  (history : List Y) :
  Obelisk.transcript step read policy n (s x) history = Obelisk.transcript step read policy n x history
-/
#guard_msgs in
#check Obelisk.adaptive_transcript_blind

/--
info: 'Obelisk.evolve_additive' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.evolve_additive

/--
info: Obelisk.evolve_additive {X : Type} [Add X] (step : X → X) (addStep : ∀ (u v : X), step (u + v) = step u + step v)
  (n : Nat) (x δ : X) : Obelisk.evolve step n (x + δ) = Obelisk.evolve step n x + Obelisk.evolve step n δ
-/
#guard_msgs in
#check Obelisk.evolve_additive

/--
info: 'Obelisk.later_transfer_visible_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.later_transfer_visible_iff

/--
info: Obelisk.later_transfer_visible_iff {X : Type} [Add X] (step : X → X) (read : X → Rat)
  (addStep : ∀ (u v : X), step (u + v) = step u + step v) (addRead : ∀ (u v : X), read (u + v) = read u + read v)
  (x δ : X) :
  (∃ (n : Nat), 0 < n ∧ read (Obelisk.evolve step n (x + δ)) ≠ read (Obelisk.evolve step n x)) ↔
    ∃ (n : Nat), 0 < n ∧ read (Obelisk.evolve step n δ) ≠ 0
-/
#guard_msgs in
#check Obelisk.later_transfer_visible_iff

/--
info: 'Obelisk.adaptive_odd_transfer_blind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.adaptive_odd_transfer_blind

/--
info: Obelisk.adaptive_odd_transfer_blind {X A : Type} [Add X] [Neg X] (s : X → X) (step : A → X → X) (read : X → Rat)
  (policy : List Rat → A) (comm : ∀ (a : A) (v : X), step a (s v) = s (step a v))
  (sumStep : ∀ (a : A) (u v : X), step a (u + v) = step a u + step a v)
  (negStep : ∀ (a : A) (v : X), step a (-v) = -step a v) (blind : ∀ (v : X), read (s v) = read v)
  (sumRead : ∀ (u v : X), read (u + v) = read u + read v) (negRead : ∀ (v : X), read (-v) = -read v) (n : Nat) (x δ : X)
  (odd : s δ = -δ) (history : List Rat) :
  Obelisk.transcript step read policy n (x + δ) history = Obelisk.transcript step read policy n x history
-/
#guard_msgs in
#check Obelisk.adaptive_odd_transfer_blind

/--
info: 'Obelisk.evolved_odd_transfer_blind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.evolved_odd_transfer_blind

/--
info: Obelisk.evolved_odd_transfer_blind {X : Type} [Add X] [Neg X] (s step : X → X) (read : X → Rat)
  (comm : ∀ (v : X), step (s v) = s (step v)) (sumStep : ∀ (u v : X), step (u + v) = step u + step v)
  (negStep : ∀ (v : X), step (-v) = -step v) (blind : ∀ (v : X), read (s v) = read v)
  (sumRead : ∀ (u v : X), read (u + v) = read u + read v) (negRead : ∀ (v : X), read (-v) = -read v) (n : Nat) (x δ : X)
  (odd : s δ = -δ) : read (Obelisk.evolve step n (x + δ)) = read (Obelisk.evolve step n x)
-/
#guard_msgs in
#check Obelisk.evolved_odd_transfer_blind
