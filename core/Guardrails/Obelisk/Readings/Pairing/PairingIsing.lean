import Obelisk.Readings.Pairing.PairingIsing

/-! # Guard entries for `Obelisk.Readings.Pairing.PairingIsing`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Pairing.PairingIsing — `core/Obelisk/Readings/Pairing/PairingIsing.lean` -/

/--
info: @[reducible] def Obelisk.Readings.Pairing.PairingIsing.Cube : Nat → Type :=
fun (n : Nat) => Fin n → Bool
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Cube

/--
info: @[reducible] def Obelisk.Readings.Pairing.PairingIsing.State : Nat → Type :=
fun (n : Nat) => Obelisk.Readings.Pairing.PairingIsing.Cube n → Rat
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.State

/--
info: @[reducible] def Obelisk.Readings.Pairing.PairingIsing.Operator : Nat → Type :=
fun (n : Nat) => Obelisk.Readings.Pairing.PairingIsing.State n → Obelisk.Readings.Pairing.PairingIsing.State n
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Operator

/--
info: @[reducible] def Obelisk.Readings.Pairing.PairingIsing.Generator : Nat → Type :=
fun (n : Nat) => Fin n ⊕ Fin (n + 1)
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Generator

/--
info: def Obelisk.Readings.Pairing.PairingIsing.addState : {n : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.State n →
    Obelisk.Readings.Pairing.PairingIsing.State n → Obelisk.Readings.Pairing.PairingIsing.State n :=
fun {n : Nat} (f g : Obelisk.Readings.Pairing.PairingIsing.State n)
    (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
  f x + g x
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.addState

/--
info: def Obelisk.Readings.Pairing.PairingIsing.scaleState : {n : Nat} →
  Rat → Obelisk.Readings.Pairing.PairingIsing.State n → Obelisk.Readings.Pairing.PairingIsing.State n :=
fun {n : Nat} (a : Rat) (f : Obelisk.Readings.Pairing.PairingIsing.State n)
    (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
  a * f x
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.scaleState

/--
info: def Obelisk.Readings.Pairing.PairingIsing.compose : {n : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Operator n →
    Obelisk.Readings.Pairing.PairingIsing.Operator n → Obelisk.Readings.Pairing.PairingIsing.Operator n :=
fun {n : Nat} (A B : Obelisk.Readings.Pairing.PairingIsing.Operator n)
    (f : Obelisk.Readings.Pairing.PairingIsing.State n) =>
  A (B f)
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.compose

/--
info: def Obelisk.Readings.Pairing.PairingIsing.scaleOperator : {n : Nat} →
  Rat → Obelisk.Readings.Pairing.PairingIsing.Operator n → Obelisk.Readings.Pairing.PairingIsing.Operator n :=
fun {n : Nat} (a : Rat) (A : Obelisk.Readings.Pairing.PairingIsing.Operator n)
    (f : Obelisk.Readings.Pairing.PairingIsing.State n) =>
  Obelisk.Readings.Pairing.PairingIsing.scaleState a (A f)
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.scaleOperator

/--
info: def Obelisk.Readings.Pairing.PairingIsing.identity : {n : Nat} → Obelisk.Readings.Pairing.PairingIsing.Operator n :=
fun {n : Nat} (f : Obelisk.Readings.Pairing.PairingIsing.State n) => f
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.identity

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.compose_assoc' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.compose_assoc

/--
info: Obelisk.Readings.Pairing.PairingIsing.compose_assoc {n : Nat}
  (A B C : Obelisk.Readings.Pairing.PairingIsing.Operator n) :
  Obelisk.Readings.Pairing.PairingIsing.compose (Obelisk.Readings.Pairing.PairingIsing.compose A B) C =
    Obelisk.Readings.Pairing.PairingIsing.compose A (Obelisk.Readings.Pairing.PairingIsing.compose B C)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.compose_assoc

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.identity_compose' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.identity_compose

/--
info: Obelisk.Readings.Pairing.PairingIsing.identity_compose {n : Nat}
  (A : Obelisk.Readings.Pairing.PairingIsing.Operator n) :
  Obelisk.Readings.Pairing.PairingIsing.compose Obelisk.Readings.Pairing.PairingIsing.identity A = A
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.identity_compose

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.compose_identity' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.compose_identity

/--
info: Obelisk.Readings.Pairing.PairingIsing.compose_identity {n : Nat}
  (A : Obelisk.Readings.Pairing.PairingIsing.Operator n) :
  Obelisk.Readings.Pairing.PairingIsing.compose A Obelisk.Readings.Pairing.PairingIsing.identity = A
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.compose_identity

/--
info: def Obelisk.Readings.Pairing.PairingIsing.flip : {n : Nat} →
  Fin n → Obelisk.Readings.Pairing.PairingIsing.Cube n → Obelisk.Readings.Pairing.PairingIsing.Cube n :=
fun {n : Nat} (j : Fin n) (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) (k : Fin n) => if k = j then !x k else x k
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.flip

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.flip_flip' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.flip_flip

/--
info: Obelisk.Readings.Pairing.PairingIsing.flip_flip {n : Nat} (j : Fin n)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  Obelisk.Readings.Pairing.PairingIsing.flip j (Obelisk.Readings.Pairing.PairingIsing.flip j x) = x
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.flip_flip

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.flip_commute' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.flip_commute

/--
info: Obelisk.Readings.Pairing.PairingIsing.flip_commute {n : Nat} (j k : Fin n)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  Obelisk.Readings.Pairing.PairingIsing.flip j (Obelisk.Readings.Pairing.PairingIsing.flip k x) =
    Obelisk.Readings.Pairing.PairingIsing.flip k (Obelisk.Readings.Pairing.PairingIsing.flip j x)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.flip_commute

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.flip_eq_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.flip_eq_iff

/--
info: Obelisk.Readings.Pairing.PairingIsing.flip_eq_iff {n : Nat} (j : Fin n)
  (x y : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  Obelisk.Readings.Pairing.PairingIsing.flip j x = y ↔ x = Obelisk.Readings.Pairing.PairingIsing.flip j y
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.flip_eq_iff

/--
info: def Obelisk.Readings.Pairing.PairingIsing.bondSign : {n : Nat} →
  Fin (n + 1) → Obelisk.Readings.Pairing.PairingIsing.Cube n → Rat :=
fun {n : Nat} (k : Fin (n + 1)) (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
  (if (↑k : Nat) = 0 then 1 else Obelisk.Readings.Pairing.PairingIsing.coordinateSign✝ x ((↑k : Nat) - 1)) *
    Obelisk.Readings.Pairing.PairingIsing.coordinateSign✝ x (↑k : Nat)
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.bondSign

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.bondSign_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.bondSign_square

/--
info: Obelisk.Readings.Pairing.PairingIsing.bondSign_square {n : Nat} (k : Fin (n + 1))
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  Obelisk.Readings.Pairing.PairingIsing.bondSign k x * Obelisk.Readings.Pairing.PairingIsing.bondSign k x = 1
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.bondSign_square

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Incident : {n : Nat} → Fin n → Fin (n + 1) → Prop :=
fun {n : Nat} (j : Fin n) (k : Fin (n + 1)) => (↑j : Nat) = (↑k : Nat) ∨ (↑j : Nat) + 1 = (↑k : Nat)
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Incident

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.bondSign_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.bondSign_flip

/--
info: Obelisk.Readings.Pairing.PairingIsing.bondSign_flip {n : Nat} (j : Fin n) (k : Fin (n + 1))
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  Obelisk.Readings.Pairing.PairingIsing.bondSign k (Obelisk.Readings.Pairing.PairingIsing.flip j x) =
    if Obelisk.Readings.Pairing.PairingIsing.Incident j k then -Obelisk.Readings.Pairing.PairingIsing.bondSign k x
    else Obelisk.Readings.Pairing.PairingIsing.bondSign k x
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.bondSign_flip

/--
info: def Obelisk.Readings.Pairing.PairingIsing.X : {n : Nat} → Fin n → Obelisk.Readings.Pairing.PairingIsing.Operator n :=
fun {n : Nat} (j : Fin n) (f : Obelisk.Readings.Pairing.PairingIsing.State n)
    (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
  f (Obelisk.Readings.Pairing.PairingIsing.flip j x)
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.X

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Z : {n : Nat} →
  Fin (n + 1) → Obelisk.Readings.Pairing.PairingIsing.Operator n :=
fun {n : Nat} (k : Fin (n + 1)) (f : Obelisk.Readings.Pairing.PairingIsing.State n)
    (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
  Obelisk.Readings.Pairing.PairingIsing.bondSign k x * f x
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Z

/--
info: def Obelisk.Readings.Pairing.PairingIsing.sign : {n : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Generator n → Obelisk.Readings.Pairing.PairingIsing.Operator n :=
fun {n : Nat} (x : Obelisk.Readings.Pairing.PairingIsing.Generator n) =>
  match x with
  | Sum.inl j => Obelisk.Readings.Pairing.PairingIsing.X j
  | Sum.inr k => Obelisk.Readings.Pairing.PairingIsing.Z k
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.sign

/--
info: def Obelisk.Readings.Pairing.PairingIsing.T : {n : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Generator n → Obelisk.Readings.Pairing.PairingIsing.Operator n :=
fun {n : Nat} (i : Obelisk.Readings.Pairing.PairingIsing.Generator n)
    (f : Obelisk.Readings.Pairing.PairingIsing.State n) (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
  f x + Obelisk.Readings.Pairing.PairingIsing.sign i f x
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.T

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Adjacent : {n : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Generator n → Obelisk.Readings.Pairing.PairingIsing.Generator n → Prop :=
fun {n : Nat} (x x_1 : Obelisk.Readings.Pairing.PairingIsing.Generator n) =>
  match x, x_1 with
  | Sum.inl j, Sum.inr k => Obelisk.Readings.Pairing.PairingIsing.Incident j k
  | Sum.inr k, Sum.inl j => Obelisk.Readings.Pairing.PairingIsing.Incident j k
  | x, x_2 => False
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Adjacent

/--
info: def Obelisk.Readings.Pairing.PairingIsing.position : {n : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Generator n → Nat :=
fun {n : Nat} (x : Obelisk.Readings.Pairing.PairingIsing.Generator n) =>
  match x with
  | Sum.inl j => 2 * (↑j : Nat) + 1
  | Sum.inr k => 2 * (↑k : Nat)
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.position

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.position_lt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.position_lt

/--
info: Obelisk.Readings.Pairing.PairingIsing.position_lt {n : Nat} (i : Obelisk.Readings.Pairing.PairingIsing.Generator n) :
  Obelisk.Readings.Pairing.PairingIsing.position i < 2 * n + 1
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.position_lt

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.position_complete' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.position_complete

/--
info: Obelisk.Readings.Pairing.PairingIsing.position_complete {n : Nat} (p : Nat) (hp : p < 2 * n + 1) :
  ∃ (i : Obelisk.Readings.Pairing.PairingIsing.Generator n), Obelisk.Readings.Pairing.PairingIsing.position i = p
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.position_complete

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.position_injective' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.position_injective

/--
info: Obelisk.Readings.Pairing.PairingIsing.position_injective {n : Nat} :
  Function.Injective Obelisk.Readings.Pairing.PairingIsing.position
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.position_injective

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.adjacent_iff_positions' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.adjacent_iff_positions

/--
info: Obelisk.Readings.Pairing.PairingIsing.adjacent_iff_positions {n : Nat}
  (i j : Obelisk.Readings.Pairing.PairingIsing.Generator n) :
  Obelisk.Readings.Pairing.PairingIsing.Adjacent i j ↔
    Obelisk.Readings.Pairing.PairingIsing.position i + 1 = Obelisk.Readings.Pairing.PairingIsing.position j ∨
      Obelisk.Readings.Pairing.PairingIsing.position j + 1 = Obelisk.Readings.Pairing.PairingIsing.position i
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.adjacent_iff_positions

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.sign_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.sign_square

/--
info: Obelisk.Readings.Pairing.PairingIsing.sign_square {n : Nat} (i : Obelisk.Readings.Pairing.PairingIsing.Generator n) :
  Obelisk.Readings.Pairing.PairingIsing.compose (Obelisk.Readings.Pairing.PairingIsing.sign i)
      (Obelisk.Readings.Pairing.PairingIsing.sign i) =
    Obelisk.Readings.Pairing.PairingIsing.identity
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.sign_square

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.T_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.T_add

/--
info: Obelisk.Readings.Pairing.PairingIsing.T_add {n : Nat} (i : Obelisk.Readings.Pairing.PairingIsing.Generator n)
  (f g : Obelisk.Readings.Pairing.PairingIsing.State n) :
  Obelisk.Readings.Pairing.PairingIsing.T i (Obelisk.Readings.Pairing.PairingIsing.addState f g) =
    Obelisk.Readings.Pairing.PairingIsing.addState (Obelisk.Readings.Pairing.PairingIsing.T i f)
      (Obelisk.Readings.Pairing.PairingIsing.T i g)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.T_add

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.T_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.T_smul

/--
info: Obelisk.Readings.Pairing.PairingIsing.T_smul {n : Nat} (i : Obelisk.Readings.Pairing.PairingIsing.Generator n) (a : Rat)
  (f : Obelisk.Readings.Pairing.PairingIsing.State n) :
  Obelisk.Readings.Pairing.PairingIsing.T i (Obelisk.Readings.Pairing.PairingIsing.scaleState a f) =
    Obelisk.Readings.Pairing.PairingIsing.scaleState a (Obelisk.Readings.Pairing.PairingIsing.T i f)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.T_smul

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.scaledTL_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.scaledTL_square

/--
info: Obelisk.Readings.Pairing.PairingIsing.scaledTL_square {n : Nat}
  (i : Obelisk.Readings.Pairing.PairingIsing.Generator n) :
  Obelisk.Readings.Pairing.PairingIsing.compose (Obelisk.Readings.Pairing.PairingIsing.T i)
      (Obelisk.Readings.Pairing.PairingIsing.T i) =
    Obelisk.Readings.Pairing.PairingIsing.scaleOperator 2 (Obelisk.Readings.Pairing.PairingIsing.T i)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.scaledTL_square

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.scaledTL_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.scaledTL_adjacent

/--
info: Obelisk.Readings.Pairing.PairingIsing.scaledTL_adjacent {n : Nat}
  (i j : Obelisk.Readings.Pairing.PairingIsing.Generator n) (h : Obelisk.Readings.Pairing.PairingIsing.Adjacent i j) :
  Obelisk.Readings.Pairing.PairingIsing.compose (Obelisk.Readings.Pairing.PairingIsing.T i)
      (Obelisk.Readings.Pairing.PairingIsing.compose (Obelisk.Readings.Pairing.PairingIsing.T j)
        (Obelisk.Readings.Pairing.PairingIsing.T i)) =
    Obelisk.Readings.Pairing.PairingIsing.scaleOperator 2 (Obelisk.Readings.Pairing.PairingIsing.T i)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.scaledTL_adjacent

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.scaledTL_distant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.scaledTL_distant

/--
info: Obelisk.Readings.Pairing.PairingIsing.scaledTL_distant {n : Nat}
  (i j : Obelisk.Readings.Pairing.PairingIsing.Generator n) (h : ¬Obelisk.Readings.Pairing.PairingIsing.Adjacent i j) :
  Obelisk.Readings.Pairing.PairingIsing.compose (Obelisk.Readings.Pairing.PairingIsing.T i)
      (Obelisk.Readings.Pairing.PairingIsing.T j) =
    Obelisk.Readings.Pairing.PairingIsing.compose (Obelisk.Readings.Pairing.PairingIsing.T j)
      (Obelisk.Readings.Pairing.PairingIsing.T i)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.scaledTL_distant

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.scaledTL_adjacent_positions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.scaledTL_adjacent_positions

/--
info: Obelisk.Readings.Pairing.PairingIsing.scaledTL_adjacent_positions {n : Nat}
  (i j : Obelisk.Readings.Pairing.PairingIsing.Generator n)
  (h :
    Obelisk.Readings.Pairing.PairingIsing.position i + 1 = Obelisk.Readings.Pairing.PairingIsing.position j ∨
      Obelisk.Readings.Pairing.PairingIsing.position j + 1 = Obelisk.Readings.Pairing.PairingIsing.position i) :
  Obelisk.Readings.Pairing.PairingIsing.compose (Obelisk.Readings.Pairing.PairingIsing.T i)
      (Obelisk.Readings.Pairing.PairingIsing.compose (Obelisk.Readings.Pairing.PairingIsing.T j)
        (Obelisk.Readings.Pairing.PairingIsing.T i)) =
    Obelisk.Readings.Pairing.PairingIsing.scaleOperator 2 (Obelisk.Readings.Pairing.PairingIsing.T i)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.scaledTL_adjacent_positions

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.scaledTL_distant_positions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.scaledTL_distant_positions

/--
info: Obelisk.Readings.Pairing.PairingIsing.scaledTL_distant_positions {n : Nat}
  (i j : Obelisk.Readings.Pairing.PairingIsing.Generator n)
  (h₁ : Obelisk.Readings.Pairing.PairingIsing.position i + 1 ≠ Obelisk.Readings.Pairing.PairingIsing.position j)
  (h₂ : Obelisk.Readings.Pairing.PairingIsing.position j + 1 ≠ Obelisk.Readings.Pairing.PairingIsing.position i) :
  Obelisk.Readings.Pairing.PairingIsing.compose (Obelisk.Readings.Pairing.PairingIsing.T i)
      (Obelisk.Readings.Pairing.PairingIsing.T j) =
    Obelisk.Readings.Pairing.PairingIsing.compose (Obelisk.Readings.Pairing.PairingIsing.T j)
      (Obelisk.Readings.Pairing.PairingIsing.T i)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.scaledTL_distant_positions
