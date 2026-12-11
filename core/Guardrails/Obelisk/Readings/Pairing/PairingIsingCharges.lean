import Obelisk.Readings.Pairing.PairingIsingCharges

/-! # Guard entries for `Obelisk.Readings.Pairing.PairingIsingCharges`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Pairing.PairingIsingCharges — `core/Obelisk/Readings/Pairing/PairingIsingCharges.lean` -/

/--
info: inductive Obelisk.Readings.Pairing.PairingIsing.Charges.Charge : Type
number of parameters: 0
constructors:
Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge
Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge
Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.psi : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Charges.Charge

/--
info: inductive Obelisk.Readings.Pairing.PairingIsing.Charges.Edge : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge →
  Obelisk.Readings.Pairing.PairingIsing.Charges.Charge → Prop
number of parameters: 0
constructors:
Obelisk.Readings.Pairing.PairingIsing.Charges.Edge.one_sigma : Obelisk.Readings.Pairing.PairingIsing.Charges.Edge
  Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma
Obelisk.Readings.Pairing.PairingIsing.Charges.Edge.sigma_one : Obelisk.Readings.Pairing.PairingIsing.Charges.Edge
  Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
Obelisk.Readings.Pairing.PairingIsing.Charges.Edge.sigma_psi : Obelisk.Readings.Pairing.PairingIsing.Charges.Edge
  Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.psi
Obelisk.Readings.Pairing.PairingIsing.Charges.Edge.psi_sigma : Obelisk.Readings.Pairing.PairingIsing.Charges.Edge
  Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.psi Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Charges.Edge

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Charges.Edge.symm' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Charges.Edge.symm

/--
info: Obelisk.Readings.Pairing.PairingIsing.Charges.Edge.symm {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (h : Obelisk.Readings.Pairing.PairingIsing.Charges.Edge a b) : Obelisk.Readings.Pairing.PairingIsing.Charges.Edge b a
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Charges.Edge.symm

/--
info: inductive Obelisk.Readings.Pairing.PairingIsing.Charges.Path : Nat →
  Obelisk.Readings.Pairing.PairingIsing.Charges.Charge → Obelisk.Readings.Pairing.PairingIsing.Charges.Charge → Type
number of parameters: 0
constructors:
Obelisk.Readings.Pairing.PairingIsing.Charges.Path.nil : (a : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) →
  Obelisk.Readings.Pairing.PairingIsing.Charges.Path 0 a a
Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons : {n : Nat} →
  {a b c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} →
    Obelisk.Readings.Pairing.PairingIsing.Charges.Edge a b →
      Obelisk.Readings.Pairing.PairingIsing.Charges.Path n b c →
        Obelisk.Readings.Pairing.PairingIsing.Charges.Path (n + 1) a c
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Charges.Path

/--
info: @[reducible] def Obelisk.Readings.Pairing.PairingIsing.Charges.Vec : Nat →
  Obelisk.Readings.Pairing.PairingIsing.Charges.Charge → Obelisk.Readings.Pairing.PairingIsing.Charges.Charge → Type :=
fun (n : Nat) (a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) =>
  Obelisk.Readings.Pairing.PairingIsing.Charges.Path n a b → Obelisk.Readings.Pairing.PairingIsing.Scalar
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Charges.Vec

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Charges.chargeParity : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge →
  Nat :=
fun (x : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) =>
  match x with
  | Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one => 0
  | Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma => 1
  | Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.psi => 0
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Charges.chargeParity

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Charges.path_parity' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Charges.path_parity

/--
info: Obelisk.Readings.Pairing.PairingIsing.Charges.path_parity {n : Nat}
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n a b) :
  (Obelisk.Readings.Pairing.PairingIsing.Charges.chargeParity a + n) % 2 =
    Obelisk.Readings.Pairing.PairingIsing.Charges.chargeParity b
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Charges.path_parity

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Charges.cupWeight : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge →
  Obelisk.Readings.Pairing.PairingIsing.Scalar :=
fun (x : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) =>
  match x with
  | Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one => Obelisk.Readings.Pairing.PairingIsing.Scalar.delta
  | Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma => 1
  | Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.psi => Obelisk.Readings.Pairing.PairingIsing.Scalar.delta
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Charges.cupWeight

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Charges.capWeight : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge →
  Obelisk.Readings.Pairing.PairingIsing.Scalar :=
fun (x : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) =>
  match x with
  | Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one => 1
  | Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma => Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta
  | Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.psi => 1
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Charges.capWeight

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Charges.neighborSum : (a :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) →
  ((b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) →
      Obelisk.Readings.Pairing.PairingIsing.Charges.Edge a b → Obelisk.Readings.Pairing.PairingIsing.Scalar) →
    Obelisk.Readings.Pairing.PairingIsing.Scalar :=
fun (a : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge)
    (f :
      (b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) →
        Obelisk.Readings.Pairing.PairingIsing.Charges.Edge a b → Obelisk.Readings.Pairing.PairingIsing.Scalar) =>
  match a, f with
  | Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one, f =>
    f Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma
      Obelisk.Readings.Pairing.PairingIsing.Charges.Edge.one_sigma
  | Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma, f =>
    f Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
        Obelisk.Readings.Pairing.PairingIsing.Charges.Edge.sigma_one +
      f Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.psi
        Obelisk.Readings.Pairing.PairingIsing.Charges.Edge.sigma_psi
  | Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.psi, f =>
    f Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma
      Obelisk.Readings.Pairing.PairingIsing.Charges.Edge.psi_sigma
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Charges.neighborSum

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Charges.neighborSum_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Charges.neighborSum_zero

/--
info: Obelisk.Readings.Pairing.PairingIsing.Charges.neighborSum_zero
  (a : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) :
  (Obelisk.Readings.Pairing.PairingIsing.Charges.neighborSum a
      fun (x : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge)
        (x_1 : Obelisk.Readings.Pairing.PairingIsing.Charges.Edge a x) =>
      0) =
    0
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Charges.neighborSum_zero

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Charges.neighborSum_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Charges.neighborSum_add

/--
info: Obelisk.Readings.Pairing.PairingIsing.Charges.neighborSum_add (a : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge)
  (f g :
    (b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) →
      Obelisk.Readings.Pairing.PairingIsing.Charges.Edge a b → Obelisk.Readings.Pairing.PairingIsing.Scalar) :
  (Obelisk.Readings.Pairing.PairingIsing.Charges.neighborSum a
      fun (b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge)
        (h : Obelisk.Readings.Pairing.PairingIsing.Charges.Edge a b) =>
      f b h + g b h) =
    Obelisk.Readings.Pairing.PairingIsing.Charges.neighborSum a f +
      Obelisk.Readings.Pairing.PairingIsing.Charges.neighborSum a g
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Charges.neighborSum_add

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Charges.neighborSum_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Charges.neighborSum_smul

/--
info: Obelisk.Readings.Pairing.PairingIsing.Charges.neighborSum_smul
  (a : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) (z : Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (f :
    (b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) →
      Obelisk.Readings.Pairing.PairingIsing.Charges.Edge a b → Obelisk.Readings.Pairing.PairingIsing.Scalar) :
  (Obelisk.Readings.Pairing.PairingIsing.Charges.neighborSum a
      fun (b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge)
        (h : Obelisk.Readings.Pairing.PairingIsing.Charges.Edge a b) =>
      z * f b h) =
    z * Obelisk.Readings.Pairing.PairingIsing.Charges.neighborSum a f
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Charges.neighborSum_smul

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Charges.zigzag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Charges.zigzag

/--
info: Obelisk.Readings.Pairing.PairingIsing.Charges.zigzag {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (h : Obelisk.Readings.Pairing.PairingIsing.Charges.Edge a b) :
  Obelisk.Readings.Pairing.PairingIsing.Charges.cupWeight a *
      Obelisk.Readings.Pairing.PairingIsing.Charges.capWeight b =
    1
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Charges.zigzag

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Charges.zigzag_rev' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Charges.zigzag_rev

/--
info: Obelisk.Readings.Pairing.PairingIsing.Charges.zigzag_rev {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (h : Obelisk.Readings.Pairing.PairingIsing.Charges.Edge a b) :
  Obelisk.Readings.Pairing.PairingIsing.Charges.capWeight a *
      Obelisk.Readings.Pairing.PairingIsing.Charges.cupWeight b =
    1
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Charges.zigzag_rev

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Charges.bubble' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Charges.bubble

/--
info: Obelisk.Readings.Pairing.PairingIsing.Charges.bubble (a : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) :
  (Obelisk.Readings.Pairing.PairingIsing.Charges.neighborSum a
      fun (x : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge)
        (x_1 : Obelisk.Readings.Pairing.PairingIsing.Charges.Edge a x) =>
      Obelisk.Readings.Pairing.PairingIsing.Charges.cupWeight a *
        Obelisk.Readings.Pairing.PairingIsing.Charges.capWeight a) =
    Obelisk.Readings.Pairing.PairingIsing.Scalar.delta
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Charges.bubble

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Charges.bubble_factored' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Charges.bubble_factored

/--
info: Obelisk.Readings.Pairing.PairingIsing.Charges.bubble_factored
  (a : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) :
  (Obelisk.Readings.Pairing.PairingIsing.Charges.capWeight a *
      Obelisk.Readings.Pairing.PairingIsing.Charges.neighborSum a
        fun (x : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge)
          (x_1 : Obelisk.Readings.Pairing.PairingIsing.Charges.Edge a x) =>
        Obelisk.Readings.Pairing.PairingIsing.Charges.cupWeight a) =
    Obelisk.Readings.Pairing.PairingIsing.Scalar.delta
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Charges.bubble_factored

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Charges.paths : (n : Nat) →
  (a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) →
    List (Obelisk.Readings.Pairing.PairingIsing.Charges.Path n a b) :=
fun (x : Nat) (x_1 x_2 : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) =>
  Nat.brecOn (motive := fun (x : Nat) =>
    (x_3 x_4 : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) →
      List (Obelisk.Readings.Pairing.PairingIsing.Charges.Path x x_3 x_4))
    x Obelisk.Readings.Pairing.PairingIsing.Charges.paths._f x_1 x_2
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Charges.paths

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons_injective' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons_injective

/--
info: Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons_injective {n : Nat}
  {a b c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (h : Obelisk.Readings.Pairing.PairingIsing.Charges.Edge a b) :
  Function.Injective (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons h)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons_injective

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Charges.paths_complete' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Charges.paths_complete

/--
info: Obelisk.Readings.Pairing.PairingIsing.Charges.paths_complete {n : Nat}
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n a b) :
  p ∈ Obelisk.Readings.Pairing.PairingIsing.Charges.paths n a b
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Charges.paths_complete

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Charges.paths_nodup' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Charges.paths_nodup

/--
info: Obelisk.Readings.Pairing.PairingIsing.Charges.paths_nodup (n : Nat)
  (a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) :
  (Obelisk.Readings.Pairing.PairingIsing.Charges.paths n a b).Nodup
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Charges.paths_nodup

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Charges.paths_eq_nil_of_parity' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Charges.paths_eq_nil_of_parity

/--
info: Obelisk.Readings.Pairing.PairingIsing.Charges.paths_eq_nil_of_parity {n : Nat}
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (h :
    (Obelisk.Readings.Pairing.PairingIsing.Charges.chargeParity a + n) % 2 ≠
      Obelisk.Readings.Pairing.PairingIsing.Charges.chargeParity b) :
  Obelisk.Readings.Pairing.PairingIsing.Charges.paths n a b = []
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Charges.paths_eq_nil_of_parity
