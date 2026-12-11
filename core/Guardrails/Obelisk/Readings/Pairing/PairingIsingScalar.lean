import Obelisk.Readings.Pairing.PairingIsingScalar

/-! # Guard entries for `Obelisk.Readings.Pairing.PairingIsingScalar`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Pairing.PairingIsingScalar — `core/Obelisk/Readings/Pairing/PairingIsingScalar.lean` -/

/--
info: structure Obelisk.Readings.Pairing.PairingIsing.Scalar : Type
number of parameters: 0
fields:
  Obelisk.Readings.Pairing.PairingIsing.Scalar.rat : Rat
  Obelisk.Readings.Pairing.PairingIsing.Scalar.root : Rat
constructor:
  Obelisk.Readings.Pairing.PairingIsing.Scalar.mk (rat root : Rat) : Obelisk.Readings.Pairing.PairingIsing.Scalar
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Scalar

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Scalar.npowRec : Nat →
  Obelisk.Readings.Pairing.PairingIsing.Scalar → Obelisk.Readings.Pairing.PairingIsing.Scalar :=
fun (x : Nat) (x_1 : Obelisk.Readings.Pairing.PairingIsing.Scalar) =>
  Nat.brecOn (motive := fun (x : Nat) =>
    Obelisk.Readings.Pairing.PairingIsing.Scalar → Obelisk.Readings.Pairing.PairingIsing.Scalar) x
    Obelisk.Readings.Pairing.PairingIsing.Scalar.npowRec._f x_1
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Scalar.npowRec

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.add_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.add_rat

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.add_rat (a b : Obelisk.Readings.Pairing.PairingIsing.Scalar) :
  (a + b).rat = a.rat + b.rat
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.add_rat

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.add_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.add_root

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.add_root (a b : Obelisk.Readings.Pairing.PairingIsing.Scalar) :
  (a + b).root = a.root + b.root
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.add_root

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.mul_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.mul_rat

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.mul_rat (a b : Obelisk.Readings.Pairing.PairingIsing.Scalar) :
  (a * b).rat = a.rat * b.rat + 2 * a.root * b.root
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.mul_rat

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.mul_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.mul_root

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.mul_root (a b : Obelisk.Readings.Pairing.PairingIsing.Scalar) :
  (a * b).root = a.rat * b.root + a.root * b.rat
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.mul_root

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.neg_rat' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.neg_rat

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.neg_rat (a : Obelisk.Readings.Pairing.PairingIsing.Scalar) :
  (-a).rat = -a.rat
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.neg_rat

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.neg_root' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.neg_root

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.neg_root (a : Obelisk.Readings.Pairing.PairingIsing.Scalar) :
  (-a).root = -a.root
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.neg_root

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.sub_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.sub_rat

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.sub_rat (a b : Obelisk.Readings.Pairing.PairingIsing.Scalar) :
  (a - b).rat = a.rat - b.rat
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.sub_rat

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.sub_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.sub_root

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.sub_root (a b : Obelisk.Readings.Pairing.PairingIsing.Scalar) :
  (a - b).root = a.root - b.root
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.sub_root

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.ofNat_rat' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.ofNat_rat

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.ofNat_rat (n : Nat) :
  Obelisk.Readings.Pairing.PairingIsing.Scalar.rat (OfNat.ofNat n) = (↑n : Rat)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.ofNat_rat

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.ofNat_root' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.ofNat_root

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.ofNat_root (n : Nat) :
  Obelisk.Readings.Pairing.PairingIsing.Scalar.root (OfNat.ofNat n) = 0
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.ofNat_root

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.zero_rat' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.zero_rat

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.zero_rat : Obelisk.Readings.Pairing.PairingIsing.Scalar.rat 0 = 0
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.zero_rat

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.zero_root' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.zero_root

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.zero_root : Obelisk.Readings.Pairing.PairingIsing.Scalar.root 0 = 0
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.zero_root

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.one_rat' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.one_rat

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.one_rat : Obelisk.Readings.Pairing.PairingIsing.Scalar.rat 1 = 1
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.one_rat

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.one_root' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.one_root

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.one_root : Obelisk.Readings.Pairing.PairingIsing.Scalar.root 1 = 0
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.one_root

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.two_rat' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.two_rat

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.two_rat : Obelisk.Readings.Pairing.PairingIsing.Scalar.rat 2 = 2
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.two_rat

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.two_root' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.two_root

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.two_root : Obelisk.Readings.Pairing.PairingIsing.Scalar.root 2 = 0
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.two_root

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.natCast_rat' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.natCast_rat

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.natCast_rat (n : Nat) :
  (↑n : Obelisk.Readings.Pairing.PairingIsing.Scalar).rat = (↑n : Rat)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.natCast_rat

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.natCast_root' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.natCast_root

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.natCast_root (n : Nat) :
  (↑n : Obelisk.Readings.Pairing.PairingIsing.Scalar).root = 0
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.natCast_root

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.intCast_rat' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.intCast_rat

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.intCast_rat (n : Int) :
  (↑n : Obelisk.Readings.Pairing.PairingIsing.Scalar).rat = (↑n : Rat)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.intCast_rat

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.intCast_root' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.intCast_root

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.intCast_root (n : Int) :
  (↑n : Obelisk.Readings.Pairing.PairingIsing.Scalar).root = 0
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.intCast_root

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat : Rat → Obelisk.Readings.Pairing.PairingIsing.Scalar :=
fun (q : Rat) => { rat := q, root := 0 }
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Scalar.delta : Obelisk.Readings.Pairing.PairingIsing.Scalar :=
{ rat := 0, root := 1 }
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Scalar.delta

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta : Obelisk.Readings.Pairing.PairingIsing.Scalar :=
{ rat := 0, root := 1 / 2 }
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat_add

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat_add (a b : Rat) :
  Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat (a + b) =
    Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat a + Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat b
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat_add

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat_neg' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat_neg

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat_neg (a : Rat) :
  Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat (-a) = -Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat a
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat_neg

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat_sub

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat_sub (a b : Rat) :
  Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat (a - b) =
    Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat a - Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat b
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat_sub

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat_mul

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat_mul (a b : Rat) :
  Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat (a * b) =
    Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat a * Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat b
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat_mul

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat_zero

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat_zero : Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat 0 = 0
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat_zero

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat_one' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat_one

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat_one : Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat 1 = 1
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat_one

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat_two' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat_two

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat_two : Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat 2 = 2
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat_two

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat_injective' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat_injective

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat_injective :
  Function.Injective Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat_injective

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.delta_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.delta_sq

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.delta_sq :
  Obelisk.Readings.Pairing.PairingIsing.Scalar.delta * Obelisk.Readings.Pairing.PairingIsing.Scalar.delta = 2
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.delta_sq

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.delta_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.delta_inv

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.delta_inv :
  Obelisk.Readings.Pairing.PairingIsing.Scalar.delta * Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta = 1
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.delta_inv

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.inv_delta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.inv_delta

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.inv_delta :
  Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta * Obelisk.Readings.Pairing.PairingIsing.Scalar.delta = 1
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.inv_delta

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.delta_ne_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.delta_ne_zero

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.delta_ne_zero : Obelisk.Readings.Pairing.PairingIsing.Scalar.delta ≠ 0
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.delta_ne_zero

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta_ne_zero

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta_ne_zero :
  Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta ≠ 0
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta_ne_zero

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.twice_invDelta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.twice_invDelta

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.twice_invDelta :
  2 * Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta = Obelisk.Readings.Pairing.PairingIsing.Scalar.delta
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.twice_invDelta

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta_square

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta_square :
  2 * Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta * Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta = 1
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta_square

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta_cube

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta_cube :
  2 * Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta * Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta *
      Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta =
    Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta_cube

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.pow_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.pow_zero

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.pow_zero (a : Obelisk.Readings.Pairing.PairingIsing.Scalar) : a ^ 0 = 1
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.pow_zero

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.pow_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.pow_succ

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.pow_succ (a : Obelisk.Readings.Pairing.PairingIsing.Scalar) (n : Nat) :
  a ^ (n + 1) = a ^ n * a
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.pow_succ

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.pow_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.pow_add

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.pow_add (a : Obelisk.Readings.Pairing.PairingIsing.Scalar) (m n : Nat) :
  a ^ (m + n) = a ^ m * a ^ n
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.pow_add

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.delta_pow_add_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.delta_pow_add_two

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.delta_pow_add_two (n : Nat) :
  Obelisk.Readings.Pairing.PairingIsing.Scalar.delta ^ (n + 2) =
    2 * Obelisk.Readings.Pairing.PairingIsing.Scalar.delta ^ n
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.delta_pow_add_two

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.delta_pow_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.delta_pow_inverse

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.delta_pow_inverse (n : Nat) :
  Obelisk.Readings.Pairing.PairingIsing.Scalar.delta ^ n * Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta ^ n = 1
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.delta_pow_inverse

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Scalar.metricWeight : Nat → Obelisk.Readings.Pairing.PairingIsing.Scalar :=
fun (m : Nat) => Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta ^ m
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Scalar.metricWeight

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.metric_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.metric_step

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.metric_step (m : Nat) :
  Obelisk.Readings.Pairing.PairingIsing.Scalar.metricWeight (m + 1) *
      Obelisk.Readings.Pairing.PairingIsing.Scalar.delta =
    Obelisk.Readings.Pairing.PairingIsing.Scalar.metricWeight m
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.metric_step

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Scalar.sum : List Obelisk.Readings.Pairing.PairingIsing.Scalar →
  Obelisk.Readings.Pairing.PairingIsing.Scalar :=
fun (x : List Obelisk.Readings.Pairing.PairingIsing.Scalar) =>
  List.brecOn x Obelisk.Readings.Pairing.PairingIsing.Scalar.sum._f
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Scalar.sum

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.sum_add_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.sum_add_map

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.sum_add_map {α : Type} (xs : List α)
  (f g : α → Obelisk.Readings.Pairing.PairingIsing.Scalar) :
  Obelisk.Readings.Pairing.PairingIsing.Scalar.sum (List.map (fun (x : α) => f x + g x) xs) =
    Obelisk.Readings.Pairing.PairingIsing.Scalar.sum (List.map f xs) +
      Obelisk.Readings.Pairing.PairingIsing.Scalar.sum (List.map g xs)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.sum_add_map

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Scalar.sum_mul_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Scalar.sum_mul_map

/--
info: Obelisk.Readings.Pairing.PairingIsing.Scalar.sum_mul_map {α : Type} (xs : List α)
  (c : Obelisk.Readings.Pairing.PairingIsing.Scalar) (f : α → Obelisk.Readings.Pairing.PairingIsing.Scalar) :
  Obelisk.Readings.Pairing.PairingIsing.Scalar.sum (List.map (fun (x : α) => c * f x) xs) =
    c * Obelisk.Readings.Pairing.PairingIsing.Scalar.sum (List.map f xs)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Scalar.sum_mul_map
