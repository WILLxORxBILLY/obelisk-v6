import Obelisk.Readings.Pairing.PairingIsingCyclotomic

/-! # Guard entries for `Obelisk.Readings.Pairing.PairingIsingCyclotomic`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Pairing.PairingIsingCyclotomic — `core/Obelisk/Readings/Pairing/PairingIsingCyclotomic.lean` -/

/--
info: structure Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic (R : Type) (d : R) : Type
number of parameters: 2
fields:
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.re : R
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.im : R
constructor:
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.mk {R : Type} {d : R} (re im : R) :
    Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic R d
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.npowRec : {R : Type} →
  [Lean.Grind.CommRing R] →
    {d : R} →
      Nat →
        Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic R d →
          Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic R d :=
fun {R : Type} [Lean.Grind.CommRing R] {d : R} (x : Nat)
    (x_1 : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic R d) =>
  Nat.brecOn (motive := fun (x : Nat) =>
    Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic R d →
      Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic R d)
    x Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.npowRec._f x_1
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.npowRec

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.add_re' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.add_re

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.add_re {R : Type} [Lean.Grind.CommRing R] {d : R}
  (x y : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic R d) : (x + y).re = x.re + y.re
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.add_re

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.add_im' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.add_im

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.add_im {R : Type} [Lean.Grind.CommRing R] {d : R}
  (x y : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic R d) : (x + y).im = x.im + y.im
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.add_im

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.mul_re' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.mul_re

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.mul_re {R : Type} [Lean.Grind.CommRing R] {d : R}
  (x y : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic R d) : (x * y).re = x.re * y.re + d * x.im * y.im
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.mul_re

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.mul_im' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.mul_im

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.mul_im {R : Type} [Lean.Grind.CommRing R] {d : R}
  (x y : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic R d) : (x * y).im = x.re * y.im + x.im * y.re
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.mul_im

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.neg_re' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.neg_re

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.neg_re {R : Type} [Lean.Grind.CommRing R] {d : R}
  (x : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic R d) : (-x).re = -x.re
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.neg_re

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.neg_im' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.neg_im

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.neg_im {R : Type} [Lean.Grind.CommRing R] {d : R}
  (x : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic R d) : (-x).im = -x.im
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.neg_im

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.sub_re' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.sub_re

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.sub_re {R : Type} [Lean.Grind.CommRing R] {d : R}
  (x y : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic R d) : (x - y).re = x.re - y.re
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.sub_re

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.sub_im' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.sub_im

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.sub_im {R : Type} [Lean.Grind.CommRing R] {d : R}
  (x y : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic R d) : (x - y).im = x.im - y.im
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.sub_im

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.ofNat_re' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.ofNat_re

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.ofNat_re {R : Type} [Lean.Grind.CommRing R] {d : R}
  (n : Nat) : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.re (OfNat.ofNat n) = OfNat.ofNat n
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.ofNat_re

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.ofNat_im' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.ofNat_im

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.ofNat_im {R : Type} [Lean.Grind.CommRing R] {d : R}
  (n : Nat) : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.im (OfNat.ofNat n) = 0
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.ofNat_im

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.zero_re' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.zero_re

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.zero_re {R : Type} [Lean.Grind.CommRing R] {d : R} :
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.re 0 = 0
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.zero_re

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.zero_im' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.zero_im

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.zero_im {R : Type} [Lean.Grind.CommRing R] {d : R} :
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.im 0 = 0
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.zero_im

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.one_re' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.one_re

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.one_re {R : Type} [Lean.Grind.CommRing R] {d : R} :
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.re 1 = 1
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.one_re

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.one_im' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.one_im

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.one_im {R : Type} [Lean.Grind.CommRing R] {d : R} :
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.im 1 = 0
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.one_im

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.natCast_re' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.natCast_re

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.natCast_re {R : Type} [Lean.Grind.CommRing R] {d : R}
  (n : Nat) : (↑n : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic R d).re = (↑n : R)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.natCast_re

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.natCast_im' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.natCast_im

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.natCast_im {R : Type} [Lean.Grind.CommRing R] {d : R}
  (n : Nat) : (↑n : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic R d).im = 0
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.natCast_im

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.intCast_re' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.intCast_re

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.intCast_re {R : Type} [Lean.Grind.CommRing R] {d : R}
  (n : Int) : (↑n : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic R d).re = (↑n : R)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.intCast_re

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.intCast_im' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.intCast_im

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.intCast_im {R : Type} [Lean.Grind.CommRing R] {d : R}
  (n : Int) : (↑n : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic R d).im = 0
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.intCast_im

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed : {R : Type} →
  [Lean.Grind.CommRing R] → {d : R} → R → Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic R d :=
fun {R : Type} [Lean.Grind.CommRing R] {d : R} (x : R) => { re := x, im := 0 }
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed_re' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed_re

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed_re {R : Type} [Lean.Grind.CommRing R] {d : R} (x : R) :
  (Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed x).re = x
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed_re

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed_im' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed_im

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed_im {R : Type} [Lean.Grind.CommRing R] {d : R} (x : R) :
  (Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed x).im = 0
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed_im

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed_zero' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed_zero

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed_zero {R : Type} [Lean.Grind.CommRing R] {d : R} :
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed 0 = 0
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed_zero

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed_one' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed_one

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed_one {R : Type} [Lean.Grind.CommRing R] {d : R} :
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed 1 = 1
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed_one

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed_add

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed_add {R : Type} [Lean.Grind.CommRing R] {d : R}
  (x y : R) :
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed (x + y) =
    Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed x +
      Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed y
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed_add

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed_mul

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed_mul {R : Type} [Lean.Grind.CommRing R] {d : R}
  (x y : R) :
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed (x * y) =
    Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed x *
      Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed y
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed_mul

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed_neg

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed_neg {R : Type} [Lean.Grind.CommRing R] {d : R}
  (x : R) :
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed (-x) =
    -Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed x
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed_neg

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed_sub

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed_sub {R : Type} [Lean.Grind.CommRing R] {d : R}
  (x y : R) :
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed (x - y) =
    Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed x -
      Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed y
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed_sub

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed_injective' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed_injective

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed_injective {R : Type} [Lean.Grind.CommRing R] {d : R} :
  Function.Injective Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed_injective

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.pow_zero' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.pow_zero

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.pow_zero {R : Type} [Lean.Grind.CommRing R] {d : R}
  (x : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic R d) : x ^ 0 = 1
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.pow_zero

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.pow_succ' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.pow_succ

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.pow_succ {R : Type} [Lean.Grind.CommRing R] {d : R}
  (x : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic R d) (n : Nat) : x ^ (n + 1) = x ^ n * x
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.pow_succ

/--
info: @[reducible] def Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Complex : Type :=
Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic Obelisk.Readings.Pairing.PairingIsing.Scalar (-1)
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Complex

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.imagUnit : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Complex :=
{ re := 0, im := 1 }
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.imagUnit

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.zeta8 : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Complex :=
{ re := Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta,
  im := Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta }
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.zeta8

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.zeta8Inv : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Complex :=
{ re := Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta,
  im := -Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta }
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.zeta8Inv

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.imagUnit_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.imagUnit_sq

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.imagUnit_sq :
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.imagUnit *
      Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.imagUnit =
    -1
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.imagUnit_sq

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.zeta8_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.zeta8_sq

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.zeta8_sq :
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.zeta8 * Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.zeta8 =
    Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.imagUnit
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.zeta8_sq

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.zeta8_fourth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.zeta8_fourth

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.zeta8_fourth :
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.zeta8 ^ 4 = -1
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.zeta8_fourth

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.zeta8_mul_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.zeta8_mul_inv

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.zeta8_mul_inv :
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.zeta8 * Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.zeta8Inv = 1
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.zeta8_mul_inv

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.zeta8_inv_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.zeta8_inv_mul

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.zeta8_inv_mul :
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.zeta8Inv * Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.zeta8 = 1
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.zeta8_inv_mul

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.zeta8_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.zeta8_trace

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.zeta8_trace :
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.zeta8 + Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.zeta8Inv =
    Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed Obelisk.Readings.Pairing.PairingIsing.Scalar.delta
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.zeta8_trace

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.bracketSquare : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Complex :=
{ re := -Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta,
  im := Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta }
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.bracketSquare

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.bracketSquareInv : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Complex :=
{ re := -Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta,
  im := -Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta }
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.bracketSquareInv

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.bracketSquare_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.bracketSquare_eq

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.bracketSquare_eq :
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.bracketSquare =
    Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.zeta8 ^ 3
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.bracketSquare_eq

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.bracketSquare_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.bracketSquare_inverse

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.bracketSquare_inverse :
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.bracketSquare *
      Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.bracketSquareInv =
    1
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.bracketSquare_inverse

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.bracketSquare_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.bracketSquare_sum

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.bracketSquare_sum :
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.bracketSquare +
      Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.bracketSquareInv =
    -Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed Obelisk.Readings.Pairing.PairingIsing.Scalar.delta
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.bracketSquare_sum

/--
info: @[reducible] def Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff : Type :=
Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Complex
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.bracketSquare
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofComplex : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Complex →
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff :=
fun (z : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Complex) =>
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed z
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofComplex

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar : Obelisk.Readings.Pairing.PairingIsing.Scalar →
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff :=
fun (x : Obelisk.Readings.Pairing.PairingIsing.Scalar) =>
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofComplex
    (Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Quadratic.embed x)
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar_zero

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar_zero :
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar 0 = 0
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar_zero

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar_one

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar_one :
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar 1 = 1
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar_one

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar_add

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar_add (x y : Obelisk.Readings.Pairing.PairingIsing.Scalar) :
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar (x + y) =
    Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar x +
      Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar y
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar_add

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar_mul

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar_mul (x y : Obelisk.Readings.Pairing.PairingIsing.Scalar) :
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar (x * y) =
    Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar x *
      Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar y
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar_mul

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar_neg

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar_neg (x : Obelisk.Readings.Pairing.PairingIsing.Scalar) :
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar (-x) =
    -Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar x
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar_neg

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar_sub

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar_sub (x y : Obelisk.Readings.Pairing.PairingIsing.Scalar) :
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar (x - y) =
    Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar x -
      Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar y
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar_sub

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofComplex_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofComplex_injective

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofComplex_injective :
  Function.Injective Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofComplex
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofComplex_injective

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar_injective

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar_injective :
  Function.Injective Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar_injective

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.a : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff :=
{ re := 0, im := 1 }
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.a

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.aInv : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.Coeff :=
{ re := 0, im := Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.bracketSquareInv }
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.aInv

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.a_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.a_sq

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.a_sq :
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.a * Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.a =
    Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofComplex
      Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.bracketSquare
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.a_sq

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.aInv_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.aInv_sq

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.aInv_sq :
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.aInv * Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.aInv =
    Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofComplex
      Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.bracketSquareInv
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.aInv_sq

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.a_mul_aInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.a_mul_aInv

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.a_mul_aInv :
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.a * Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.aInv = 1
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.a_mul_aInv

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.aInv_mul_a' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.aInv_mul_a

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.aInv_mul_a :
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.aInv * Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.a = 1
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.aInv_mul_a

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.a_eighth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.a_eighth

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.a_eighth : Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.a ^ 8 = -1
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.a_eighth

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.a_sixteenth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.a_sixteenth

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.a_sixteenth :
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.a ^ 16 = 1
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.a_sixteenth

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.bracket_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.bracket_relation

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.bracket_relation :
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.a * Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.a +
        Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.aInv * Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.aInv +
      Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar Obelisk.Readings.Pairing.PairingIsing.Scalar.delta =
    0
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.bracket_relation

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.bracket_delta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.bracket_delta

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.bracket_delta :
  -(Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.a * Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.a) -
      Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.aInv * Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.aInv =
    Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar Obelisk.Readings.Pairing.PairingIsing.Scalar.delta
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.bracket_delta

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.delta_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.delta_sq

/--
info: Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.delta_sq :
  Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar Obelisk.Readings.Pairing.PairingIsing.Scalar.delta *
      Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.ofScalar Obelisk.Readings.Pairing.PairingIsing.Scalar.delta =
    2
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Cyclotomic.delta_sq
