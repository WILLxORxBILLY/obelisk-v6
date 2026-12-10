import ObeliskV6.Forms.Gauss

/-! # Guard entries for `ObeliskV6.Forms.Gauss`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.Gauss — `core/ObeliskV6/Forms/Gauss.lean` -/

/--
info: structure ObeliskV6.Forms.Gauss.GQ : Type
number of parameters: 0
fields:
  ObeliskV6.Forms.Gauss.GQ.re : Rat
  ObeliskV6.Forms.Gauss.GQ.im : Rat
constructor:
  ObeliskV6.Forms.Gauss.GQ.mk (re im : Rat) : ObeliskV6.Forms.Gauss.GQ
-/
#guard_msgs in
#print ObeliskV6.Forms.Gauss.GQ

/--
info: def ObeliskV6.Forms.Gauss.GQ.npowRec : Nat → ObeliskV6.Forms.Gauss.GQ → ObeliskV6.Forms.Gauss.GQ :=
fun (x : Nat) (x_1 : ObeliskV6.Forms.Gauss.GQ) =>
  Nat.brecOn (motive := fun (x : Nat) => ObeliskV6.Forms.Gauss.GQ → ObeliskV6.Forms.Gauss.GQ) x
    ObeliskV6.Forms.Gauss.GQ.npowRec._f x_1
-/
#guard_msgs in
#print ObeliskV6.Forms.Gauss.GQ.npowRec

/--
info: def ObeliskV6.Forms.Gauss.GQ.normSq : ObeliskV6.Forms.Gauss.GQ → Rat :=
fun (a : ObeliskV6.Forms.Gauss.GQ) => a.re * a.re + a.im * a.im
-/
#guard_msgs in
#print ObeliskV6.Forms.Gauss.GQ.normSq

/--
info: def ObeliskV6.Forms.Gauss.GQ.zpowRec : Int → ObeliskV6.Forms.Gauss.GQ → ObeliskV6.Forms.Gauss.GQ :=
fun (x : Int) (x_1 : ObeliskV6.Forms.Gauss.GQ) =>
  match x, x_1 with
  | Int.ofNat n, a => a ^ n
  | Int.negSucc n, a => (a ^ (n + 1))⁻¹
-/
#guard_msgs in
#print ObeliskV6.Forms.Gauss.GQ.zpowRec

/--
info: 'ObeliskV6.Forms.Gauss.GQ.add_re' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Gauss.GQ.add_re

/--
info: ObeliskV6.Forms.Gauss.GQ.add_re (a b : ObeliskV6.Forms.Gauss.GQ) : (a + b).re = a.re + b.re
-/
#guard_msgs in
#check ObeliskV6.Forms.Gauss.GQ.add_re

/--
info: 'ObeliskV6.Forms.Gauss.GQ.add_im' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Gauss.GQ.add_im

/--
info: ObeliskV6.Forms.Gauss.GQ.add_im (a b : ObeliskV6.Forms.Gauss.GQ) : (a + b).im = a.im + b.im
-/
#guard_msgs in
#check ObeliskV6.Forms.Gauss.GQ.add_im

/--
info: 'ObeliskV6.Forms.Gauss.GQ.mul_re' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Gauss.GQ.mul_re

/--
info: ObeliskV6.Forms.Gauss.GQ.mul_re (a b : ObeliskV6.Forms.Gauss.GQ) : (a * b).re = a.re * b.re - a.im * b.im
-/
#guard_msgs in
#check ObeliskV6.Forms.Gauss.GQ.mul_re

/--
info: 'ObeliskV6.Forms.Gauss.GQ.mul_im' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Gauss.GQ.mul_im

/--
info: ObeliskV6.Forms.Gauss.GQ.mul_im (a b : ObeliskV6.Forms.Gauss.GQ) : (a * b).im = a.re * b.im + a.im * b.re
-/
#guard_msgs in
#check ObeliskV6.Forms.Gauss.GQ.mul_im

/--
info: 'ObeliskV6.Forms.Gauss.GQ.neg_re' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Gauss.GQ.neg_re

/--
info: ObeliskV6.Forms.Gauss.GQ.neg_re (a : ObeliskV6.Forms.Gauss.GQ) : (-a).re = -a.re
-/
#guard_msgs in
#check ObeliskV6.Forms.Gauss.GQ.neg_re

/--
info: 'ObeliskV6.Forms.Gauss.GQ.neg_im' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Gauss.GQ.neg_im

/--
info: ObeliskV6.Forms.Gauss.GQ.neg_im (a : ObeliskV6.Forms.Gauss.GQ) : (-a).im = -a.im
-/
#guard_msgs in
#check ObeliskV6.Forms.Gauss.GQ.neg_im

/--
info: 'ObeliskV6.Forms.Gauss.GQ.sub_re' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Gauss.GQ.sub_re

/--
info: ObeliskV6.Forms.Gauss.GQ.sub_re (a b : ObeliskV6.Forms.Gauss.GQ) : (a - b).re = a.re - b.re
-/
#guard_msgs in
#check ObeliskV6.Forms.Gauss.GQ.sub_re

/--
info: 'ObeliskV6.Forms.Gauss.GQ.sub_im' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Gauss.GQ.sub_im

/--
info: ObeliskV6.Forms.Gauss.GQ.sub_im (a b : ObeliskV6.Forms.Gauss.GQ) : (a - b).im = a.im - b.im
-/
#guard_msgs in
#check ObeliskV6.Forms.Gauss.GQ.sub_im

/--
info: 'ObeliskV6.Forms.Gauss.GQ.ofNat_re' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Gauss.GQ.ofNat_re

/--
info: ObeliskV6.Forms.Gauss.GQ.ofNat_re (n : Nat) : ObeliskV6.Forms.Gauss.GQ.re (OfNat.ofNat n) = (↑n : Rat)
-/
#guard_msgs in
#check ObeliskV6.Forms.Gauss.GQ.ofNat_re

/--
info: 'ObeliskV6.Forms.Gauss.GQ.ofNat_im' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Gauss.GQ.ofNat_im

/--
info: ObeliskV6.Forms.Gauss.GQ.ofNat_im (n : Nat) : ObeliskV6.Forms.Gauss.GQ.im (OfNat.ofNat n) = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.Gauss.GQ.ofNat_im

/--
info: 'ObeliskV6.Forms.Gauss.GQ.zero_re' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Gauss.GQ.zero_re

/--
info: ObeliskV6.Forms.Gauss.GQ.zero_re : ObeliskV6.Forms.Gauss.GQ.re 0 = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.Gauss.GQ.zero_re

/--
info: 'ObeliskV6.Forms.Gauss.GQ.zero_im' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Gauss.GQ.zero_im

/--
info: ObeliskV6.Forms.Gauss.GQ.zero_im : ObeliskV6.Forms.Gauss.GQ.im 0 = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.Gauss.GQ.zero_im

/--
info: 'ObeliskV6.Forms.Gauss.GQ.one_re' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Gauss.GQ.one_re

/--
info: ObeliskV6.Forms.Gauss.GQ.one_re : ObeliskV6.Forms.Gauss.GQ.re 1 = 1
-/
#guard_msgs in
#check ObeliskV6.Forms.Gauss.GQ.one_re

/--
info: 'ObeliskV6.Forms.Gauss.GQ.one_im' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Gauss.GQ.one_im

/--
info: ObeliskV6.Forms.Gauss.GQ.one_im : ObeliskV6.Forms.Gauss.GQ.im 1 = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.Gauss.GQ.one_im

/--
info: 'ObeliskV6.Forms.Gauss.GQ.two_re' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Gauss.GQ.two_re

/--
info: ObeliskV6.Forms.Gauss.GQ.two_re : ObeliskV6.Forms.Gauss.GQ.re 2 = 2
-/
#guard_msgs in
#check ObeliskV6.Forms.Gauss.GQ.two_re

/--
info: 'ObeliskV6.Forms.Gauss.GQ.two_im' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Gauss.GQ.two_im

/--
info: ObeliskV6.Forms.Gauss.GQ.two_im : ObeliskV6.Forms.Gauss.GQ.im 2 = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.Gauss.GQ.two_im

/--
info: 'ObeliskV6.Forms.Gauss.GQ.natCast_re' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Gauss.GQ.natCast_re

/--
info: ObeliskV6.Forms.Gauss.GQ.natCast_re (n : Nat) : (↑n : ObeliskV6.Forms.Gauss.GQ).re = (↑n : Rat)
-/
#guard_msgs in
#check ObeliskV6.Forms.Gauss.GQ.natCast_re

/--
info: 'ObeliskV6.Forms.Gauss.GQ.natCast_im' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Gauss.GQ.natCast_im

/--
info: ObeliskV6.Forms.Gauss.GQ.natCast_im (n : Nat) : (↑n : ObeliskV6.Forms.Gauss.GQ).im = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.Gauss.GQ.natCast_im

/--
info: 'ObeliskV6.Forms.Gauss.GQ.intCast_re' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Gauss.GQ.intCast_re

/--
info: ObeliskV6.Forms.Gauss.GQ.intCast_re (n : Int) : (↑n : ObeliskV6.Forms.Gauss.GQ).re = (↑n : Rat)
-/
#guard_msgs in
#check ObeliskV6.Forms.Gauss.GQ.intCast_re

/--
info: 'ObeliskV6.Forms.Gauss.GQ.intCast_im' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Gauss.GQ.intCast_im

/--
info: ObeliskV6.Forms.Gauss.GQ.intCast_im (n : Int) : (↑n : ObeliskV6.Forms.Gauss.GQ).im = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.Gauss.GQ.intCast_im

/--
info: 'ObeliskV6.Forms.Gauss.GQ.inv_re' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Gauss.GQ.inv_re

/--
info: ObeliskV6.Forms.Gauss.GQ.inv_re (a : ObeliskV6.Forms.Gauss.GQ) : a⁻¹.re = a.re / a.normSq
-/
#guard_msgs in
#check ObeliskV6.Forms.Gauss.GQ.inv_re

/--
info: 'ObeliskV6.Forms.Gauss.GQ.inv_im' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Gauss.GQ.inv_im

/--
info: ObeliskV6.Forms.Gauss.GQ.inv_im (a : ObeliskV6.Forms.Gauss.GQ) : a⁻¹.im = -a.im / a.normSq
-/
#guard_msgs in
#check ObeliskV6.Forms.Gauss.GQ.inv_im

/--
info: 'ObeliskV6.Forms.Gauss.GQ.sq_nn'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Gauss.GQ.sq_nn'

/--
info: ObeliskV6.Forms.Gauss.GQ.sq_nn' (a : Rat) : 0 ≤ a * a
-/
#guard_msgs in
#check ObeliskV6.Forms.Gauss.GQ.sq_nn'

/--
info: 'ObeliskV6.Forms.Gauss.GQ.normSq_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Gauss.GQ.normSq_eq_zero

/--
info: ObeliskV6.Forms.Gauss.GQ.normSq_eq_zero (a : ObeliskV6.Forms.Gauss.GQ) (h : a.normSq = 0) : a = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.Gauss.GQ.normSq_eq_zero

/--
info: 'ObeliskV6.Forms.Gauss.GQ.normSq_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Gauss.GQ.normSq_ne

/--
info: ObeliskV6.Forms.Gauss.GQ.normSq_ne (a : ObeliskV6.Forms.Gauss.GQ) (h : a ≠ 0) : a.normSq ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Forms.Gauss.GQ.normSq_ne

/--
info: def ObeliskV6.Forms.Gauss.GQ.I : ObeliskV6.Forms.Gauss.GQ :=
{ re := 0, im := 1 }
-/
#guard_msgs in
#print ObeliskV6.Forms.Gauss.GQ.I

/--
info: 'ObeliskV6.Forms.Gauss.GQ.I_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Gauss.GQ.I_sq

/--
info: ObeliskV6.Forms.Gauss.GQ.I_sq : ObeliskV6.Forms.Gauss.GQ.I * ObeliskV6.Forms.Gauss.GQ.I = -1
-/
#guard_msgs in
#check ObeliskV6.Forms.Gauss.GQ.I_sq

/--
info: def ObeliskV6.Forms.Gauss.GQ.conj : ObeliskV6.Forms.Gauss.GQ → ObeliskV6.Forms.Gauss.GQ :=
fun (a : ObeliskV6.Forms.Gauss.GQ) => { re := a.re, im := -a.im }
-/
#guard_msgs in
#print ObeliskV6.Forms.Gauss.GQ.conj

/--
info: 'ObeliskV6.Forms.Gauss.GQ.conj_re' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Gauss.GQ.conj_re

/--
info: ObeliskV6.Forms.Gauss.GQ.conj_re (a : ObeliskV6.Forms.Gauss.GQ) : a.conj.re = a.re
-/
#guard_msgs in
#check ObeliskV6.Forms.Gauss.GQ.conj_re

/--
info: 'ObeliskV6.Forms.Gauss.GQ.conj_im' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Gauss.GQ.conj_im

/--
info: ObeliskV6.Forms.Gauss.GQ.conj_im (a : ObeliskV6.Forms.Gauss.GQ) : a.conj.im = -a.im
-/
#guard_msgs in
#check ObeliskV6.Forms.Gauss.GQ.conj_im

/--
info: 'ObeliskV6.Forms.Gauss.GQ.conj_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Gauss.GQ.conj_mul

/--
info: ObeliskV6.Forms.Gauss.GQ.conj_mul (a b : ObeliskV6.Forms.Gauss.GQ) : (a * b).conj = a.conj * b.conj
-/
#guard_msgs in
#check ObeliskV6.Forms.Gauss.GQ.conj_mul

/--
info: 'ObeliskV6.Forms.Gauss.GQ.conj_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Gauss.GQ.conj_add

/--
info: ObeliskV6.Forms.Gauss.GQ.conj_add (a b : ObeliskV6.Forms.Gauss.GQ) : (a + b).conj = a.conj + b.conj
-/
#guard_msgs in
#check ObeliskV6.Forms.Gauss.GQ.conj_add

/--
info: 'ObeliskV6.Forms.Gauss.GQ.conj_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Gauss.GQ.conj_conj

/--
info: ObeliskV6.Forms.Gauss.GQ.conj_conj (a : ObeliskV6.Forms.Gauss.GQ) : a.conj.conj = a
-/
#guard_msgs in
#check ObeliskV6.Forms.Gauss.GQ.conj_conj

/--
info: 'ObeliskV6.Forms.Gauss.GQ.conj_I' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Gauss.GQ.conj_I

/--
info: ObeliskV6.Forms.Gauss.GQ.conj_I : ObeliskV6.Forms.Gauss.GQ.I.conj = -ObeliskV6.Forms.Gauss.GQ.I
-/
#guard_msgs in
#check ObeliskV6.Forms.Gauss.GQ.conj_I

/--
info: 'ObeliskV6.Forms.Gauss.GQ.mul_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Gauss.GQ.mul_conj

/--
info: ObeliskV6.Forms.Gauss.GQ.mul_conj (a : ObeliskV6.Forms.Gauss.GQ) : a * a.conj = { re := a.normSq, im := 0 }
-/
#guard_msgs in
#check ObeliskV6.Forms.Gauss.GQ.mul_conj

/--
info: def ObeliskV6.Forms.Gauss.GQ.ofRat : Rat → ObeliskV6.Forms.Gauss.GQ :=
fun (q : Rat) => { re := q, im := 0 }
-/
#guard_msgs in
#print ObeliskV6.Forms.Gauss.GQ.ofRat

/--
info: 'ObeliskV6.Forms.Gauss.GQ.mul_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Gauss.GQ.mul_eq_zero

/--
info: ObeliskV6.Forms.Gauss.GQ.mul_eq_zero {a b : ObeliskV6.Forms.Gauss.GQ} (h : a * b = 0) : a = 0 ∨ b = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.Gauss.GQ.mul_eq_zero
