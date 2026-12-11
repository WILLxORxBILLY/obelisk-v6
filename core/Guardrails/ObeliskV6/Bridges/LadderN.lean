import ObeliskV6.Bridges.LadderN

/-! # Guard entries for `ObeliskV6.Bridges.LadderN`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.LadderN — `core/ObeliskV6/Bridges/LadderN.lean` -/

/--
info: @[reducible] def ObeliskV6.Bridges.LadderN.V : Nat → Type :=
fun (n : Nat) => Fin n → Bool
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderN.V

/--
info: def ObeliskV6.Bridges.LadderN.tail : {n : Nat} → ObeliskV6.Bridges.LadderN.V (n + 1) → ObeliskV6.Bridges.LadderN.V n :=
fun {n : Nat} (a : ObeliskV6.Bridges.LadderN.V (n + 1)) (i : Fin n) => a i.succ
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderN.tail

/--
info: def ObeliskV6.Bridges.LadderN.vadd : {n : Nat} →
  ObeliskV6.Bridges.LadderN.V n → ObeliskV6.Bridges.LadderN.V n → ObeliskV6.Bridges.LadderN.V n :=
fun {n : Nat} (a b : ObeliskV6.Bridges.LadderN.V n) (i : Fin n) => a i ^^ b i
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderN.vadd

/--
info: def ObeliskV6.Bridges.LadderN.vzero : (n : Nat) → ObeliskV6.Bridges.LadderN.V n :=
fun (n : Nat) (x : Fin n) => false
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderN.vzero

/--
info: def ObeliskV6.Bridges.LadderN.par : (n : Nat) → ObeliskV6.Bridges.LadderN.V n → Bool :=
fun (x : Nat) (x_1 : ObeliskV6.Bridges.LadderN.V x) =>
  Nat.brecOn (motive := fun (x : Nat) => ObeliskV6.Bridges.LadderN.V x → Bool) x ObeliskV6.Bridges.LadderN.par._f x_1
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderN.par

/--
info: def ObeliskV6.Bridges.LadderN.dotB : (n : Nat) → ObeliskV6.Bridges.LadderN.V n → ObeliskV6.Bridges.LadderN.V n → Bool :=
fun (x : Nat) (x_1 x_2 : ObeliskV6.Bridges.LadderN.V x) =>
  Nat.brecOn (motive := fun (x : Nat) => ObeliskV6.Bridges.LadderN.V x → ObeliskV6.Bridges.LadderN.V x → Bool) x
    ObeliskV6.Bridges.LadderN.dotB._f x_1 x_2
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderN.dotB

/--
info: def ObeliskV6.Bridges.LadderN.omB : (n : Nat) → ObeliskV6.Bridges.LadderN.V n → ObeliskV6.Bridges.LadderN.V n → Bool :=
fun (x : Nat) (x_1 x_2 : ObeliskV6.Bridges.LadderN.V x) =>
  Nat.brecOn (motive := fun (x : Nat) => ObeliskV6.Bridges.LadderN.V x → ObeliskV6.Bridges.LadderN.V x → Bool) x
    ObeliskV6.Bridges.LadderN.omB._f x_1 x_2
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderN.omB

/--
info: 'ObeliskV6.Bridges.LadderN.tail_vadd' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderN.tail_vadd

/--
info: ObeliskV6.Bridges.LadderN.tail_vadd {n : Nat} (a b : ObeliskV6.Bridges.LadderN.V (n + 1)) :
  ObeliskV6.Bridges.LadderN.tail (ObeliskV6.Bridges.LadderN.vadd a b) =
    ObeliskV6.Bridges.LadderN.vadd (ObeliskV6.Bridges.LadderN.tail a) (ObeliskV6.Bridges.LadderN.tail b)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderN.tail_vadd

/--
info: 'ObeliskV6.Bridges.LadderN.tail_zero' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderN.tail_zero

/--
info: ObeliskV6.Bridges.LadderN.tail_zero (n : Nat) :
  ObeliskV6.Bridges.LadderN.tail (ObeliskV6.Bridges.LadderN.vzero (n + 1)) = ObeliskV6.Bridges.LadderN.vzero n
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderN.tail_zero

/--
info: 'ObeliskV6.Bridges.LadderN.par_add' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderN.par_add

/--
info: ObeliskV6.Bridges.LadderN.par_add (n : Nat) (a b : ObeliskV6.Bridges.LadderN.V n) :
  ObeliskV6.Bridges.LadderN.par n (ObeliskV6.Bridges.LadderN.vadd a b) =
    (ObeliskV6.Bridges.LadderN.par n a ^^ ObeliskV6.Bridges.LadderN.par n b)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderN.par_add

/--
info: 'ObeliskV6.Bridges.LadderN.par_zero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderN.par_zero

/--
info: ObeliskV6.Bridges.LadderN.par_zero (n : Nat) :
  ObeliskV6.Bridges.LadderN.par n (ObeliskV6.Bridges.LadderN.vzero n) = false
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderN.par_zero

/--
info: 'ObeliskV6.Bridges.LadderN.omB_add_left' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderN.omB_add_left

/--
info: ObeliskV6.Bridges.LadderN.omB_add_left (n : Nat) (a b c : ObeliskV6.Bridges.LadderN.V n) :
  ObeliskV6.Bridges.LadderN.omB n (ObeliskV6.Bridges.LadderN.vadd a b) c =
    (ObeliskV6.Bridges.LadderN.omB n a c ^^ ObeliskV6.Bridges.LadderN.omB n b c)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderN.omB_add_left

/--
info: 'ObeliskV6.Bridges.LadderN.omB_add_right' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderN.omB_add_right

/--
info: ObeliskV6.Bridges.LadderN.omB_add_right (n : Nat) (a b c : ObeliskV6.Bridges.LadderN.V n) :
  ObeliskV6.Bridges.LadderN.omB n a (ObeliskV6.Bridges.LadderN.vadd b c) =
    (ObeliskV6.Bridges.LadderN.omB n a b ^^ ObeliskV6.Bridges.LadderN.omB n a c)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderN.omB_add_right

/--
info: 'ObeliskV6.Bridges.LadderN.omB_zero_left' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderN.omB_zero_left

/--
info: ObeliskV6.Bridges.LadderN.omB_zero_left (n : Nat) (b : ObeliskV6.Bridges.LadderN.V n) :
  ObeliskV6.Bridges.LadderN.omB n (ObeliskV6.Bridges.LadderN.vzero n) b = false
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderN.omB_zero_left

/--
info: 'ObeliskV6.Bridges.LadderN.omB_zero_right' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderN.omB_zero_right

/--
info: ObeliskV6.Bridges.LadderN.omB_zero_right (n : Nat) (a : ObeliskV6.Bridges.LadderN.V n) :
  ObeliskV6.Bridges.LadderN.omB n a (ObeliskV6.Bridges.LadderN.vzero n) = false
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderN.omB_zero_right

/--
info: 'ObeliskV6.Bridges.LadderN.omB_cocycle' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderN.omB_cocycle

/--
info: ObeliskV6.Bridges.LadderN.omB_cocycle (n : Nat) (a b c : ObeliskV6.Bridges.LadderN.V n) :
  (ObeliskV6.Bridges.LadderN.omB n b c ^^ ObeliskV6.Bridges.LadderN.omB n (ObeliskV6.Bridges.LadderN.vadd a b) c ^^
        ObeliskV6.Bridges.LadderN.omB n a (ObeliskV6.Bridges.LadderN.vadd b c) ^^
      ObeliskV6.Bridges.LadderN.omB n a b) =
    false
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderN.omB_cocycle

/--
info: 'ObeliskV6.Bridges.LadderN.comm_form' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderN.comm_form

/--
info: ObeliskV6.Bridges.LadderN.comm_form (n : Nat) (a b : ObeliskV6.Bridges.LadderN.V n) :
  (ObeliskV6.Bridges.LadderN.omB n a b ^^ ObeliskV6.Bridges.LadderN.omB n b a) =
    (ObeliskV6.Bridges.LadderN.par n a && ObeliskV6.Bridges.LadderN.par n b ^^ ObeliskV6.Bridges.LadderN.dotB n a b)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderN.comm_form

/--
info: def ObeliskV6.Bridges.LadderN.e : {n : Nat} → Fin n → ObeliskV6.Bridges.LadderN.V n :=
fun {n : Nat} (i j : Fin n) => decide (j = i)
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderN.e

/--
info: 'ObeliskV6.Bridges.LadderN.tail_e0' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderN.tail_e0

/--
info: ObeliskV6.Bridges.LadderN.tail_e0 (n : Nat) :
  ObeliskV6.Bridges.LadderN.tail (ObeliskV6.Bridges.LadderN.e 0) = ObeliskV6.Bridges.LadderN.vzero n
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderN.tail_e0

/--
info: 'ObeliskV6.Bridges.LadderN.tail_es' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderN.tail_es

/--
info: ObeliskV6.Bridges.LadderN.tail_es {n : Nat} (j : Fin n) :
  ObeliskV6.Bridges.LadderN.tail (ObeliskV6.Bridges.LadderN.e j.succ) = ObeliskV6.Bridges.LadderN.e j
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderN.tail_es

/--
info: 'ObeliskV6.Bridges.LadderN.par_e' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderN.par_e

/--
info: ObeliskV6.Bridges.LadderN.par_e (n : Nat) (i : Fin n) :
  ObeliskV6.Bridges.LadderN.par n (ObeliskV6.Bridges.LadderN.e i) = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderN.par_e

/--
info: 'ObeliskV6.Bridges.LadderN.dot_zero_left' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderN.dot_zero_left

/--
info: ObeliskV6.Bridges.LadderN.dot_zero_left (n : Nat) (b : ObeliskV6.Bridges.LadderN.V n) :
  ObeliskV6.Bridges.LadderN.dotB n (ObeliskV6.Bridges.LadderN.vzero n) b = false
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderN.dot_zero_left

/--
info: 'ObeliskV6.Bridges.LadderN.dot_zero_right' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderN.dot_zero_right

/--
info: ObeliskV6.Bridges.LadderN.dot_zero_right (n : Nat) (a : ObeliskV6.Bridges.LadderN.V n) :
  ObeliskV6.Bridges.LadderN.dotB n a (ObeliskV6.Bridges.LadderN.vzero n) = false
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderN.dot_zero_right

/--
info: 'ObeliskV6.Bridges.LadderN.dot_e' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderN.dot_e

/--
info: ObeliskV6.Bridges.LadderN.dot_e (n : Nat) (i j : Fin n) :
  ObeliskV6.Bridges.LadderN.dotB n (ObeliskV6.Bridges.LadderN.e i) (ObeliskV6.Bridges.LadderN.e j) = decide (i = j)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderN.dot_e

/--
info: 'ObeliskV6.Bridges.LadderN.omB_e_self' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderN.omB_e_self

/--
info: ObeliskV6.Bridges.LadderN.omB_e_self (n : Nat) (i : Fin n) :
  ObeliskV6.Bridges.LadderN.omB n (ObeliskV6.Bridges.LadderN.e i) (ObeliskV6.Bridges.LadderN.e i) = false
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderN.omB_e_self

/--
info: @[reducible] def ObeliskV6.Bridges.LadderN.SW : Nat → Type :=
fun (n : Nat) => Bool × ObeliskV6.Bridges.LadderN.V n
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderN.SW

/--
info: def ObeliskV6.Bridges.LadderN.swMul : {n : Nat} →
  ObeliskV6.Bridges.LadderN.SW n → ObeliskV6.Bridges.LadderN.SW n → ObeliskV6.Bridges.LadderN.SW n :=
fun {n : Nat} (x y : ObeliskV6.Bridges.LadderN.SW n) =>
  (x.fst ^^ y.fst ^^ ObeliskV6.Bridges.LadderN.omB n x.snd y.snd, ObeliskV6.Bridges.LadderN.vadd x.snd y.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderN.swMul

/--
info: 'ObeliskV6.Bridges.LadderN.vadd_assoc' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderN.vadd_assoc

/--
info: ObeliskV6.Bridges.LadderN.vadd_assoc {n : Nat} (a b c : ObeliskV6.Bridges.LadderN.V n) :
  ObeliskV6.Bridges.LadderN.vadd (ObeliskV6.Bridges.LadderN.vadd a b) c =
    ObeliskV6.Bridges.LadderN.vadd a (ObeliskV6.Bridges.LadderN.vadd b c)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderN.vadd_assoc

/--
info: 'ObeliskV6.Bridges.LadderN.swMul_assoc' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderN.swMul_assoc

/--
info: ObeliskV6.Bridges.LadderN.swMul_assoc {n : Nat} (x y z : ObeliskV6.Bridges.LadderN.SW n) :
  ObeliskV6.Bridges.LadderN.swMul (ObeliskV6.Bridges.LadderN.swMul x y) z =
    ObeliskV6.Bridges.LadderN.swMul x (ObeliskV6.Bridges.LadderN.swMul y z)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderN.swMul_assoc

/--
info: 'ObeliskV6.Bridges.LadderN.vadd_self' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderN.vadd_self

/--
info: ObeliskV6.Bridges.LadderN.vadd_self {n : Nat} (a : ObeliskV6.Bridges.LadderN.V n) :
  ObeliskV6.Bridges.LadderN.vadd a a = ObeliskV6.Bridges.LadderN.vzero n
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderN.vadd_self

/--
info: 'ObeliskV6.Bridges.LadderN.gen_sq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderN.gen_sq

/--
info: ObeliskV6.Bridges.LadderN.gen_sq {n : Nat} (i : Fin n) :
  ObeliskV6.Bridges.LadderN.swMul (false, ObeliskV6.Bridges.LadderN.e i) (false, ObeliskV6.Bridges.LadderN.e i) =
    (false, ObeliskV6.Bridges.LadderN.vzero n)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderN.gen_sq

/--
info: 'ObeliskV6.Bridges.LadderN.vadd_comm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderN.vadd_comm

/--
info: ObeliskV6.Bridges.LadderN.vadd_comm {n : Nat} (a b : ObeliskV6.Bridges.LadderN.V n) :
  ObeliskV6.Bridges.LadderN.vadd a b = ObeliskV6.Bridges.LadderN.vadd b a
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderN.vadd_comm

/--
info: 'ObeliskV6.Bridges.LadderN.gen_anti' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderN.gen_anti

/--
info: ObeliskV6.Bridges.LadderN.gen_anti {n : Nat} (i j : Fin n) (h : i ≠ j) :
  ObeliskV6.Bridges.LadderN.swMul (false, ObeliskV6.Bridges.LadderN.e i) (false, ObeliskV6.Bridges.LadderN.e j) =
    (!(ObeliskV6.Bridges.LadderN.swMul (false, ObeliskV6.Bridges.LadderN.e j)
            (false, ObeliskV6.Bridges.LadderN.e i)).fst,
      (ObeliskV6.Bridges.LadderN.swMul (false, ObeliskV6.Bridges.LadderN.e j)
          (false, ObeliskV6.Bridges.LadderN.e i)).snd)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderN.gen_anti

/--
info: def ObeliskV6.Bridges.LadderN.iota : (n : Nat) → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Bridges.LadderN.V (n + 2) :=
fun (n : Nat) (a : ObeliskV6.Cocycles.Z2xZ2.G) (i : Fin (n + 2)) =>
  if (↑i : Nat) = 0 then a.snd else if (↑i : Nat) = 1 then a.fst else false
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderN.iota

/--
info: 'ObeliskV6.Bridges.LadderN.iota_add' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderN.iota_add

/--
info: ObeliskV6.Bridges.LadderN.iota_add (n : Nat) (a b : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.LadderN.iota n (ObeliskV6.Cocycles.Z2xZ2.add a b) =
    ObeliskV6.Bridges.LadderN.vadd (ObeliskV6.Bridges.LadderN.iota n a) (ObeliskV6.Bridges.LadderN.iota n b)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderN.iota_add

/--
info: def ObeliskV6.Bridges.LadderN.omI : (n : Nat) → ObeliskV6.Bridges.LadderN.V n → ObeliskV6.Bridges.LadderN.V n → Int :=
fun (n : Nat) (a b : ObeliskV6.Bridges.LadderN.V n) => ObeliskV6.Cocycles.Z2xZ2.v (ObeliskV6.Bridges.LadderN.omB n a b)
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderN.omI

/--
info: 'ObeliskV6.Bridges.LadderN.tail_tail_iota' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderN.tail_tail_iota

/--
info: ObeliskV6.Bridges.LadderN.tail_tail_iota (n : Nat) (a : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.LadderN.tail (ObeliskV6.Bridges.LadderN.tail (ObeliskV6.Bridges.LadderN.iota n a)) =
    ObeliskV6.Bridges.LadderN.vzero n
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderN.tail_tail_iota

/--
info: 'ObeliskV6.Bridges.LadderN.par_tail_iota' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderN.par_tail_iota

/--
info: ObeliskV6.Bridges.LadderN.par_tail_iota (n : Nat) (a : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.LadderN.par (n + 1) (ObeliskV6.Bridges.LadderN.tail (ObeliskV6.Bridges.LadderN.iota n a)) = a.fst
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderN.par_tail_iota

/--
info: 'ObeliskV6.Bridges.LadderN.omI_iota' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderN.omI_iota

/--
info: ObeliskV6.Bridges.LadderN.omI_iota (n : Nat) (a b : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.LadderN.omI (n + 2) (ObeliskV6.Bridges.LadderN.iota n a) (ObeliskV6.Bridges.LadderN.iota n b) =
    ObeliskV6.Bridges.LadderFive.om a b
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderN.omI_iota

/--
info: def ObeliskV6.Bridges.LadderN.d3 : {n : Nat} →
  (ObeliskV6.Bridges.LadderN.V n → ObeliskV6.Bridges.LadderN.V n → Int) →
    ObeliskV6.Bridges.LadderN.V n → ObeliskV6.Bridges.LadderN.V n → ObeliskV6.Bridges.LadderN.V n → Int :=
fun {n : Nat} (f : ObeliskV6.Bridges.LadderN.V n → ObeliskV6.Bridges.LadderN.V n → Int)
    (a b c : ObeliskV6.Bridges.LadderN.V n) =>
  f b c - f (ObeliskV6.Bridges.LadderN.vadd a b) c + f a (ObeliskV6.Bridges.LadderN.vadd b c) - f a b
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderN.d3

/--
info: def ObeliskV6.Bridges.LadderN.sq1N : (n : Nat) →
  ObeliskV6.Bridges.LadderN.V n → ObeliskV6.Bridges.LadderN.V n → ObeliskV6.Bridges.LadderN.V n → Int :=
fun (n : Nat) (a b c : ObeliskV6.Bridges.LadderN.V n) =>
  ObeliskV6.Bridges.LadderN.d3 (ObeliskV6.Bridges.LadderN.omI n) a b c / 2 % 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderN.sq1N

/--
info: def ObeliskV6.Bridges.LadderN.c1N : (n : Nat) →
  ObeliskV6.Bridges.LadderN.V n →
    ObeliskV6.Bridges.LadderN.V n →
      ObeliskV6.Bridges.LadderN.V n → ObeliskV6.Bridges.LadderN.V n → ObeliskV6.Bridges.LadderN.V n → Int :=
fun (n : Nat) (a b c d e' : ObeliskV6.Bridges.LadderN.V n) =>
  ObeliskV6.Bridges.LadderN.omI n a b * ObeliskV6.Bridges.LadderN.sq1N n c d e'
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderN.c1N

/--
info: 'ObeliskV6.Bridges.LadderN.c1_iota' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderN.c1_iota

/--
info: ObeliskV6.Bridges.LadderN.c1_iota (n : Nat) (a b c d e' : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.LadderN.c1N (n + 2) (ObeliskV6.Bridges.LadderN.iota n a) (ObeliskV6.Bridges.LadderN.iota n b)
      (ObeliskV6.Bridges.LadderN.iota n c) (ObeliskV6.Bridges.LadderN.iota n d) (ObeliskV6.Bridges.LadderN.iota n e') =
    ObeliskV6.Bridges.LadderFive.c1 a b c d e'
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderN.c1_iota

/--
info: 'ObeliskV6.Bridges.LadderN.omega_not_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderN.omega_not_coboundary

/--
info: ObeliskV6.Bridges.LadderN.omega_not_coboundary (n : Nat) :
  ¬∃ (β : ObeliskV6.Bridges.LadderN.V (n + 2) → Rat),
      ∀ (a b : ObeliskV6.Bridges.LadderN.V (n + 2)),
        ∃ (m : Int),
          (↑(ObeliskV6.Bridges.LadderN.omI (n + 2) a b) : Rat) / 2 -
              (β a + β b - β (ObeliskV6.Bridges.LadderN.vadd a b)) =
            (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderN.omega_not_coboundary

/--
info: def ObeliskV6.Bridges.LadderN.cob5 : {n : Nat} →
  (ObeliskV6.Bridges.LadderN.V n →
      ObeliskV6.Bridges.LadderN.V n → ObeliskV6.Bridges.LadderN.V n → ObeliskV6.Bridges.LadderN.V n → Rat) →
    ObeliskV6.Bridges.LadderN.V n →
      ObeliskV6.Bridges.LadderN.V n →
        ObeliskV6.Bridges.LadderN.V n → ObeliskV6.Bridges.LadderN.V n → ObeliskV6.Bridges.LadderN.V n → Rat :=
fun {n : Nat}
    (β :
      ObeliskV6.Bridges.LadderN.V n →
        ObeliskV6.Bridges.LadderN.V n → ObeliskV6.Bridges.LadderN.V n → ObeliskV6.Bridges.LadderN.V n → Rat)
    (a b c d e' : ObeliskV6.Bridges.LadderN.V n) =>
  β b c d e' - β (ObeliskV6.Bridges.LadderN.vadd a b) c d e' + β a (ObeliskV6.Bridges.LadderN.vadd b c) d e' -
        β a b (ObeliskV6.Bridges.LadderN.vadd c d) e' +
      β a b c (ObeliskV6.Bridges.LadderN.vadd d e') -
    β a b c d
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderN.cob5

/--
info: 'ObeliskV6.Bridges.LadderN.c1_not_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderN.c1_not_coboundary

/--
info: ObeliskV6.Bridges.LadderN.c1_not_coboundary (n : Nat) :
  ¬∃ (β :
      ObeliskV6.Bridges.LadderN.V (n + 2) →
        ObeliskV6.Bridges.LadderN.V (n + 2) →
          ObeliskV6.Bridges.LadderN.V (n + 2) → ObeliskV6.Bridges.LadderN.V (n + 2) → Rat),
      ∀ (a b c d e' : ObeliskV6.Bridges.LadderN.V (n + 2)),
        ∃ (m : Int),
          (↑(ObeliskV6.Bridges.LadderN.c1N (n + 2) a b c d e') : Rat) / 2 -
              ObeliskV6.Bridges.LadderN.cob5 β a b c d e' =
            (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderN.c1_not_coboundary

/--
info: 'ObeliskV6.Bridges.LadderN.vadd_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderN.vadd_zero

/--
info: ObeliskV6.Bridges.LadderN.vadd_zero {n : Nat} (a : ObeliskV6.Bridges.LadderN.V n) :
  ObeliskV6.Bridges.LadderN.vadd a (ObeliskV6.Bridges.LadderN.vzero n) = a
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderN.vadd_zero

/--
info: 'ObeliskV6.Bridges.LadderN.zero_vadd' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderN.zero_vadd

/--
info: ObeliskV6.Bridges.LadderN.zero_vadd {n : Nat} (a : ObeliskV6.Bridges.LadderN.V n) :
  ObeliskV6.Bridges.LadderN.vadd (ObeliskV6.Bridges.LadderN.vzero n) a = a
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderN.zero_vadd

/--
info: def ObeliskV6.Bridges.LadderN.pick : {n : Nat} → ObeliskV6.Bridges.LadderN.V n → Bool → ObeliskV6.Bridges.LadderN.V n :=
fun {n : Nat} (a : ObeliskV6.Bridges.LadderN.V n) (b : Bool) =>
  if b = true then a else ObeliskV6.Bridges.LadderN.vzero n
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderN.pick

/--
info: 'ObeliskV6.Bridges.LadderN.sq1_cyclic' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderN.sq1_cyclic

/--
info: ObeliskV6.Bridges.LadderN.sq1_cyclic (n : Nat) (a : ObeliskV6.Bridges.LadderN.V n) (x y z : Bool) :
  ObeliskV6.Bridges.LadderN.sq1N n (ObeliskV6.Bridges.LadderN.pick a x) (ObeliskV6.Bridges.LadderN.pick a y)
      (ObeliskV6.Bridges.LadderN.pick a z) =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderN.sq1_cyclic

/--
info: 'ObeliskV6.Bridges.LadderN.c1_cyclic' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderN.c1_cyclic

/--
info: ObeliskV6.Bridges.LadderN.c1_cyclic (n : Nat) (a : ObeliskV6.Bridges.LadderN.V n) (x y z w u : Bool) :
  ObeliskV6.Bridges.LadderN.c1N n (ObeliskV6.Bridges.LadderN.pick a x) (ObeliskV6.Bridges.LadderN.pick a y)
      (ObeliskV6.Bridges.LadderN.pick a z) (ObeliskV6.Bridges.LadderN.pick a w) (ObeliskV6.Bridges.LadderN.pick a u) =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderN.c1_cyclic
