import ObeliskV6.Bridges.LadderSix

/-! # Guard entries for `ObeliskV6.Bridges.LadderSix`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.LadderSix — `core/ObeliskV6/Bridges/LadderSix.lean` -/

/--
info: @[reducible] def ObeliskV6.Bridges.LadderSix.K : Type :=
Bool × Bool × Bool
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.K

/--
info: def ObeliskV6.Bridges.LadderSix.kadd : ObeliskV6.Bridges.LadderSix.K →
  ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K :=
fun (x y : ObeliskV6.Bridges.LadderSix.K) => (x.fst ^^ y.fst, x.snd.fst ^^ y.snd.fst, x.snd.snd ^^ y.snd.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.kadd

/--
info: def ObeliskV6.Bridges.LadderSix.kzero : ObeliskV6.Bridges.LadderSix.K :=
(false, false, false)
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.kzero

/--
info: def ObeliskV6.Bridges.LadderSix.bit : Fin 3 → ObeliskV6.Bridges.LadderSix.K → Bool :=
fun (i : Fin 3) (x : ObeliskV6.Bridges.LadderSix.K) =>
  if (↑i : Nat) = 0 then x.fst else if (↑i : Nat) = 1 then x.snd.fst else x.snd.snd
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.bit

/--
info: 'ObeliskV6.Bridges.LadderSix.bit_add' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSix.bit_add

/--
info: ObeliskV6.Bridges.LadderSix.bit_add (i : Fin 3) (x y : ObeliskV6.Bridges.LadderSix.K) :
  ObeliskV6.Bridges.LadderSix.bit i (ObeliskV6.Bridges.LadderSix.kadd x y) =
    (ObeliskV6.Bridges.LadderSix.bit i x ^^ ObeliskV6.Bridges.LadderSix.bit i y)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSix.bit_add

/--
info: 'ObeliskV6.Bridges.LadderSix.kadd_assoc' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSix.kadd_assoc

/--
info: ObeliskV6.Bridges.LadderSix.kadd_assoc (x y w : ObeliskV6.Bridges.LadderSix.K) :
  ObeliskV6.Bridges.LadderSix.kadd (ObeliskV6.Bridges.LadderSix.kadd x y) w =
    ObeliskV6.Bridges.LadderSix.kadd x (ObeliskV6.Bridges.LadderSix.kadd y w)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSix.kadd_assoc

/--
info: def ObeliskV6.Bridges.LadderSix.term : Fin 3 →
  Fin 3 →
    Fin 3 →
      ObeliskV6.Bridges.LadderSix.K →
        ObeliskV6.Bridges.LadderSix.K →
          ObeliskV6.Bridges.LadderSix.K →
            ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → Bool :=
fun (i j k : Fin 3) (a b c d e f : ObeliskV6.Bridges.LadderSix.K) =>
  ObeliskV6.Bridges.LadderSix.bit i a && ObeliskV6.Bridges.LadderSix.bit j b && ObeliskV6.Bridges.LadderSix.bit j c &&
        ObeliskV6.Bridges.LadderSix.bit k d &&
      ObeliskV6.Bridges.LadderSix.bit k e &&
    ObeliskV6.Bridges.LadderSix.bit k f
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.term

/--
info: def ObeliskV6.Bridges.LadderSix.ySum : List (Fin 3 × Fin 3 × Fin 3) →
  ObeliskV6.Bridges.LadderSix.K →
    ObeliskV6.Bridges.LadderSix.K →
      ObeliskV6.Bridges.LadderSix.K →
        ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → Bool :=
fun (x : List (Fin 3 × Fin 3 × Fin 3)) (x_1 x_2 x_3 x_4 x_5 x_6 : ObeliskV6.Bridges.LadderSix.K) =>
  List.brecOn (motive := fun (x : List (Fin 3 × Fin 3 × Fin 3)) =>
    ObeliskV6.Bridges.LadderSix.K →
      ObeliskV6.Bridges.LadderSix.K →
        ObeliskV6.Bridges.LadderSix.K →
          ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → Bool)
    x ObeliskV6.Bridges.LadderSix.ySum._f x_1 x_2 x_3 x_4 x_5 x_6
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.ySum

/--
info: def ObeliskV6.Bridges.LadderSix.perms : List (Fin 3 × Fin 3 × Fin 3) :=
[(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.perms

/--
info: def ObeliskV6.Bridges.LadderSix.yB : ObeliskV6.Bridges.LadderSix.K →
  ObeliskV6.Bridges.LadderSix.K →
    ObeliskV6.Bridges.LadderSix.K →
      ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → Bool :=
ObeliskV6.Bridges.LadderSix.ySum ObeliskV6.Bridges.LadderSix.perms
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.yB

/--
info: def ObeliskV6.Bridges.LadderSix.yI : ObeliskV6.Bridges.LadderSix.K →
  ObeliskV6.Bridges.LadderSix.K →
    ObeliskV6.Bridges.LadderSix.K →
      ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → Int :=
fun (a b c d e f : ObeliskV6.Bridges.LadderSix.K) =>
  ObeliskV6.Cocycles.Z2xZ2.v (ObeliskV6.Bridges.LadderSix.yB a b c d e f)
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.yI

/--
info: def ObeliskV6.Bridges.LadderSix.dB : (ObeliskV6.Bridges.LadderSix.K →
    ObeliskV6.Bridges.LadderSix.K →
      ObeliskV6.Bridges.LadderSix.K →
        ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → Bool) →
  ObeliskV6.Bridges.LadderSix.K →
    ObeliskV6.Bridges.LadderSix.K →
      ObeliskV6.Bridges.LadderSix.K →
        ObeliskV6.Bridges.LadderSix.K →
          ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → Bool :=
fun
    (F :
      ObeliskV6.Bridges.LadderSix.K →
        ObeliskV6.Bridges.LadderSix.K →
          ObeliskV6.Bridges.LadderSix.K →
            ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → Bool)
    (a b c d e f g : ObeliskV6.Bridges.LadderSix.K) =>
  F b c d e f g ^^
    (F (ObeliskV6.Bridges.LadderSix.kadd a b) c d e f g ^^
      (F a (ObeliskV6.Bridges.LadderSix.kadd b c) d e f g ^^
        (F a b (ObeliskV6.Bridges.LadderSix.kadd c d) e f g ^^
          (F a b c (ObeliskV6.Bridges.LadderSix.kadd d e) f g ^^
            (F a b c d (ObeliskV6.Bridges.LadderSix.kadd e f) g ^^
              (F a b c d e (ObeliskV6.Bridges.LadderSix.kadd f g) ^^ F a b c d e f))))))
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.dB

/--
info: 'ObeliskV6.Bridges.LadderSix.dB_xor' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSix.dB_xor

/--
info: ObeliskV6.Bridges.LadderSix.dB_xor
  (F H :
    ObeliskV6.Bridges.LadderSix.K →
      ObeliskV6.Bridges.LadderSix.K →
        ObeliskV6.Bridges.LadderSix.K →
          ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → Bool)
  (a b c d e f g : ObeliskV6.Bridges.LadderSix.K) :
  ObeliskV6.Bridges.LadderSix.dB (fun (a b c d e f : ObeliskV6.Bridges.LadderSix.K) => F a b c d e f ^^ H a b c d e f) a
      b c d e f g =
    (ObeliskV6.Bridges.LadderSix.dB F a b c d e f g ^^ ObeliskV6.Bridges.LadderSix.dB H a b c d e f g)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSix.dB_xor

/--
info: 'ObeliskV6.Bridges.LadderSix.term_cocycle' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSix.term_cocycle

/--
info: ObeliskV6.Bridges.LadderSix.term_cocycle (i j k : Fin 3) (a b c d e f g : ObeliskV6.Bridges.LadderSix.K) :
  ObeliskV6.Bridges.LadderSix.dB (ObeliskV6.Bridges.LadderSix.term i j k) a b c d e f g = false
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSix.term_cocycle

/--
info: 'ObeliskV6.Bridges.LadderSix.ySum_cocycle' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSix.ySum_cocycle

/--
info: ObeliskV6.Bridges.LadderSix.ySum_cocycle (L : List (Fin 3 × Fin 3 × Fin 3))
  (a b c d e f g : ObeliskV6.Bridges.LadderSix.K) :
  ObeliskV6.Bridges.LadderSix.dB (ObeliskV6.Bridges.LadderSix.ySum L) a b c d e f g = false
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSix.ySum_cocycle

/--
info: def ObeliskV6.Bridges.LadderSix.d7 : (ObeliskV6.Bridges.LadderSix.K →
    ObeliskV6.Bridges.LadderSix.K →
      ObeliskV6.Bridges.LadderSix.K →
        ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → Int) →
  ObeliskV6.Bridges.LadderSix.K →
    ObeliskV6.Bridges.LadderSix.K →
      ObeliskV6.Bridges.LadderSix.K →
        ObeliskV6.Bridges.LadderSix.K →
          ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → Int :=
fun
    (F :
      ObeliskV6.Bridges.LadderSix.K →
        ObeliskV6.Bridges.LadderSix.K →
          ObeliskV6.Bridges.LadderSix.K →
            ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → Int)
    (a b c d e f g : ObeliskV6.Bridges.LadderSix.K) =>
  F b c d e f g - F (ObeliskV6.Bridges.LadderSix.kadd a b) c d e f g +
              F a (ObeliskV6.Bridges.LadderSix.kadd b c) d e f g -
            F a b (ObeliskV6.Bridges.LadderSix.kadd c d) e f g +
          F a b c (ObeliskV6.Bridges.LadderSix.kadd d e) f g -
        F a b c d (ObeliskV6.Bridges.LadderSix.kadd e f) g +
      F a b c d e (ObeliskV6.Bridges.LadderSix.kadd f g) -
    F a b c d e f
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.d7

/--
info: 'ObeliskV6.Bridges.LadderSix.v_alt' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSix.v_alt

/--
info: ObeliskV6.Bridges.LadderSix.v_alt (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) :
  (ObeliskV6.Cocycles.Z2xZ2.v b1 - ObeliskV6.Cocycles.Z2xZ2.v b2 + ObeliskV6.Cocycles.Z2xZ2.v b3 -
                ObeliskV6.Cocycles.Z2xZ2.v b4 +
              ObeliskV6.Cocycles.Z2xZ2.v b5 -
            ObeliskV6.Cocycles.Z2xZ2.v b6 +
          ObeliskV6.Cocycles.Z2xZ2.v b7 -
        ObeliskV6.Cocycles.Z2xZ2.v b8) %
      2 =
    ObeliskV6.Cocycles.Z2xZ2.v (b1 ^^ (b2 ^^ (b3 ^^ (b4 ^^ (b5 ^^ (b6 ^^ (b7 ^^ b8)))))))
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSix.v_alt

/--
info: 'ObeliskV6.Bridges.LadderSix.cocycle' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSix.cocycle

/--
info: ObeliskV6.Bridges.LadderSix.cocycle (a b c d e f g : ObeliskV6.Bridges.LadderSix.K) :
  ObeliskV6.Bridges.LadderSix.d7 ObeliskV6.Bridges.LadderSix.yI a b c d e f g % 2 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSix.cocycle

/--
info: @[reducible] def ObeliskV6.Bridges.LadderSix.T7 : Type :=
ObeliskV6.Bridges.LadderSix.K ×
  ObeliskV6.Bridges.LadderSix.K ×
    ObeliskV6.Bridges.LadderSix.K ×
      ObeliskV6.Bridges.LadderSix.K ×
        ObeliskV6.Bridges.LadderSix.K × ObeliskV6.Bridges.LadderSix.K × ObeliskV6.Bridges.LadderSix.K
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.T7

/--
info: def ObeliskV6.Bridges.LadderSix.cob6K : (ObeliskV6.Bridges.LadderSix.K →
    ObeliskV6.Bridges.LadderSix.K →
      ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → Rat) →
  ObeliskV6.Bridges.LadderSix.K →
    ObeliskV6.Bridges.LadderSix.K →
      ObeliskV6.Bridges.LadderSix.K →
        ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → Rat :=
fun
    (β :
      ObeliskV6.Bridges.LadderSix.K →
        ObeliskV6.Bridges.LadderSix.K →
          ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → Rat)
    (a b c d e f : ObeliskV6.Bridges.LadderSix.K) =>
  β b c d e f - β (ObeliskV6.Bridges.LadderSix.kadd a b) c d e f + β a (ObeliskV6.Bridges.LadderSix.kadd b c) d e f -
          β a b (ObeliskV6.Bridges.LadderSix.kadd c d) e f +
        β a b c (ObeliskV6.Bridges.LadderSix.kadd d e) f -
      β a b c d (ObeliskV6.Bridges.LadderSix.kadd e f) +
    β a b c d e
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.cob6K

/--
info: def ObeliskV6.Bridges.LadderSix.d7Q : (ObeliskV6.Bridges.LadderSix.K →
    ObeliskV6.Bridges.LadderSix.K →
      ObeliskV6.Bridges.LadderSix.K →
        ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → Rat) →
  ObeliskV6.Bridges.LadderSix.K →
    ObeliskV6.Bridges.LadderSix.K →
      ObeliskV6.Bridges.LadderSix.K →
        ObeliskV6.Bridges.LadderSix.K →
          ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → Rat :=
fun
    (F :
      ObeliskV6.Bridges.LadderSix.K →
        ObeliskV6.Bridges.LadderSix.K →
          ObeliskV6.Bridges.LadderSix.K →
            ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → Rat)
    (a b c d e f g : ObeliskV6.Bridges.LadderSix.K) =>
  F b c d e f g - F (ObeliskV6.Bridges.LadderSix.kadd a b) c d e f g +
              F a (ObeliskV6.Bridges.LadderSix.kadd b c) d e f g -
            F a b (ObeliskV6.Bridges.LadderSix.kadd c d) e f g +
          F a b c (ObeliskV6.Bridges.LadderSix.kadd d e) f g -
        F a b c d (ObeliskV6.Bridges.LadderSix.kadd e f) g +
      F a b c d e (ObeliskV6.Bridges.LadderSix.kadd f g) -
    F a b c d e f
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.d7Q

/--
info: 'ObeliskV6.Bridges.LadderSix.dd_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSix.dd_zero

/--
info: ObeliskV6.Bridges.LadderSix.dd_zero
  (β :
    ObeliskV6.Bridges.LadderSix.K →
      ObeliskV6.Bridges.LadderSix.K →
        ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → Rat)
  (a b c d e f g : ObeliskV6.Bridges.LadderSix.K) :
  ObeliskV6.Bridges.LadderSix.d7Q (ObeliskV6.Bridges.LadderSix.cob6K β) a b c d e f g = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSix.dd_zero

/--
info: def ObeliskV6.Bridges.LadderSix.faces7 : ObeliskV6.Bridges.LadderSix.T7 →
  List
    (ObeliskV6.Bridges.LadderSix.K ×
      ObeliskV6.Bridges.LadderSix.K ×
        ObeliskV6.Bridges.LadderSix.K ×
          ObeliskV6.Bridges.LadderSix.K × ObeliskV6.Bridges.LadderSix.K × ObeliskV6.Bridges.LadderSix.K) :=
fun (x : ObeliskV6.Bridges.LadderSix.T7) =>
  match x with
  | (a, b, c, d, e, f, g) =>
    [(b, c, d, e, f, g), (ObeliskV6.Bridges.LadderSix.kadd a b, c, d, e, f, g),
      (a, ObeliskV6.Bridges.LadderSix.kadd b c, d, e, f, g), (a, b, ObeliskV6.Bridges.LadderSix.kadd c d, e, f, g),
      (a, b, c, ObeliskV6.Bridges.LadderSix.kadd d e, f, g), (a, b, c, d, ObeliskV6.Bridges.LadderSix.kadd e f, g),
      (a, b, c, d, e, ObeliskV6.Bridges.LadderSix.kadd f g), (a, b, c, d, e, f)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.faces7

/--
info: def ObeliskV6.Bridges.LadderSix.kcode : ObeliskV6.Bridges.LadderSix.K → Nat :=
fun (x : ObeliskV6.Bridges.LadderSix.K) =>
  ((if x.fst = true then 1 else 0) + if x.snd.fst = true then 2 else 0) + if x.snd.snd = true then 4 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.kcode

/--
info: def ObeliskV6.Bridges.LadderSix.kdec : Nat → ObeliskV6.Bridges.LadderSix.K :=
fun (n : Nat) => (n.testBit 0, n.testBit 1, n.testBit 2)
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.kdec

/--
info: 'ObeliskV6.Bridges.LadderSix.kcode_lt' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSix.kcode_lt

/--
info: ObeliskV6.Bridges.LadderSix.kcode_lt (x : ObeliskV6.Bridges.LadderSix.K) : ObeliskV6.Bridges.LadderSix.kcode x < 8
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSix.kcode_lt

/--
info: 'ObeliskV6.Bridges.LadderSix.kdec_kcode' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSix.kdec_kcode

/--
info: ObeliskV6.Bridges.LadderSix.kdec_kcode (x : ObeliskV6.Bridges.LadderSix.K) :
  ObeliskV6.Bridges.LadderSix.kdec (ObeliskV6.Bridges.LadderSix.kcode x) = x
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSix.kdec_kcode

/--
info: def ObeliskV6.Bridges.LadderSix.key6 : ObeliskV6.Bridges.LadderSix.K ×
    ObeliskV6.Bridges.LadderSix.K ×
      ObeliskV6.Bridges.LadderSix.K ×
        ObeliskV6.Bridges.LadderSix.K × ObeliskV6.Bridges.LadderSix.K × ObeliskV6.Bridges.LadderSix.K →
  Nat :=
fun
    (t :
      ObeliskV6.Bridges.LadderSix.K ×
        ObeliskV6.Bridges.LadderSix.K ×
          ObeliskV6.Bridges.LadderSix.K ×
            ObeliskV6.Bridges.LadderSix.K × ObeliskV6.Bridges.LadderSix.K × ObeliskV6.Bridges.LadderSix.K) =>
  match t with
  | (a, b, c, d, e, f) =>
    ObeliskV6.Bridges.LadderSix.kcode a +
      8 *
        (ObeliskV6.Bridges.LadderSix.kcode b +
          8 *
            (ObeliskV6.Bridges.LadderSix.kcode c +
              8 *
                (ObeliskV6.Bridges.LadderSix.kcode d +
                  8 * (ObeliskV6.Bridges.LadderSix.kcode e + 8 * ObeliskV6.Bridges.LadderSix.kcode f))))
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.key6

/--
info: def ObeliskV6.Bridges.LadderSix.dec6 : Nat →
  ObeliskV6.Bridges.LadderSix.K ×
    ObeliskV6.Bridges.LadderSix.K ×
      ObeliskV6.Bridges.LadderSix.K ×
        ObeliskV6.Bridges.LadderSix.K × ObeliskV6.Bridges.LadderSix.K × ObeliskV6.Bridges.LadderSix.K :=
fun (n : Nat) =>
  (ObeliskV6.Bridges.LadderSix.kdec (n % 8), ObeliskV6.Bridges.LadderSix.kdec (n / 8 % 8),
    ObeliskV6.Bridges.LadderSix.kdec (n / 64 % 8), ObeliskV6.Bridges.LadderSix.kdec (n / 512 % 8),
    ObeliskV6.Bridges.LadderSix.kdec (n / 4096 % 8), ObeliskV6.Bridges.LadderSix.kdec (n / 32768 % 8))
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.dec6

/--
info: 'ObeliskV6.Bridges.LadderSix.dec6_key6' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSix.dec6_key6

/--
info: ObeliskV6.Bridges.LadderSix.dec6_key6
  (t :
    ObeliskV6.Bridges.LadderSix.K ×
      ObeliskV6.Bridges.LadderSix.K ×
        ObeliskV6.Bridges.LadderSix.K ×
          ObeliskV6.Bridges.LadderSix.K × ObeliskV6.Bridges.LadderSix.K × ObeliskV6.Bridges.LadderSix.K) :
  ObeliskV6.Bridges.LadderSix.dec6 (ObeliskV6.Bridges.LadderSix.key6 t) = t
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSix.dec6_key6

/--
info: def ObeliskV6.Bridges.LadderSix.dec7 : Nat → ObeliskV6.Bridges.LadderSix.T7 :=
fun (n : Nat) =>
  (ObeliskV6.Bridges.LadderSix.kdec (n % 8), ObeliskV6.Bridges.LadderSix.kdec (n / 8 % 8),
    ObeliskV6.Bridges.LadderSix.kdec (n / 64 % 8), ObeliskV6.Bridges.LadderSix.kdec (n / 512 % 8),
    ObeliskV6.Bridges.LadderSix.kdec (n / 4096 % 8), ObeliskV6.Bridges.LadderSix.kdec (n / 32768 % 8),
    ObeliskV6.Bridges.LadderSix.kdec (n / 262144 % 8))
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.dec7

/--
info: def ObeliskV6.Bridges.LadderSix.oddMask : List Nat → Nat :=
fun (L : List Nat) => List.foldl (fun (acc n : Nat) => acc ^^^ 2 ^ n) 0 L
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.oddMask

/--
info: 'ObeliskV6.Bridges.LadderSix.foldl_testBit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSix.foldl_testBit

/--
info: ObeliskV6.Bridges.LadderSix.foldl_testBit (L : List Nat) (acc k : Nat) :
  (List.foldl (fun (acc n : Nat) => acc ^^^ 2 ^ n) acc L).testBit k = (acc.testBit k ^^ List.count k L % 2 == 1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSix.foldl_testBit

/--
info: 'ObeliskV6.Bridges.LadderSix.count_even_of_oddMask' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSix.count_even_of_oddMask

/--
info: ObeliskV6.Bridges.LadderSix.count_even_of_oddMask (L : List Nat) (h : ObeliskV6.Bridges.LadderSix.oddMask L = 0)
  (k : Nat) : List.count k L % 2 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSix.count_even_of_oddMask

/--
info: 'ObeliskV6.Bridges.LadderSix.sum_erase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSix.sum_erase

/--
info: ObeliskV6.Bridges.LadderSix.sum_erase (g : Nat → Int) (L : List Nat) (t : Nat) (h : t ∈ L) :
  (List.map g L).sum = g t + (List.map g (L.erase t)).sum
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSix.sum_erase

/--
info: 'ObeliskV6.Bridges.LadderSix.sum_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSix.sum_even

/--
info: ObeliskV6.Bridges.LadderSix.sum_even (F : List Nat) (g : Nat → Int) (h : ∀ (t : Nat), t ∈ F → List.count t F % 2 = 0) :
  (List.map g F).sum % 2 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSix.sum_even

/--
info: def ObeliskV6.Bridges.LadderSix.ev : (ObeliskV6.Bridges.LadderSix.K →
    ObeliskV6.Bridges.LadderSix.K →
      ObeliskV6.Bridges.LadderSix.K →
        ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → Int) →
  ObeliskV6.Bridges.LadderSix.K ×
      ObeliskV6.Bridges.LadderSix.K ×
        ObeliskV6.Bridges.LadderSix.K ×
          ObeliskV6.Bridges.LadderSix.K × ObeliskV6.Bridges.LadderSix.K × ObeliskV6.Bridges.LadderSix.K →
    Int :=
fun
    (M :
      ObeliskV6.Bridges.LadderSix.K →
        ObeliskV6.Bridges.LadderSix.K →
          ObeliskV6.Bridges.LadderSix.K →
            ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → Int)
    (t :
      ObeliskV6.Bridges.LadderSix.K ×
        ObeliskV6.Bridges.LadderSix.K ×
          ObeliskV6.Bridges.LadderSix.K ×
            ObeliskV6.Bridges.LadderSix.K × ObeliskV6.Bridges.LadderSix.K × ObeliskV6.Bridges.LadderSix.K) =>
  M t.fst t.snd.fst t.snd.snd.fst t.snd.snd.snd.fst t.snd.snd.snd.snd.fst t.snd.snd.snd.snd.snd
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.ev

/--
info: def ObeliskV6.Bridges.LadderSix.dAt : (ObeliskV6.Bridges.LadderSix.K →
    ObeliskV6.Bridges.LadderSix.K →
      ObeliskV6.Bridges.LadderSix.K →
        ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → Int) →
  ObeliskV6.Bridges.LadderSix.T7 → Int :=
fun
    (M :
      ObeliskV6.Bridges.LadderSix.K →
        ObeliskV6.Bridges.LadderSix.K →
          ObeliskV6.Bridges.LadderSix.K →
            ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → Int)
    (x : ObeliskV6.Bridges.LadderSix.T7) =>
  ObeliskV6.Bridges.LadderSix.d7 M x.fst x.snd.fst x.snd.snd.fst x.snd.snd.snd.fst x.snd.snd.snd.snd.fst
    x.snd.snd.snd.snd.snd.fst x.snd.snd.snd.snd.snd.snd
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.dAt

/--
info: 'ObeliskV6.Bridges.LadderSix.d7_faces' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSix.d7_faces

/--
info: ObeliskV6.Bridges.LadderSix.d7_faces
  (M :
    ObeliskV6.Bridges.LadderSix.K →
      ObeliskV6.Bridges.LadderSix.K →
        ObeliskV6.Bridges.LadderSix.K →
          ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → Int)
  (x : ObeliskV6.Bridges.LadderSix.T7) :
  (ObeliskV6.Bridges.LadderSix.dAt M x -
        (List.map (ObeliskV6.Bridges.LadderSix.ev M) (ObeliskV6.Bridges.LadderSix.faces7 x)).sum) %
      2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSix.d7_faces

/--
info: 'ObeliskV6.Bridges.LadderSix.sum_faces_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSix.sum_faces_even

/--
info: ObeliskV6.Bridges.LadderSix.sum_faces_even
  (M :
    ObeliskV6.Bridges.LadderSix.K →
      ObeliskV6.Bridges.LadderSix.K →
        ObeliskV6.Bridges.LadderSix.K →
          ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → Int)
  (z : List ObeliskV6.Bridges.LadderSix.T7)
  (hz :
    ObeliskV6.Bridges.LadderSix.oddMask
        (List.map ObeliskV6.Bridges.LadderSix.key6 (List.flatMap ObeliskV6.Bridges.LadderSix.faces7 z)) =
      0) :
  (List.map (ObeliskV6.Bridges.LadderSix.dAt M) z).sum % 2 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSix.sum_faces_even

/--
info: 'ObeliskV6.Bridges.LadderSix.detector' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSix.detector

/--
info: ObeliskV6.Bridges.LadderSix.detector
  (F :
    ObeliskV6.Bridges.LadderSix.K →
      ObeliskV6.Bridges.LadderSix.K →
        ObeliskV6.Bridges.LadderSix.K →
          ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → Int)
  (z : List ObeliskV6.Bridges.LadderSix.T7)
  (hz :
    ObeliskV6.Bridges.LadderSix.oddMask
        (List.map ObeliskV6.Bridges.LadderSix.key6 (List.flatMap ObeliskV6.Bridges.LadderSix.faces7 z)) =
      0)
  (hs : (List.map (ObeliskV6.Bridges.LadderSix.dAt F) z).sum % 4 = 2) :
  ¬∃ (β :
      ObeliskV6.Bridges.LadderSix.K →
        ObeliskV6.Bridges.LadderSix.K →
          ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → Rat),
      ∀ (a b c d e f : ObeliskV6.Bridges.LadderSix.K),
        ∃ (m : Int), (↑(F a b c d e f) : Rat) / 2 - ObeliskV6.Bridges.LadderSix.cob6K β a b c d e f = (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSix.detector

/--
info: def ObeliskV6.Bridges.LadderSix.zKeys : List Nat :=
have y :=
  have y :=
    have y :=
      have y :=
        have y :=
          have y := [1197329, 1198081, 1198144, 1198162, 1198218, 1198225];
          1197140 :: 1197154 :: 1197196 :: 1197217 :: 1197322 :: y;
        have y := 1196065 :: 1196548 :: 1196692 :: 1196706 :: 1196800 :: 1196818 :: y;
        1190028 :: 1190049 :: 1190154 :: 1190161 :: 1196044 :: y;
      have y :=
        have y := 1188928 :: 1188964 :: 1189132 :: 1189153 :: 1189972 :: 1189986 :: y;
        1188480 :: 1188516 :: 1188628 :: 1188642 :: 1188865 :: y;
      have y := 1185954 :: 1186048 :: 1186066 :: 1187850 :: 1187857 :: 1188354 :: y;
      1184932 :: 1185044 :: 1185058 :: 1185796 :: 1185940 :: y;
    have y :=
      have y :=
        have y := 1179916 :: 1179937 :: 1183762 :: 1183780 :: 1184770 :: 1184896 :: y;
        1132817 :: 1179730 :: 1179748 :: 1179786 :: 1179793 :: y;
      have y := 1131809 :: 1132628 :: 1132642 :: 1132684 :: 1132705 :: 1132810 :: y;
      1131298 :: 1131521 :: 1131584 :: 1131620 :: 1131788 :: y;
    have y :=
      have y := 1130506 :: 1130513 :: 1131010 :: 1131136 :: 1131172 :: 1131284 :: y;
      1124353 :: 1124416 :: 1124452 :: 1124620 :: 1124641 :: y;
    have y := 1120546 :: 1122316 :: 1122337 :: 1122820 :: 1123072 :: 1123108 :: y;
    1119524 :: 1120258 :: 1120384 :: 1120420 :: 1120532 :: y;
  have y :=
    have y :=
      have y :=
        have y := 1114378 :: 1114385 :: 1118228 :: 1118242 :: 1119236 :: 1119488 :: y;
        1100050 :: 1114196 :: 1114210 :: 1114252 :: 1114273 :: y;
      have y := 1099028 :: 1099042 :: 1099780 :: 1099924 :: 1099938 :: 1100032 :: y;
      1097746 :: 1097764 :: 1098754 :: 1098880 :: 1098916 :: y;
    have y :=
      have y := 1090852 :: 1091586 :: 1091712 :: 1091748 :: 1091860 :: 1091874 :: y;
      1081636 :: 1089556 :: 1089570 :: 1090564 :: 1090816 :: y;
    have y := 1050769 :: 1050892 :: 1050913 :: 1081492 :: 1081506 :: 1081618 :: y;
    1049866 :: 1049873 :: 1050706 :: 1050724 :: 1050762 :: y;
  have y :=
    have y :=
      have y := 1049362 :: 1049380 :: 1049684 :: 1049698 :: 1049740 :: 1049761 :: y;
      673953 :: 674058 :: 674065 :: 1049236 :: 1049250 :: y;
    have y := 672868 :: 673036 :: 673057 :: 673876 :: 673890 :: 673932 :: y;
    672420 :: 672532 :: 672546 :: 672769 :: 672832 :: y;
  have y :=
    have y := 665868 :: 665889 :: 671754 :: 671761 :: 672258 :: 672384 :: y;
    664320 :: 664356 :: 665601 :: 665664 :: 665700 :: y;
  have y := 661668 :: 661780 :: 661794 :: 663564 :: 663585 :: 664068 :: y;
  660484 :: 660736 :: 660772 :: 661506 :: 661632 :: y;
have y :=
  have y :=
    have y :=
      have y :=
        have y := 655500 :: 655521 :: 655626 :: 655633 :: 659476 :: 659490 :: y;
        608356 :: 608524 :: 608545 :: 655444 :: 655458 :: y;
      have y := 606241 :: 606724 :: 606976 :: 607012 :: 608257 :: 608320 :: y;
      593956 :: 595972 :: 596224 :: 596260 :: 606220 :: y;
    have y :=
      have y := 575778 :: 589888 :: 589924 :: 590092 :: 590113 :: 590336 :: y;
      574756 :: 575490 :: 575616 :: 575652 :: 575764 :: y;
    have y := 567552 :: 567588 :: 573460 :: 573474 :: 574468 :: 574720 :: y;
    557332 :: 557346 :: 558080 :: 565284 :: 567300 :: y;
  have y :=
    have y :=
      have y := 528386 :: 529408 :: 532481 :: 532992 :: 557184 :: 557220 :: y;
      526434 :: 526476 :: 526497 :: 526602 :: 526609 :: y;
    have y := 525313 :: 525376 :: 525412 :: 525580 :: 525601 :: 526420 :: y;
    524802 :: 524928 :: 524964 :: 525076 :: 525090 :: y;
  have y :=
    have y := 410914 :: 411652 :: 411796 :: 411810 :: 411904 :: 411922 :: y;
    409636 :: 410626 :: 410752 :: 410788 :: 410900 :: y;
  have y := 403458 :: 403584 :: 403620 :: 403732 :: 403746 :: 409618 :: y;
  401428 :: 401442 :: 402436 :: 402688 :: 402724 :: y;
have y :=
  have y :=
    have y :=
      have y := 346388 :: 346402 :: 393364 :: 393378 :: 393490 :: 393508 :: y;
      345344 :: 345380 :: 346114 :: 346240 :: 346276 :: y;
    have y := 337924 :: 338176 :: 338212 :: 344084 :: 344098 :: 345092 :: y;
    327844 :: 327956 :: 327970 :: 328704 :: 335908 :: y;
  have y :=
    have y := 264354 :: 264466 :: 264484 :: 270338 :: 271360 :: 327808 :: y;
    263296 :: 263332 :: 263444 :: 263458 :: 264340 :: y;
  have y := 65553 :: 69634 :: 70656 :: 73729 :: 74240 :: 263170 :: y;
  18721 :: 32786 :: 40962 :: 41984 :: 65546 :: y;
have y :=
  have y :=
    have y := 17681 :: 18514 :: 18532 :: 18570 :: 18577 :: 18700 :: y;
    17492 :: 17506 :: 17548 :: 17569 :: 17674 :: y;
  have y := 10506 :: 10513 :: 17044 :: 17058 :: 17170 :: 17188 :: y;
  9505 :: 10324 :: 10338 :: 10380 :: 10401 :: y;
have y :=
  have y := 8980 :: 8994 :: 9217 :: 9280 :: 9316 :: 9484 :: y;
  8202 :: 8209 :: 8706 :: 8832 :: 8868 :: y;
have y := 5410 :: 6292 :: 6306 :: 6418 :: 6436 :: y;
4114 :: 5122 :: 5248 :: 5284 :: 5396 :: y
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.zKeys

/--
info: def ObeliskV6.Bridges.LadderSix.zCycle : List ObeliskV6.Bridges.LadderSix.T7 :=
List.map ObeliskV6.Bridges.LadderSix.dec7 ObeliskV6.Bridges.LadderSix.zKeys
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.zCycle

/--
info: 'ObeliskV6.Bridges.LadderSix.zCycle_even' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSix.zCycle_even

/--
info: ObeliskV6.Bridges.LadderSix.zCycle_even :
  ObeliskV6.Bridges.LadderSix.oddMask
      (List.map ObeliskV6.Bridges.LadderSix.key6
        (List.flatMap ObeliskV6.Bridges.LadderSix.faces7 ObeliskV6.Bridges.LadderSix.zCycle)) =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSix.zCycle_even

/--
info: 'ObeliskV6.Bridges.LadderSix.zCycle_odd' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSix.zCycle_odd

/--
info: ObeliskV6.Bridges.LadderSix.zCycle_odd :
  (List.map (ObeliskV6.Bridges.LadderSix.dAt ObeliskV6.Bridges.LadderSix.yI) ObeliskV6.Bridges.LadderSix.zCycle).sum %
      4 =
    2
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSix.zCycle_odd

/--
info: 'ObeliskV6.Bridges.LadderSix.not_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSix.not_coboundary

/--
info: ObeliskV6.Bridges.LadderSix.not_coboundary :
  ¬∃ (β :
      ObeliskV6.Bridges.LadderSix.K →
        ObeliskV6.Bridges.LadderSix.K →
          ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → Rat),
      ∀ (a b c d e f : ObeliskV6.Bridges.LadderSix.K),
        ∃ (m : Int),
          (↑(ObeliskV6.Bridges.LadderSix.yI a b c d e f) : Rat) / 2 - ObeliskV6.Bridges.LadderSix.cob6K β a b c d e f =
            (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSix.not_coboundary

/--
info: def ObeliskV6.Bridges.LadderSix.jmap : ObeliskV6.Bridges.LadderSix.K →
  ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Bridges.LadderSix.K :=
fun (u w : ObeliskV6.Bridges.LadderSix.K) (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
  (a.fst && u.fst ^^ a.snd && w.fst, a.fst && u.snd.fst ^^ a.snd && w.snd.fst, a.fst && u.snd.snd ^^ a.snd && w.snd.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.jmap

/--
info: 'ObeliskV6.Bridges.LadderSix.jmap_add' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSix.jmap_add

/--
info: ObeliskV6.Bridges.LadderSix.jmap_add (u w : ObeliskV6.Bridges.LadderSix.K) (a b : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.LadderSix.jmap u w (ObeliskV6.Cocycles.Z2xZ2.add a b) =
    ObeliskV6.Bridges.LadderSix.kadd (ObeliskV6.Bridges.LadderSix.jmap u w a) (ObeliskV6.Bridges.LadderSix.jmap u w b)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSix.jmap_add

/--
info: def ObeliskV6.Bridges.LadderSix.yJ : ObeliskV6.Bridges.LadderSix.K →
  ObeliskV6.Bridges.LadderSix.K →
    ObeliskV6.Cocycles.Z2xZ2.G →
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G →
          ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun (u w : ObeliskV6.Bridges.LadderSix.K) (a b c d e f : ObeliskV6.Cocycles.Z2xZ2.G) =>
  ObeliskV6.Bridges.LadderSix.yI (ObeliskV6.Bridges.LadderSix.jmap u w a) (ObeliskV6.Bridges.LadderSix.jmap u w b)
    (ObeliskV6.Bridges.LadderSix.jmap u w c) (ObeliskV6.Bridges.LadderSix.jmap u w d)
    (ObeliskV6.Bridges.LadderSix.jmap u w e) (ObeliskV6.Bridges.LadderSix.jmap u w f)
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.yJ

/--
info: def ObeliskV6.Bridges.LadderSix.cob6I : (ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G →
      ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int) →
  ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G →
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun
    (β :
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G →
          ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int)
    (a b c d e f : ObeliskV6.Cocycles.Z2xZ2.G) =>
  β b c d e f - β (ObeliskV6.Cocycles.Z2xZ2.add a b) c d e f + β a (ObeliskV6.Cocycles.Z2xZ2.add b c) d e f -
          β a b (ObeliskV6.Cocycles.Z2xZ2.add c d) e f +
        β a b c (ObeliskV6.Cocycles.Z2xZ2.add d e) f -
      β a b c d (ObeliskV6.Cocycles.Z2xZ2.add e f) +
    β a b c d e
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.cob6I

/--
info: def ObeliskV6.Bridges.LadderSix.cob6Q : (ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G →
      ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat) →
  ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G →
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat :=
fun
    (β :
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G →
          ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat)
    (a b c d e f : ObeliskV6.Cocycles.Z2xZ2.G) =>
  β b c d e f - β (ObeliskV6.Cocycles.Z2xZ2.add a b) c d e f + β a (ObeliskV6.Cocycles.Z2xZ2.add b c) d e f -
          β a b (ObeliskV6.Cocycles.Z2xZ2.add c d) e f +
        β a b c (ObeliskV6.Cocycles.Z2xZ2.add d e) f -
      β a b c d (ObeliskV6.Cocycles.Z2xZ2.add e f) +
    β a b c d e
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.cob6Q

/--
info: def ObeliskV6.Bridges.LadderSix.kdot : ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Bridges.LadderSix.K → Bool :=
fun (l u : ObeliskV6.Bridges.LadderSix.K) => l.fst && u.fst ^^ (l.snd.fst && u.snd.fst ^^ l.snd.snd && u.snd.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.kdot

/--
info: def ObeliskV6.Bridges.LadderSix.basis : ObeliskV6.Bridges.LadderSix.K →
  ObeliskV6.Bridges.LadderSix.K × ObeliskV6.Bridges.LadderSix.K :=
fun (l : ObeliskV6.Bridges.LadderSix.K) =>
  match ObeliskV6.Bridges.LadderSix.kcode l with
  | 1 => ((false, true, false), false, false, true)
  | 2 => ((true, false, false), false, false, true)
  | 3 => ((true, true, false), false, false, true)
  | 4 => ((true, false, false), false, true, false)
  | 5 => ((false, true, false), true, false, true)
  | 6 => ((true, false, false), false, true, true)
  | x => ((true, true, false), true, false, true)
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.basis

/--
info: def ObeliskV6.Bridges.LadderSix.kMask : Nat :=
120782936123586623995749032553205046696692790528834021803863975689800457526348476687817161596127054277805583128178084237730662233079958493170648251467584153276592635271858363749940401933824207396822295017571979392039338697396630253879408604034954310750293071442842850287500562621155055391949265071286045900800
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.kMask

/--
info: def ObeliskV6.Bridges.LadderSix.gcode : ObeliskV6.Cocycles.Z2xZ2.G → Nat :=
fun (a : ObeliskV6.Cocycles.Z2xZ2.G) => (if a.fst = true then 2 else 0) + if a.snd = true then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.gcode

/--
info: def ObeliskV6.Bridges.LadderSix.key5 : ObeliskV6.Cocycles.Z2xZ2.G →
  ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Nat :=
fun (a b c d e : ObeliskV6.Cocycles.Z2xZ2.G) =>
  ObeliskV6.Bridges.LadderSix.gcode a +
    4 *
      (ObeliskV6.Bridges.LadderSix.gcode b +
        4 *
          (ObeliskV6.Bridges.LadderSix.gcode c +
            4 * (ObeliskV6.Bridges.LadderSix.gcode d + 4 * ObeliskV6.Bridges.LadderSix.gcode e)))
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.key5

/--
info: def ObeliskV6.Bridges.LadderSix.beta4 : ObeliskV6.Bridges.LadderSix.K →
  ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G →
      ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun (l : ObeliskV6.Bridges.LadderSix.K) (a b c d e : ObeliskV6.Cocycles.Z2xZ2.G) =>
  if ObeliskV6.Bridges.LadderSix.kcode l = 7 then
    ObeliskV6.Bridges.LadderFive.c1 a b c d e +
      2 * if ObeliskV6.Bridges.LadderSix.kMask.testBit (ObeliskV6.Bridges.LadderSix.key5 a b c d e) = true then 1 else 0
  else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.beta4

/--
info: def ObeliskV6.Bridges.LadderSix.allK : List ObeliskV6.Bridges.LadderSix.K :=
[(false, false, false), (true, false, false), (false, true, false), (true, true, false), (false, false, true),
  (true, false, true), (false, true, true), (true, true, true)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.allK

/--
info: 'ObeliskV6.Bridges.LadderSix.mem_allK' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSix.mem_allK

/--
info: ObeliskV6.Bridges.LadderSix.mem_allK (x : ObeliskV6.Bridges.LadderSix.K) : x ∈ ObeliskV6.Bridges.LadderSix.allK
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSix.mem_allK

/--
info: 'ObeliskV6.Bridges.LadderSix.mem_allG' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSix.mem_allG

/--
info: ObeliskV6.Bridges.LadderSix.mem_allG (x : ObeliskV6.Cocycles.Z2xZ2.G) : x ∈ ObeliskV6.Cocycles.Z2xZ2.allG
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSix.mem_allG

/--
info: 'ObeliskV6.Bridges.LadderSix.basis_check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSix.basis_check

/--
info: ObeliskV6.Bridges.LadderSix.basis_check :
  (ObeliskV6.Bridges.LadderSix.allK.all fun (l : ObeliskV6.Bridges.LadderSix.K) =>
      l == ObeliskV6.Bridges.LadderSix.kzero ||
        ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
          ObeliskV6.Cocycles.Z2xZ2.allG.all fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
            ObeliskV6.Cocycles.Z2xZ2.allG.all fun (c : ObeliskV6.Cocycles.Z2xZ2.G) =>
              ObeliskV6.Cocycles.Z2xZ2.allG.all fun (d : ObeliskV6.Cocycles.Z2xZ2.G) =>
                ObeliskV6.Cocycles.Z2xZ2.allG.all fun (e : ObeliskV6.Cocycles.Z2xZ2.G) =>
                  ObeliskV6.Cocycles.Z2xZ2.allG.all fun (f : ObeliskV6.Cocycles.Z2xZ2.G) =>
                    (2 *
                            ObeliskV6.Bridges.LadderSix.yJ (ObeliskV6.Bridges.LadderSix.basis l).fst
                              (ObeliskV6.Bridges.LadderSix.basis l).snd a b c d e f -
                          ObeliskV6.Bridges.LadderSix.cob6I (ObeliskV6.Bridges.LadderSix.beta4 l) a b c d e f) %
                        4 ==
                      0) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSix.basis_check

/--
info: def ObeliskV6.Bridges.LadderSix.coord : ObeliskV6.Bridges.LadderSix.K →
  ObeliskV6.Bridges.LadderSix.K → ObeliskV6.Cocycles.Z2xZ2.G :=
fun (l u : ObeliskV6.Bridges.LadderSix.K) =>
  (List.find?
        (fun (g : ObeliskV6.Cocycles.Z2xZ2.G) =>
          ObeliskV6.Bridges.LadderSix.jmap (ObeliskV6.Bridges.LadderSix.basis l).fst
              (ObeliskV6.Bridges.LadderSix.basis l).snd g ==
            u)
        ObeliskV6.Cocycles.Z2xZ2.allG).getD
    ObeliskV6.Cocycles.Z2xZ2.zero
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.coord

/--
info: 'ObeliskV6.Bridges.LadderSix.coord_spec_all' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSix.coord_spec_all

/--
info: ObeliskV6.Bridges.LadderSix.coord_spec_all :
  (ObeliskV6.Bridges.LadderSix.allK.all fun (l : ObeliskV6.Bridges.LadderSix.K) =>
      ObeliskV6.Bridges.LadderSix.allK.all fun (u : ObeliskV6.Bridges.LadderSix.K) =>
        l == ObeliskV6.Bridges.LadderSix.kzero || ObeliskV6.Bridges.LadderSix.kdot l u ||
          ObeliskV6.Bridges.LadderSix.jmap (ObeliskV6.Bridges.LadderSix.basis l).fst
              (ObeliskV6.Bridges.LadderSix.basis l).snd (ObeliskV6.Bridges.LadderSix.coord l u) ==
            u) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSix.coord_spec_all

/--
info: 'ObeliskV6.Bridges.LadderSix.coord_spec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSix.coord_spec

/--
info: ObeliskV6.Bridges.LadderSix.coord_spec (l u : ObeliskV6.Bridges.LadderSix.K)
  (hl : l ≠ ObeliskV6.Bridges.LadderSix.kzero) (hu : ObeliskV6.Bridges.LadderSix.kdot l u = false) :
  ObeliskV6.Bridges.LadderSix.jmap (ObeliskV6.Bridges.LadderSix.basis l).fst (ObeliskV6.Bridges.LadderSix.basis l).snd
      (ObeliskV6.Bridges.LadderSix.coord l u) =
    u
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSix.coord_spec

/--
info: def ObeliskV6.Bridges.LadderSix.phi : ObeliskV6.Cocycles.Z2xZ2.G →
  ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G :=
fun (x y a : ObeliskV6.Cocycles.Z2xZ2.G) => (a.fst && x.fst ^^ a.snd && y.fst, a.fst && x.snd ^^ a.snd && y.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderSix.phi

/--
info: 'ObeliskV6.Bridges.LadderSix.phi_add' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSix.phi_add

/--
info: ObeliskV6.Bridges.LadderSix.phi_add (x y a b : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.LadderSix.phi x y (ObeliskV6.Cocycles.Z2xZ2.add a b) =
    ObeliskV6.Cocycles.Z2xZ2.add (ObeliskV6.Bridges.LadderSix.phi x y a) (ObeliskV6.Bridges.LadderSix.phi x y b)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSix.phi_add

/--
info: 'ObeliskV6.Bridges.LadderSix.jmap_phi' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSix.jmap_phi

/--
info: ObeliskV6.Bridges.LadderSix.jmap_phi (u0 w0 : ObeliskV6.Bridges.LadderSix.K) (x y a : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.LadderSix.jmap u0 w0 (ObeliskV6.Bridges.LadderSix.phi x y a) =
    ObeliskV6.Bridges.LadderSix.jmap (ObeliskV6.Bridges.LadderSix.jmap u0 w0 x)
      (ObeliskV6.Bridges.LadderSix.jmap u0 w0 y) a
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSix.jmap_phi

/--
info: 'ObeliskV6.Bridges.LadderSix.pull' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSix.pull

/--
info: ObeliskV6.Bridges.LadderSix.pull
  (β :
    ObeliskV6.Cocycles.Z2xZ2.G →
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int)
  (x y a b c d e f : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.LadderSix.cob6I
      (fun (a b c d e : ObeliskV6.Cocycles.Z2xZ2.G) =>
        β (ObeliskV6.Bridges.LadderSix.phi x y a) (ObeliskV6.Bridges.LadderSix.phi x y b)
          (ObeliskV6.Bridges.LadderSix.phi x y c) (ObeliskV6.Bridges.LadderSix.phi x y d)
          (ObeliskV6.Bridges.LadderSix.phi x y e))
      a b c d e f =
    ObeliskV6.Bridges.LadderSix.cob6I β (ObeliskV6.Bridges.LadderSix.phi x y a) (ObeliskV6.Bridges.LadderSix.phi x y b)
      (ObeliskV6.Bridges.LadderSix.phi x y c) (ObeliskV6.Bridges.LadderSix.phi x y d)
      (ObeliskV6.Bridges.LadderSix.phi x y e) (ObeliskV6.Bridges.LadderSix.phi x y f)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSix.pull

/--
info: 'ObeliskV6.Bridges.LadderSix.rat_of_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSix.rat_of_int

/--
info: ObeliskV6.Bridges.LadderSix.rat_of_int (Y : Int)
  (B :
    ObeliskV6.Cocycles.Z2xZ2.G →
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int)
  (a b c d e f : ObeliskV6.Cocycles.Z2xZ2.G) (h : (2 * Y - ObeliskV6.Bridges.LadderSix.cob6I B a b c d e f) % 4 = 0) :
  ∃ (m : Int),
    (↑Y : Rat) / 2 -
        ObeliskV6.Bridges.LadderSix.cob6Q (fun (a b c d e : ObeliskV6.Cocycles.Z2xZ2.G) => (↑(B a b c d e) : Rat) / 4) a
          b c d e f =
      (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSix.rat_of_int

/--
info: 'ObeliskV6.Bridges.LadderSix.vanishes_on_proper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderSix.vanishes_on_proper

/--
info: ObeliskV6.Bridges.LadderSix.vanishes_on_proper (l u w : ObeliskV6.Bridges.LadderSix.K)
  (hl : l ≠ ObeliskV6.Bridges.LadderSix.kzero) (hu : ObeliskV6.Bridges.LadderSix.kdot l u = false)
  (hw : ObeliskV6.Bridges.LadderSix.kdot l w = false) :
  ∃ (β :
    ObeliskV6.Cocycles.Z2xZ2.G →
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat),
    ∀ (a b c d e f : ObeliskV6.Cocycles.Z2xZ2.G),
      ∃ (m : Int),
        (↑(ObeliskV6.Bridges.LadderSix.yJ u w a b c d e f) : Rat) / 2 -
            ObeliskV6.Bridges.LadderSix.cob6Q β a b c d e f =
          (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderSix.vanishes_on_proper
