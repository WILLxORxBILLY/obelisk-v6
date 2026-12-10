import ObeliskV6.Bridges.MirrorExtension

/-! # Guard entries for `ObeliskV6.Bridges.MirrorExtension`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.MirrorExtension — `core/ObeliskV6/Bridges/MirrorExtension.lean` -/

/--
info: @[reducible] def ObeliskV6.Bridges.MirrorExtension.D : Type :=
ObeliskV6.Cocycles.Z2xZ2.G × Bool
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorExtension.D

/--
info: def ObeliskV6.Bridges.MirrorExtension.sw : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G :=
fun (k : ObeliskV6.Cocycles.Z2xZ2.G) => (k.snd, k.fst)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorExtension.sw

/--
info: def ObeliskV6.Bridges.MirrorExtension.mul : ObeliskV6.Bridges.MirrorExtension.D →
  ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D :=
fun (x y : ObeliskV6.Bridges.MirrorExtension.D) =>
  (ObeliskV6.Cocycles.Z2xZ2.add x.fst (if x.snd = true then ObeliskV6.Bridges.MirrorExtension.sw y.fst else y.fst),
    x.snd ^^ y.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorExtension.mul

/--
info: def ObeliskV6.Bridges.MirrorExtension.one : ObeliskV6.Bridges.MirrorExtension.D :=
(ObeliskV6.Cocycles.Z2xZ2.zero, false)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorExtension.one

/--
info: def ObeliskV6.Bridges.MirrorExtension.inv : ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D :=
fun (x : ObeliskV6.Bridges.MirrorExtension.D) =>
  (if x.snd = true then ObeliskV6.Bridges.MirrorExtension.sw x.fst else x.fst, x.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorExtension.inv

/--
info: def ObeliskV6.Bridges.MirrorExtension.iota : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Bridges.MirrorExtension.D :=
fun (k : ObeliskV6.Cocycles.Z2xZ2.G) => (k, false)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorExtension.iota

/--
info: def ObeliskV6.Bridges.MirrorExtension.mirror : ObeliskV6.Bridges.MirrorExtension.D :=
(ObeliskV6.Cocycles.Z2xZ2.zero, true)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorExtension.mirror

/--
info: def ObeliskV6.Bridges.MirrorExtension.allD : List ObeliskV6.Bridges.MirrorExtension.D :=
List.map (fun (k : ObeliskV6.Cocycles.Z2xZ2.G) => (k, false)) ObeliskV6.Cocycles.Z2xZ2.allG ++
  List.map (fun (k : ObeliskV6.Cocycles.Z2xZ2.G) => (k, true)) ObeliskV6.Cocycles.Z2xZ2.allG
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorExtension.allD

/--
info: 'ObeliskV6.Bridges.MirrorExtension.allD_complete' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorExtension.allD_complete

/--
info: ObeliskV6.Bridges.MirrorExtension.allD_complete (x : ObeliskV6.Bridges.MirrorExtension.D) :
  ObeliskV6.Bridges.MirrorExtension.allD.contains x = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorExtension.allD_complete

/--
info: 'ObeliskV6.Bridges.MirrorExtension.mul_assoc'' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorExtension.mul_assoc'

/--
info: ObeliskV6.Bridges.MirrorExtension.mul_assoc' (x y z : ObeliskV6.Bridges.MirrorExtension.D) :
  ObeliskV6.Bridges.MirrorExtension.mul (ObeliskV6.Bridges.MirrorExtension.mul x y) z =
    ObeliskV6.Bridges.MirrorExtension.mul x (ObeliskV6.Bridges.MirrorExtension.mul y z)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorExtension.mul_assoc'

/--
info: 'ObeliskV6.Bridges.MirrorExtension.mul_one'' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorExtension.mul_one'

/--
info: ObeliskV6.Bridges.MirrorExtension.mul_one' (x : ObeliskV6.Bridges.MirrorExtension.D) :
  ObeliskV6.Bridges.MirrorExtension.mul x ObeliskV6.Bridges.MirrorExtension.one = x
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorExtension.mul_one'

/--
info: 'ObeliskV6.Bridges.MirrorExtension.one_mul'' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorExtension.one_mul'

/--
info: ObeliskV6.Bridges.MirrorExtension.one_mul' (x : ObeliskV6.Bridges.MirrorExtension.D) :
  ObeliskV6.Bridges.MirrorExtension.mul ObeliskV6.Bridges.MirrorExtension.one x = x
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorExtension.one_mul'

/--
info: 'ObeliskV6.Bridges.MirrorExtension.inv_mul' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorExtension.inv_mul

/--
info: ObeliskV6.Bridges.MirrorExtension.inv_mul (x : ObeliskV6.Bridges.MirrorExtension.D) :
  ObeliskV6.Bridges.MirrorExtension.mul (ObeliskV6.Bridges.MirrorExtension.inv x) x =
    ObeliskV6.Bridges.MirrorExtension.one
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorExtension.inv_mul

/--
info: 'ObeliskV6.Bridges.MirrorExtension.mul_inv' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorExtension.mul_inv

/--
info: ObeliskV6.Bridges.MirrorExtension.mul_inv (x : ObeliskV6.Bridges.MirrorExtension.D) :
  ObeliskV6.Bridges.MirrorExtension.mul x (ObeliskV6.Bridges.MirrorExtension.inv x) =
    ObeliskV6.Bridges.MirrorExtension.one
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorExtension.mul_inv

/--
info: 'ObeliskV6.Bridges.MirrorExtension.iota_mul' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorExtension.iota_mul

/--
info: ObeliskV6.Bridges.MirrorExtension.iota_mul (a b : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.MirrorExtension.iota (ObeliskV6.Cocycles.Z2xZ2.add a b) =
    ObeliskV6.Bridges.MirrorExtension.mul (ObeliskV6.Bridges.MirrorExtension.iota a)
      (ObeliskV6.Bridges.MirrorExtension.iota b)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorExtension.iota_mul

/--
info: 'ObeliskV6.Bridges.MirrorExtension.mirror_conj' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorExtension.mirror_conj

/--
info: ObeliskV6.Bridges.MirrorExtension.mirror_conj (k : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.MirrorExtension.mul
      (ObeliskV6.Bridges.MirrorExtension.mul ObeliskV6.Bridges.MirrorExtension.mirror
        (ObeliskV6.Bridges.MirrorExtension.iota k))
      (ObeliskV6.Bridges.MirrorExtension.inv ObeliskV6.Bridges.MirrorExtension.mirror) =
    ObeliskV6.Bridges.MirrorExtension.iota (ObeliskV6.Bridges.MirrorExtension.sw k)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorExtension.mirror_conj

/--
info: 'ObeliskV6.Bridges.MirrorExtension.not_abelian' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorExtension.not_abelian

/--
info: ObeliskV6.Bridges.MirrorExtension.not_abelian :
  ObeliskV6.Bridges.MirrorExtension.mul ObeliskV6.Bridges.MirrorExtension.mirror
      (ObeliskV6.Bridges.MirrorExtension.iota (true, false)) ≠
    ObeliskV6.Bridges.MirrorExtension.mul (ObeliskV6.Bridges.MirrorExtension.iota (true, false))
      ObeliskV6.Bridges.MirrorExtension.mirror
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorExtension.not_abelian

/--
info: def ObeliskV6.Bridges.MirrorExtension.bv : Bool → Int :=
fun (b : Bool) => if b = true then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorExtension.bv

/--
info: def ObeliskV6.Bridges.MirrorExtension.d3 : (ObeliskV6.Bridges.MirrorExtension.D →
    ObeliskV6.Bridges.MirrorExtension.D → Int) →
  ObeliskV6.Bridges.MirrorExtension.D →
    ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Int :=
fun (f : ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Int)
    (a b c : ObeliskV6.Bridges.MirrorExtension.D) =>
  f b c - f (ObeliskV6.Bridges.MirrorExtension.mul a b) c + f a (ObeliskV6.Bridges.MirrorExtension.mul b c) - f a b
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorExtension.d3

/--
info: def ObeliskV6.Bridges.MirrorExtension.d4 : (ObeliskV6.Bridges.MirrorExtension.D →
    ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Int) →
  ObeliskV6.Bridges.MirrorExtension.D →
    ObeliskV6.Bridges.MirrorExtension.D →
      ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Int :=
fun
    (f :
      ObeliskV6.Bridges.MirrorExtension.D →
        ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Int)
    (a b c d : ObeliskV6.Bridges.MirrorExtension.D) =>
  f b c d - f (ObeliskV6.Bridges.MirrorExtension.mul a b) c d + f a (ObeliskV6.Bridges.MirrorExtension.mul b c) d -
      f a b (ObeliskV6.Bridges.MirrorExtension.mul c d) +
    f a b c
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorExtension.d4

/--
info: def ObeliskV6.Bridges.MirrorExtension.d6 : (ObeliskV6.Bridges.MirrorExtension.D →
    ObeliskV6.Bridges.MirrorExtension.D →
      ObeliskV6.Bridges.MirrorExtension.D →
        ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Int) →
  ObeliskV6.Bridges.MirrorExtension.D →
    ObeliskV6.Bridges.MirrorExtension.D →
      ObeliskV6.Bridges.MirrorExtension.D →
        ObeliskV6.Bridges.MirrorExtension.D →
          ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Int :=
fun
    (f :
      ObeliskV6.Bridges.MirrorExtension.D →
        ObeliskV6.Bridges.MirrorExtension.D →
          ObeliskV6.Bridges.MirrorExtension.D →
            ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Int)
    (a b c d e g : ObeliskV6.Bridges.MirrorExtension.D) =>
  f b c d e g - f (ObeliskV6.Bridges.MirrorExtension.mul a b) c d e g +
            f a (ObeliskV6.Bridges.MirrorExtension.mul b c) d e g -
          f a b (ObeliskV6.Bridges.MirrorExtension.mul c d) e g +
        f a b c (ObeliskV6.Bridges.MirrorExtension.mul d e) g -
      f a b c d (ObeliskV6.Bridges.MirrorExtension.mul e g) +
    f a b c d e
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorExtension.d6

/--
info: def ObeliskV6.Bridges.MirrorExtension.w : ObeliskV6.Bridges.MirrorExtension.D →
  ObeliskV6.Bridges.MirrorExtension.D → Int :=
fun (x y : ObeliskV6.Bridges.MirrorExtension.D) =>
  if x.snd = true then
    ObeliskV6.Bridges.MirrorExtension.bv y.fst.fst * ObeliskV6.Bridges.MirrorExtension.bv (y.fst.snd ^^ x.fst.fst)
  else ObeliskV6.Bridges.MirrorExtension.bv x.fst.fst * ObeliskV6.Bridges.MirrorExtension.bv y.fst.snd
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorExtension.w

/--
info: 'ObeliskV6.Bridges.MirrorExtension.w_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorExtension.w_cocycle

/--
info: ObeliskV6.Bridges.MirrorExtension.w_cocycle :
  (ObeliskV6.Bridges.MirrorExtension.allD.all fun (a : ObeliskV6.Bridges.MirrorExtension.D) =>
      ObeliskV6.Bridges.MirrorExtension.allD.all fun (b : ObeliskV6.Bridges.MirrorExtension.D) =>
        ObeliskV6.Bridges.MirrorExtension.allD.all fun (c : ObeliskV6.Bridges.MirrorExtension.D) =>
          ObeliskV6.Bridges.MirrorExtension.d3 ObeliskV6.Bridges.MirrorExtension.w a b c % 2 == 0) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorExtension.w_cocycle

/--
info: 'ObeliskV6.Bridges.MirrorExtension.w_restricts' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorExtension.w_restricts

/--
info: ObeliskV6.Bridges.MirrorExtension.w_restricts (a b : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.MirrorExtension.w (ObeliskV6.Bridges.MirrorExtension.iota a)
      (ObeliskV6.Bridges.MirrorExtension.iota b) =
    ObeliskV6.Bridges.LadderFive.om a b
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorExtension.w_restricts

/--
info: def ObeliskV6.Bridges.MirrorExtension.sq1w : ObeliskV6.Bridges.MirrorExtension.D →
  ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Int :=
fun (a b c : ObeliskV6.Bridges.MirrorExtension.D) =>
  ObeliskV6.Bridges.MirrorExtension.d3 ObeliskV6.Bridges.MirrorExtension.w a b c / 2 % 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorExtension.sq1w

/--
info: 'ObeliskV6.Bridges.MirrorExtension.sq1w_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorExtension.sq1w_cocycle

/--
info: ObeliskV6.Bridges.MirrorExtension.sq1w_cocycle :
  (ObeliskV6.Bridges.MirrorExtension.allD.all fun (a : ObeliskV6.Bridges.MirrorExtension.D) =>
      ObeliskV6.Bridges.MirrorExtension.allD.all fun (b : ObeliskV6.Bridges.MirrorExtension.D) =>
        ObeliskV6.Bridges.MirrorExtension.allD.all fun (c : ObeliskV6.Bridges.MirrorExtension.D) =>
          ObeliskV6.Bridges.MirrorExtension.allD.all fun (d : ObeliskV6.Bridges.MirrorExtension.D) =>
            ObeliskV6.Bridges.MirrorExtension.d4 ObeliskV6.Bridges.MirrorExtension.sq1w a b c d % 2 == 0) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorExtension.sq1w_cocycle

/--
info: 'ObeliskV6.Bridges.MirrorExtension.sq1w_restricts' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorExtension.sq1w_restricts

/--
info: ObeliskV6.Bridges.MirrorExtension.sq1w_restricts (a b c : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.MirrorExtension.sq1w (ObeliskV6.Bridges.MirrorExtension.iota a)
      (ObeliskV6.Bridges.MirrorExtension.iota b) (ObeliskV6.Bridges.MirrorExtension.iota c) =
    ObeliskV6.Bridges.LadderFive.sq1omega a b c
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorExtension.sq1w_restricts

/--
info: def ObeliskV6.Bridges.MirrorExtension.ct : ObeliskV6.Bridges.MirrorExtension.D →
  ObeliskV6.Bridges.MirrorExtension.D →
    ObeliskV6.Bridges.MirrorExtension.D →
      ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Int :=
fun (a b c d e : ObeliskV6.Bridges.MirrorExtension.D) =>
  ObeliskV6.Bridges.MirrorExtension.w a b * ObeliskV6.Bridges.MirrorExtension.sq1w c d e
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorExtension.ct

/--
info: 'ObeliskV6.Bridges.MirrorExtension.leibniz' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorExtension.leibniz

/--
info: ObeliskV6.Bridges.MirrorExtension.leibniz
  (f : ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Int)
  (g :
    ObeliskV6.Bridges.MirrorExtension.D →
      ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Int)
  (a b c d e h : ObeliskV6.Bridges.MirrorExtension.D) :
  ObeliskV6.Bridges.MirrorExtension.d6 (fun (a b c d e : ObeliskV6.Bridges.MirrorExtension.D) => f a b * g c d e) a b c
      d e h =
    ObeliskV6.Bridges.MirrorExtension.d3 f a b c * g d e h + f a b * ObeliskV6.Bridges.MirrorExtension.d4 g c d e h
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorExtension.leibniz

/--
info: 'ObeliskV6.Bridges.MirrorExtension.w_cocycle'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorExtension.w_cocycle'

/--
info: ObeliskV6.Bridges.MirrorExtension.w_cocycle' (a b c : ObeliskV6.Bridges.MirrorExtension.D) :
  ObeliskV6.Bridges.MirrorExtension.d3 ObeliskV6.Bridges.MirrorExtension.w a b c % 2 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorExtension.w_cocycle'

/--
info: 'ObeliskV6.Bridges.MirrorExtension.sq1w_cocycle'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorExtension.sq1w_cocycle'

/--
info: ObeliskV6.Bridges.MirrorExtension.sq1w_cocycle' (a b c d : ObeliskV6.Bridges.MirrorExtension.D) :
  ObeliskV6.Bridges.MirrorExtension.d4 ObeliskV6.Bridges.MirrorExtension.sq1w a b c d % 2 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorExtension.sq1w_cocycle'

/--
info: 'ObeliskV6.Bridges.MirrorExtension.ct_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorExtension.ct_cocycle

/--
info: ObeliskV6.Bridges.MirrorExtension.ct_cocycle (a b c d e h : ObeliskV6.Bridges.MirrorExtension.D) :
  ObeliskV6.Bridges.MirrorExtension.d6 ObeliskV6.Bridges.MirrorExtension.ct a b c d e h % 2 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorExtension.ct_cocycle

/--
info: 'ObeliskV6.Bridges.MirrorExtension.ct_restricts' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorExtension.ct_restricts

/--
info: ObeliskV6.Bridges.MirrorExtension.ct_restricts (a b c d e : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.MirrorExtension.ct (ObeliskV6.Bridges.MirrorExtension.iota a)
      (ObeliskV6.Bridges.MirrorExtension.iota b) (ObeliskV6.Bridges.MirrorExtension.iota c)
      (ObeliskV6.Bridges.MirrorExtension.iota d) (ObeliskV6.Bridges.MirrorExtension.iota e) =
    ObeliskV6.Bridges.LadderFive.c1 a b c d e
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorExtension.ct_restricts

/--
info: def ObeliskV6.Bridges.MirrorExtension.cob5Q : (ObeliskV6.Bridges.MirrorExtension.D →
    ObeliskV6.Bridges.MirrorExtension.D →
      ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat) →
  ObeliskV6.Bridges.MirrorExtension.D →
    ObeliskV6.Bridges.MirrorExtension.D →
      ObeliskV6.Bridges.MirrorExtension.D →
        ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat :=
fun
    (β :
      ObeliskV6.Bridges.MirrorExtension.D →
        ObeliskV6.Bridges.MirrorExtension.D →
          ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat)
    (a b c d e : ObeliskV6.Bridges.MirrorExtension.D) =>
  β b c d e - β (ObeliskV6.Bridges.MirrorExtension.mul a b) c d e +
          β a (ObeliskV6.Bridges.MirrorExtension.mul b c) d e -
        β a b (ObeliskV6.Bridges.MirrorExtension.mul c d) e +
      β a b c (ObeliskV6.Bridges.MirrorExtension.mul d e) -
    β a b c d
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorExtension.cob5Q

/--
info: 'ObeliskV6.Bridges.MirrorExtension.ct_not_coboundary_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorExtension.ct_not_coboundary_Q

/--
info: ObeliskV6.Bridges.MirrorExtension.ct_not_coboundary_Q :
  ¬∃ (β :
      ObeliskV6.Bridges.MirrorExtension.D →
        ObeliskV6.Bridges.MirrorExtension.D →
          ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Rat),
      ∀ (a b c d e : ObeliskV6.Bridges.MirrorExtension.D),
        ∃ (m : Int),
          (↑(ObeliskV6.Bridges.MirrorExtension.ct a b c d e) : Rat) / 2 -
              ObeliskV6.Bridges.MirrorExtension.cob5Q β a b c d e =
            (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorExtension.ct_not_coboundary_Q

/--
info: 'ObeliskV6.Bridges.MirrorExtension.ct_on_boundaries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorExtension.ct_on_boundaries

/--
info: ObeliskV6.Bridges.MirrorExtension.ct_on_boundaries :
  ((ObeliskV6.Bridges.LadderFive.sub (true, false)).all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
        (ObeliskV6.Bridges.LadderFive.sub (true, false)).all fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
          (ObeliskV6.Bridges.LadderFive.sub (true, false)).all fun (c : ObeliskV6.Cocycles.Z2xZ2.G) =>
            (ObeliskV6.Bridges.LadderFive.sub (true, false)).all fun (d : ObeliskV6.Cocycles.Z2xZ2.G) =>
              (ObeliskV6.Bridges.LadderFive.sub (true, false)).all fun (e : ObeliskV6.Cocycles.Z2xZ2.G) =>
                ObeliskV6.Bridges.MirrorExtension.ct (ObeliskV6.Bridges.MirrorExtension.iota a)
                    (ObeliskV6.Bridges.MirrorExtension.iota b) (ObeliskV6.Bridges.MirrorExtension.iota c)
                    (ObeliskV6.Bridges.MirrorExtension.iota d) (ObeliskV6.Bridges.MirrorExtension.iota e) ==
                  0) =
      true ∧
    ((ObeliskV6.Bridges.LadderFive.sub (false, true)).all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
        (ObeliskV6.Bridges.LadderFive.sub (false, true)).all fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
          (ObeliskV6.Bridges.LadderFive.sub (false, true)).all fun (c : ObeliskV6.Cocycles.Z2xZ2.G) =>
            (ObeliskV6.Bridges.LadderFive.sub (false, true)).all fun (d : ObeliskV6.Cocycles.Z2xZ2.G) =>
              (ObeliskV6.Bridges.LadderFive.sub (false, true)).all fun (e : ObeliskV6.Cocycles.Z2xZ2.G) =>
                ObeliskV6.Bridges.MirrorExtension.ct (ObeliskV6.Bridges.MirrorExtension.iota a)
                    (ObeliskV6.Bridges.MirrorExtension.iota b) (ObeliskV6.Bridges.MirrorExtension.iota c)
                    (ObeliskV6.Bridges.MirrorExtension.iota d) (ObeliskV6.Bridges.MirrorExtension.iota e) ==
                  0) =
      true
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorExtension.ct_on_boundaries
