import ObeliskV6.Bridges.LadderFive

/-! # Guard entries for `ObeliskV6.Bridges.LadderFive`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.LadderFive — `ObeliskV6/Bridges/LadderFive.lean` -/

/--
info: def ObeliskV6.Bridges.LadderFive.om : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun (a b : ObeliskV6.Cocycles.Z2xZ2.G) => ObeliskV6.Bridges.SignedWords.omega a b
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderFive.om

/--
info: def ObeliskV6.Bridges.LadderFive.sg : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun (a b : ObeliskV6.Cocycles.Z2xZ2.G) => ObeliskV6.Bridges.SignedWords.sigma a b
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderFive.sg

/--
info: def ObeliskV6.Bridges.LadderFive.d3I : (ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int) →
  ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun (f : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int) (a b c : ObeliskV6.Cocycles.Z2xZ2.G) =>
  f b c - f (ObeliskV6.Cocycles.Z2xZ2.add a b) c + f a (ObeliskV6.Cocycles.Z2xZ2.add b c) - f a b
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderFive.d3I

/--
info: def ObeliskV6.Bridges.LadderFive.sq1omega : ObeliskV6.Cocycles.Z2xZ2.G →
  ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun (a b c : ObeliskV6.Cocycles.Z2xZ2.G) =>
  ObeliskV6.Bridges.LadderFive.d3I ObeliskV6.Bridges.LadderFive.om a b c / 2 % 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderFive.sq1omega

/--
info: def ObeliskV6.Bridges.LadderFive.d4I : (ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int) →
  ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun (f : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int)
    (a b c d : ObeliskV6.Cocycles.Z2xZ2.G) =>
  f b c d - f (ObeliskV6.Cocycles.Z2xZ2.add a b) c d + f a (ObeliskV6.Cocycles.Z2xZ2.add b c) d -
      f a b (ObeliskV6.Cocycles.Z2xZ2.add c d) +
    f a b c
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderFive.d4I

/--
info: 'ObeliskV6.Bridges.LadderFive.sq1omega_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderFive.sq1omega_cocycle

/--
info: ObeliskV6.Bridges.LadderFive.sq1omega_cocycle :
  (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
      ObeliskV6.Cocycles.Z2xZ2.allG.all fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Cocycles.Z2xZ2.allG.all fun (c : ObeliskV6.Cocycles.Z2xZ2.G) =>
          ObeliskV6.Cocycles.Z2xZ2.allG.all fun (d : ObeliskV6.Cocycles.Z2xZ2.G) =>
            ObeliskV6.Bridges.LadderFive.d4I ObeliskV6.Bridges.LadderFive.sq1omega a b c d % 2 == 0) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderFive.sq1omega_cocycle

/--
info: def ObeliskV6.Bridges.LadderFive.c1 : ObeliskV6.Cocycles.Z2xZ2.G →
  ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun (a b c d e : ObeliskV6.Cocycles.Z2xZ2.G) =>
  ObeliskV6.Bridges.LadderFive.om a b * ObeliskV6.Bridges.LadderFive.sq1omega c d e
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderFive.c1

/--
info: def ObeliskV6.Bridges.LadderFive.c2 : ObeliskV6.Cocycles.Z2xZ2.G →
  ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun (a b c d e : ObeliskV6.Cocycles.Z2xZ2.G) =>
  ObeliskV6.Bridges.LadderFive.sg a b * ObeliskV6.Bridges.LadderFive.sq1omega c d e
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderFive.c2

/--
info: def ObeliskV6.Bridges.LadderFive.d6 : (ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G →
      ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int) →
  ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G →
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun
    (f :
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G →
          ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int)
    (a b c d e g : ObeliskV6.Cocycles.Z2xZ2.G) =>
  f b c d e g - f (ObeliskV6.Cocycles.Z2xZ2.add a b) c d e g + f a (ObeliskV6.Cocycles.Z2xZ2.add b c) d e g -
          f a b (ObeliskV6.Cocycles.Z2xZ2.add c d) e g +
        f a b c (ObeliskV6.Cocycles.Z2xZ2.add d e) g -
      f a b c d (ObeliskV6.Cocycles.Z2xZ2.add e g) +
    f a b c d e
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderFive.d6

/--
info: 'ObeliskV6.Bridges.LadderFive.c1_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderFive.c1_cocycle

/--
info: ObeliskV6.Bridges.LadderFive.c1_cocycle :
  (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
      ObeliskV6.Cocycles.Z2xZ2.allG.all fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Cocycles.Z2xZ2.allG.all fun (c : ObeliskV6.Cocycles.Z2xZ2.G) =>
          ObeliskV6.Cocycles.Z2xZ2.allG.all fun (d : ObeliskV6.Cocycles.Z2xZ2.G) =>
            ObeliskV6.Cocycles.Z2xZ2.allG.all fun (e : ObeliskV6.Cocycles.Z2xZ2.G) =>
              ObeliskV6.Cocycles.Z2xZ2.allG.all fun (g : ObeliskV6.Cocycles.Z2xZ2.G) =>
                ObeliskV6.Bridges.LadderFive.d6 ObeliskV6.Bridges.LadderFive.c1 a b c d e g % 2 == 0) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderFive.c1_cocycle

/--
info: 'ObeliskV6.Bridges.LadderFive.c2_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderFive.c2_cocycle

/--
info: ObeliskV6.Bridges.LadderFive.c2_cocycle :
  (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
      ObeliskV6.Cocycles.Z2xZ2.allG.all fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Cocycles.Z2xZ2.allG.all fun (c : ObeliskV6.Cocycles.Z2xZ2.G) =>
          ObeliskV6.Cocycles.Z2xZ2.allG.all fun (d : ObeliskV6.Cocycles.Z2xZ2.G) =>
            ObeliskV6.Cocycles.Z2xZ2.allG.all fun (e : ObeliskV6.Cocycles.Z2xZ2.G) =>
              ObeliskV6.Cocycles.Z2xZ2.allG.all fun (g : ObeliskV6.Cocycles.Z2xZ2.G) =>
                ObeliskV6.Bridges.LadderFive.d6 ObeliskV6.Bridges.LadderFive.c2 a b c d e g % 2 == 0) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderFive.c2_cocycle

/--
info: def ObeliskV6.Bridges.LadderFive.sub : ObeliskV6.Cocycles.Z2xZ2.G → List ObeliskV6.Cocycles.Z2xZ2.G :=
fun (u : ObeliskV6.Cocycles.Z2xZ2.G) => [ObeliskV6.Cocycles.Z2xZ2.zero, u]
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderFive.sub

/--
info: def ObeliskV6.Bridges.LadderFive.vanishesOn : (ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G →
      ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int) →
  ObeliskV6.Cocycles.Z2xZ2.G → Bool :=
fun
    (f :
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G →
          ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int)
    (u : ObeliskV6.Cocycles.Z2xZ2.G) =>
  (ObeliskV6.Bridges.LadderFive.sub u).all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
    (ObeliskV6.Bridges.LadderFive.sub u).all fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
      (ObeliskV6.Bridges.LadderFive.sub u).all fun (c : ObeliskV6.Cocycles.Z2xZ2.G) =>
        (ObeliskV6.Bridges.LadderFive.sub u).all fun (d : ObeliskV6.Cocycles.Z2xZ2.G) =>
          (ObeliskV6.Bridges.LadderFive.sub u).all fun (e : ObeliskV6.Cocycles.Z2xZ2.G) => f a b c d e == 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderFive.vanishesOn

/--
info: 'ObeliskV6.Bridges.LadderFive.c1_restrictions_vanish' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderFive.c1_restrictions_vanish

/--
info: ObeliskV6.Bridges.LadderFive.c1_restrictions_vanish :
  ObeliskV6.Bridges.LadderFive.vanishesOn ObeliskV6.Bridges.LadderFive.c1 (true, false) = true ∧
    ObeliskV6.Bridges.LadderFive.vanishesOn ObeliskV6.Bridges.LadderFive.c1 (false, true) = true ∧
      ObeliskV6.Bridges.LadderFive.vanishesOn ObeliskV6.Bridges.LadderFive.c1 (true, true) = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderFive.c1_restrictions_vanish

/--
info: 'ObeliskV6.Bridges.LadderFive.c2_restrictions_vanish' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderFive.c2_restrictions_vanish

/--
info: ObeliskV6.Bridges.LadderFive.c2_restrictions_vanish :
  ObeliskV6.Bridges.LadderFive.vanishesOn ObeliskV6.Bridges.LadderFive.c2 (true, false) = true ∧
    ObeliskV6.Bridges.LadderFive.vanishesOn ObeliskV6.Bridges.LadderFive.c2 (false, true) = true ∧
      ObeliskV6.Bridges.LadderFive.vanishesOn ObeliskV6.Bridges.LadderFive.c2 (true, true) = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderFive.c2_restrictions_vanish

/--
info: def ObeliskV6.Bridges.LadderFive.cob5Q : (ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat) →
  ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G →
      ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat :=
fun
    (β :
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat)
    (a b c d e : ObeliskV6.Cocycles.Z2xZ2.G) =>
  β b c d e - β (ObeliskV6.Cocycles.Z2xZ2.add a b) c d e + β a (ObeliskV6.Cocycles.Z2xZ2.add b c) d e -
        β a b (ObeliskV6.Cocycles.Z2xZ2.add c d) e +
      β a b c (ObeliskV6.Cocycles.Z2xZ2.add d e) -
    β a b c d
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderFive.cob5Q

/--
info: def ObeliskV6.Bridges.LadderFive.b2num : ObeliskV6.Cocycles.Z2xZ2.G →
  ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun (a b c d : ObeliskV6.Cocycles.Z2xZ2.G) => ObeliskV6.Bridges.LadderFive.sg a b * ObeliskV6.Bridges.LadderFive.om c d
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderFive.b2num

/--
info: def ObeliskV6.Bridges.LadderFive.cob5I : (ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int) →
  ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G →
      ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun
    (f :
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int)
    (a b c d e : ObeliskV6.Cocycles.Z2xZ2.G) =>
  f b c d e - f (ObeliskV6.Cocycles.Z2xZ2.add a b) c d e + f a (ObeliskV6.Cocycles.Z2xZ2.add b c) d e -
        f a b (ObeliskV6.Cocycles.Z2xZ2.add c d) e +
      f a b c (ObeliskV6.Cocycles.Z2xZ2.add d e) -
    f a b c d
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderFive.cob5I

/--
info: 'ObeliskV6.Bridges.LadderFive.c2_trivial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderFive.c2_trivial

/--
info: ObeliskV6.Bridges.LadderFive.c2_trivial :
  (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
      ObeliskV6.Cocycles.Z2xZ2.allG.all fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Cocycles.Z2xZ2.allG.all fun (c : ObeliskV6.Cocycles.Z2xZ2.G) =>
          ObeliskV6.Cocycles.Z2xZ2.allG.all fun (d : ObeliskV6.Cocycles.Z2xZ2.G) =>
            ObeliskV6.Cocycles.Z2xZ2.allG.all fun (e : ObeliskV6.Cocycles.Z2xZ2.G) =>
              (2 * ObeliskV6.Bridges.LadderFive.c2 a b c d e -
                    ObeliskV6.Bridges.LadderFive.cob5I ObeliskV6.Bridges.LadderFive.b2num a b c d e) %
                  4 ==
                0) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderFive.c2_trivial

/--
info: 'ObeliskV6.Bridges.LadderFive.c1_not_coboundary_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderFive.c1_not_coboundary_Q

/--
info: ObeliskV6.Bridges.LadderFive.c1_not_coboundary_Q :
  ¬∃ (β :
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat),
      ∀ (a b c d e : ObeliskV6.Cocycles.Z2xZ2.G),
        ∃ (m : Int),
          (↑(ObeliskV6.Bridges.LadderFive.c1 a b c d e) : Rat) / 2 - ObeliskV6.Bridges.LadderFive.cob5Q β a b c d e =
            (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderFive.c1_not_coboundary_Q

/--
info: def ObeliskV6.Bridges.LadderFive.word : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Bridges.Ladder.M2 :=
fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
  ObeliskV6.Bridges.Ladder.mul
    (if a.fst = true then { a := 0, b := 1, c := 1, d := 0 } else ObeliskV6.Bridges.Ladder.one2)
    (if a.snd = true then { a := 1, b := 0, c := 0, d := -1 } else ObeliskV6.Bridges.Ladder.one2)
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderFive.word

/--
info: def ObeliskV6.Bridges.LadderFive.cart : ObeliskV6.Cocycles.Z2xZ2.G →
  ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun (a b c : ObeliskV6.Cocycles.Z2xZ2.G) =>
  ObeliskV6.Bridges.Ladder.tr
    (ObeliskV6.Bridges.Ladder.mul (ObeliskV6.Bridges.LadderFive.word a)
      (ObeliskV6.Bridges.Ladder.br (ObeliskV6.Bridges.LadderFive.word b) (ObeliskV6.Bridges.LadderFive.word c)))
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderFive.cart

/--
info: def ObeliskV6.Bridges.LadderFive.comm : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun (a b : ObeliskV6.Cocycles.Z2xZ2.G) =>
  (ObeliskV6.Bridges.LadderFive.om a b + ObeliskV6.Bridges.LadderFive.om b a) % 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderFive.comm

/--
info: 'ObeliskV6.Bridges.LadderFive.cartan_support' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderFive.cartan_support

/--
info: ObeliskV6.Bridges.LadderFive.cartan_support :
  (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
      ObeliskV6.Cocycles.Z2xZ2.allG.all fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Cocycles.Z2xZ2.allG.all fun (c : ObeliskV6.Cocycles.Z2xZ2.G) =>
          (ObeliskV6.Bridges.LadderFive.cart a b c).natAbs ==
            4 *
              (ObeliskV6.Bridges.LadderFive.comm a b * ObeliskV6.Bridges.LadderFive.comm b c *
                  ObeliskV6.Bridges.LadderFive.comm c a).natAbs) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderFive.cartan_support

/--
info: 'ObeliskV6.Bridges.LadderFive.cartan_not_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderFive.cartan_not_cocycle

/--
info: ObeliskV6.Bridges.LadderFive.cartan_not_cocycle :
  (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Cocycles.Z2xZ2.allG.all fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
          ObeliskV6.Cocycles.Z2xZ2.allG.all fun (c : ObeliskV6.Cocycles.Z2xZ2.G) =>
            ObeliskV6.Bridges.LadderFive.cart a b c % 4 == 0) =
      true ∧
    (ObeliskV6.Cocycles.Z2xZ2.allG.any fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Cocycles.Z2xZ2.allG.any fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
          ObeliskV6.Cocycles.Z2xZ2.allG.any fun (c : ObeliskV6.Cocycles.Z2xZ2.G) =>
            ObeliskV6.Cocycles.Z2xZ2.allG.any fun (d : ObeliskV6.Cocycles.Z2xZ2.G) =>
              ObeliskV6.Bridges.LadderFive.d4I ObeliskV6.Bridges.LadderFive.cart a b c d % 8 != 0) =
      true
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderFive.cartan_not_cocycle
