import ObeliskV6.Bridges.MirrorTwoCategory

/-! # Guard entries for `ObeliskV6.Bridges.MirrorTwoCategory`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.MirrorTwoCategory — `core/ObeliskV6/Bridges/MirrorTwoCategory.lean` -/

/--
info: def ObeliskV6.Bridges.MirrorTwoCategory.piMove : ObeliskV6.Cocycles.Z2xZ2.G →
  ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun (a b c d : ObeliskV6.Cocycles.Z2xZ2.G) =>
  ObeliskV6.Cocycles.Z2xZ2.pi (ObeliskV6.Bridges.MirrorExtension.sw a) (ObeliskV6.Bridges.MirrorExtension.sw b)
      (ObeliskV6.Bridges.MirrorExtension.sw c) (ObeliskV6.Bridges.MirrorExtension.sw d) -
    ObeliskV6.Cocycles.Z2xZ2.pi a b c d
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorTwoCategory.piMove

/--
info: def ObeliskV6.Bridges.MirrorTwoCategory.piS : ObeliskV6.Cocycles.Z2xZ2.G →
  ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun (a b c d : ObeliskV6.Cocycles.Z2xZ2.G) =>
  ObeliskV6.Cocycles.Z2xZ2.pi a b c d +
    ObeliskV6.Cocycles.Z2xZ2.pi (ObeliskV6.Bridges.MirrorExtension.sw a) (ObeliskV6.Bridges.MirrorExtension.sw b)
      (ObeliskV6.Bridges.MirrorExtension.sw c) (ObeliskV6.Bridges.MirrorExtension.sw d)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorTwoCategory.piS

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.piS_swap' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.piS_swap

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.piS_swap (a b c d : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.MirrorTwoCategory.piS (ObeliskV6.Bridges.MirrorExtension.sw a)
      (ObeliskV6.Bridges.MirrorExtension.sw b) (ObeliskV6.Bridges.MirrorExtension.sw c)
      (ObeliskV6.Bridges.MirrorExtension.sw d) =
    ObeliskV6.Bridges.MirrorTwoCategory.piS a b c d
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.piS_swap

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.detector' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.detector

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.detector
  (f :
    ObeliskV6.Cocycles.Z2xZ2.G →
      ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int)
  (hβ :
    ∃ (β : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat),
      ∀ (a b c d : ObeliskV6.Cocycles.Z2xZ2.G),
        ∃ (m : Int), (↑(f a b c d) : Rat) / 2 - ObeliskV6.Cocycles.Z2xZ2.cobQ β a b c d = (↑m : Rat)) :
  ObeliskV6.Cocycles.Z2xZ2.J f ObeliskV6.Bridges.MirrorTwoCategory.X✝ ObeliskV6.Bridges.MirrorTwoCategory.Z✝ % 2 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.detector

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.J_piMove' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.J_piMove

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.J_piMove :
  ObeliskV6.Cocycles.Z2xZ2.J ObeliskV6.Bridges.MirrorTwoCategory.piMove ObeliskV6.Bridges.MirrorTwoCategory.X✝
      ObeliskV6.Bridges.MirrorTwoCategory.Z✝ =
    -1
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.J_piMove

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.J_piS' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.J_piS

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.J_piS :
  ObeliskV6.Cocycles.Z2xZ2.J ObeliskV6.Bridges.MirrorTwoCategory.piS ObeliskV6.Bridges.MirrorTwoCategory.X✝
      ObeliskV6.Bridges.MirrorTwoCategory.Z✝ =
    1
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.J_piS

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.mirror_moves_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.mirror_moves_pi

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.mirror_moves_pi :
  ¬∃ (β : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat),
      ∀ (a b c d : ObeliskV6.Cocycles.Z2xZ2.G),
        ∃ (m : Int),
          (↑(ObeliskV6.Bridges.MirrorTwoCategory.piMove a b c d) : Rat) / 2 - ObeliskV6.Cocycles.Z2xZ2.cobQ β a b c d =
            (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.mirror_moves_pi

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.piS_not_coboundary_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.piS_not_coboundary_Q

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.piS_not_coboundary_Q :
  ¬∃ (β : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat),
      ∀ (a b c d : ObeliskV6.Cocycles.Z2xZ2.G),
        ∃ (m : Int),
          (↑(ObeliskV6.Bridges.MirrorTwoCategory.piS a b c d) : Rat) / 2 - ObeliskV6.Cocycles.Z2xZ2.cobQ β a b c d =
            (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.piS_not_coboundary_Q

/--
info: def ObeliskV6.Bridges.MirrorTwoCategory.x : ObeliskV6.Bridges.MirrorExtension.D → Int :=
fun (y : ObeliskV6.Bridges.MirrorExtension.D) => ObeliskV6.Bridges.MirrorExtension.bv (y.fst.fst ^^ y.fst.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorTwoCategory.x

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.x_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.x_hom

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.x_hom :
  (ObeliskV6.Bridges.MirrorExtension.allD.all fun (c : ObeliskV6.Bridges.MirrorExtension.D) =>
      ObeliskV6.Bridges.MirrorExtension.allD.all fun (d : ObeliskV6.Bridges.MirrorExtension.D) =>
        (ObeliskV6.Bridges.MirrorTwoCategory.x d -
                ObeliskV6.Bridges.MirrorTwoCategory.x (ObeliskV6.Bridges.MirrorExtension.mul c d) +
              ObeliskV6.Bridges.MirrorTwoCategory.x c) %
            2 ==
          0) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.x_hom

/--
info: def ObeliskV6.Bridges.MirrorTwoCategory.d5 : (ObeliskV6.Bridges.MirrorExtension.D →
    ObeliskV6.Bridges.MirrorExtension.D →
      ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Int) →
  ObeliskV6.Bridges.MirrorExtension.D →
    ObeliskV6.Bridges.MirrorExtension.D →
      ObeliskV6.Bridges.MirrorExtension.D →
        ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Int :=
fun
    (f :
      ObeliskV6.Bridges.MirrorExtension.D →
        ObeliskV6.Bridges.MirrorExtension.D →
          ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Int)
    (a b c d e : ObeliskV6.Bridges.MirrorExtension.D) =>
  f b c d e - f (ObeliskV6.Bridges.MirrorExtension.mul a b) c d e +
          f a (ObeliskV6.Bridges.MirrorExtension.mul b c) d e -
        f a b (ObeliskV6.Bridges.MirrorExtension.mul c d) e +
      f a b c (ObeliskV6.Bridges.MirrorExtension.mul d e) -
    f a b c d
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorTwoCategory.d5

/--
info: def ObeliskV6.Bridges.MirrorTwoCategory.xx : ObeliskV6.Bridges.MirrorExtension.D →
  ObeliskV6.Bridges.MirrorExtension.D → Int :=
fun (c d : ObeliskV6.Bridges.MirrorExtension.D) =>
  ObeliskV6.Bridges.MirrorTwoCategory.x c * ObeliskV6.Bridges.MirrorTwoCategory.x d
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorTwoCategory.xx

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.xx_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.xx_cocycle

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.xx_cocycle :
  (ObeliskV6.Bridges.MirrorExtension.allD.all fun (a : ObeliskV6.Bridges.MirrorExtension.D) =>
      ObeliskV6.Bridges.MirrorExtension.allD.all fun (b : ObeliskV6.Bridges.MirrorExtension.D) =>
        ObeliskV6.Bridges.MirrorExtension.allD.all fun (c : ObeliskV6.Bridges.MirrorExtension.D) =>
          ObeliskV6.Bridges.MirrorExtension.d3 ObeliskV6.Bridges.MirrorTwoCategory.xx a b c % 2 == 0) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.xx_cocycle

/--
info: def ObeliskV6.Bridges.MirrorTwoCategory.pt : ObeliskV6.Bridges.MirrorExtension.D →
  ObeliskV6.Bridges.MirrorExtension.D →
    ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Int :=
fun (a b c d : ObeliskV6.Bridges.MirrorExtension.D) =>
  ObeliskV6.Bridges.MirrorExtension.w a b * ObeliskV6.Bridges.MirrorTwoCategory.xx c d
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorTwoCategory.pt

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.leibniz22' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.leibniz22

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.leibniz22
  (f u : ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D → Int)
  (a b c d e : ObeliskV6.Bridges.MirrorExtension.D) :
  ObeliskV6.Bridges.MirrorTwoCategory.d5 (fun (a b c d : ObeliskV6.Bridges.MirrorExtension.D) => f a b * u c d) a b c d
      e =
    ObeliskV6.Bridges.MirrorExtension.d3 f a b c * u d e + f a b * ObeliskV6.Bridges.MirrorExtension.d3 u c d e
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.leibniz22

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.xx_cocycle'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.xx_cocycle'

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.xx_cocycle' (a b c : ObeliskV6.Bridges.MirrorExtension.D) :
  ObeliskV6.Bridges.MirrorExtension.d3 ObeliskV6.Bridges.MirrorTwoCategory.xx a b c % 2 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.xx_cocycle'

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.pt_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.pt_cocycle

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.pt_cocycle (a b c d e : ObeliskV6.Bridges.MirrorExtension.D) :
  ObeliskV6.Bridges.MirrorTwoCategory.d5 ObeliskV6.Bridges.MirrorTwoCategory.pt a b c d e % 2 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.pt_cocycle

/--
info: def ObeliskV6.Bridges.MirrorTwoCategory.BsSupport : List
  (ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G) :=
[((true, false), (false, true), true, true), ((true, false), (true, true), true, true),
  ((true, true), (false, true), true, true), ((true, true), (true, false), true, false),
  ((true, true), (true, false), true, true), ((true, true), (true, true), true, false)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorTwoCategory.BsSupport

/--
info: def ObeliskV6.Bridges.MirrorTwoCategory.Bs : ObeliskV6.Cocycles.Z2xZ2.G →
  ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun (a b c : ObeliskV6.Cocycles.Z2xZ2.G) =>
  if ObeliskV6.Bridges.MirrorTwoCategory.BsSupport.contains (a, b, c) = true then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorTwoCategory.Bs

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.pt_restricts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.pt_restricts

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.pt_restricts :
  (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
      ObeliskV6.Cocycles.Z2xZ2.allG.all fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Cocycles.Z2xZ2.allG.all fun (c : ObeliskV6.Cocycles.Z2xZ2.G) =>
          ObeliskV6.Cocycles.Z2xZ2.allG.all fun (d : ObeliskV6.Cocycles.Z2xZ2.G) =>
            (ObeliskV6.Bridges.MirrorTwoCategory.pt (ObeliskV6.Bridges.MirrorExtension.iota a)
                      (ObeliskV6.Bridges.MirrorExtension.iota b) (ObeliskV6.Bridges.MirrorExtension.iota c)
                      (ObeliskV6.Bridges.MirrorExtension.iota d) -
                    ObeliskV6.Bridges.MirrorTwoCategory.piS a b c d -
                  ObeliskV6.Cocycles.Z2xZ2.cob ObeliskV6.Bridges.MirrorTwoCategory.Bs a b c d) %
                2 ==
              0) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.pt_restricts

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.pt_restricts'' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.pt_restricts'

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.pt_restricts' (a b c d : ObeliskV6.Cocycles.Z2xZ2.G) :
  (ObeliskV6.Bridges.MirrorTwoCategory.pt (ObeliskV6.Bridges.MirrorExtension.iota a)
            (ObeliskV6.Bridges.MirrorExtension.iota b) (ObeliskV6.Bridges.MirrorExtension.iota c)
            (ObeliskV6.Bridges.MirrorExtension.iota d) -
          ObeliskV6.Bridges.MirrorTwoCategory.piS a b c d -
        ObeliskV6.Cocycles.Z2xZ2.cob ObeliskV6.Bridges.MirrorTwoCategory.Bs a b c d) %
      2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.pt_restricts'

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.piS_extends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.piS_extends

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.piS_extends (a b c d : ObeliskV6.Cocycles.Z2xZ2.G) :
  ∃ (m : Int),
    (↑(ObeliskV6.Bridges.MirrorTwoCategory.pt (ObeliskV6.Bridges.MirrorExtension.iota a)
                  (ObeliskV6.Bridges.MirrorExtension.iota b) (ObeliskV6.Bridges.MirrorExtension.iota c)
                  (ObeliskV6.Bridges.MirrorExtension.iota d)) :
              Rat) /
            2 -
          (↑(ObeliskV6.Bridges.MirrorTwoCategory.piS a b c d) : Rat) / 2 -
        ObeliskV6.Cocycles.Z2xZ2.cobQ
          (fun (a b c : ObeliskV6.Cocycles.Z2xZ2.G) => (↑(ObeliskV6.Bridges.MirrorTwoCategory.Bs a b c) : Rat) / 2) a b
          c d =
      (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.piS_extends

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.pt_on_X' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.pt_on_X

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.pt_on_X :
  ([ObeliskV6.Bridges.MirrorExtension.one,
            ObeliskV6.Bridges.MirrorExtension.iota ObeliskV6.Bridges.MirrorTwoCategory.X✝].all
        fun (a : ObeliskV6.Bridges.MirrorExtension.D) =>
        [ObeliskV6.Bridges.MirrorExtension.one,
              ObeliskV6.Bridges.MirrorExtension.iota ObeliskV6.Bridges.MirrorTwoCategory.X✝].all
          fun (b : ObeliskV6.Bridges.MirrorExtension.D) =>
          [ObeliskV6.Bridges.MirrorExtension.one,
                ObeliskV6.Bridges.MirrorExtension.iota ObeliskV6.Bridges.MirrorTwoCategory.X✝].all
            fun (c : ObeliskV6.Bridges.MirrorExtension.D) =>
            [ObeliskV6.Bridges.MirrorExtension.one,
                  ObeliskV6.Bridges.MirrorExtension.iota ObeliskV6.Bridges.MirrorTwoCategory.X✝].all
              fun (d : ObeliskV6.Bridges.MirrorExtension.D) => ObeliskV6.Bridges.MirrorTwoCategory.pt a b c d == 0) =
      true ∧
    ([ObeliskV6.Bridges.MirrorExtension.one,
            ObeliskV6.Bridges.MirrorExtension.iota ObeliskV6.Bridges.MirrorTwoCategory.Z✝].all
        fun (a : ObeliskV6.Bridges.MirrorExtension.D) =>
        [ObeliskV6.Bridges.MirrorExtension.one,
              ObeliskV6.Bridges.MirrorExtension.iota ObeliskV6.Bridges.MirrorTwoCategory.Z✝].all
          fun (b : ObeliskV6.Bridges.MirrorExtension.D) =>
          [ObeliskV6.Bridges.MirrorExtension.one,
                ObeliskV6.Bridges.MirrorExtension.iota ObeliskV6.Bridges.MirrorTwoCategory.Z✝].all
            fun (c : ObeliskV6.Bridges.MirrorExtension.D) =>
            [ObeliskV6.Bridges.MirrorExtension.one,
                  ObeliskV6.Bridges.MirrorExtension.iota ObeliskV6.Bridges.MirrorTwoCategory.Z✝].all
              fun (d : ObeliskV6.Bridges.MirrorExtension.D) => ObeliskV6.Bridges.MirrorTwoCategory.pt a b c d == 0) =
      true
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.pt_on_X

/--
info: def ObeliskV6.Bridges.MirrorTwoCategory.conj : ObeliskV6.Bridges.MirrorExtension.D →
  ObeliskV6.Bridges.MirrorExtension.D → ObeliskV6.Bridges.MirrorExtension.D :=
fun (g y : ObeliskV6.Bridges.MirrorExtension.D) =>
  ObeliskV6.Bridges.MirrorExtension.mul (ObeliskV6.Bridges.MirrorExtension.mul g y)
    (ObeliskV6.Bridges.MirrorExtension.inv g)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorTwoCategory.conj

/--
info: def ObeliskV6.Bridges.MirrorTwoCategory.Hset : List ObeliskV6.Bridges.MirrorExtension.D :=
[ObeliskV6.Bridges.MirrorExtension.one, ObeliskV6.Bridges.MirrorExtension.iota ObeliskV6.Bridges.MirrorTwoCategory.X✝]
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorTwoCategory.Hset

/--
info: def ObeliskV6.Bridges.MirrorTwoCategory.odd : List ObeliskV6.Bridges.MirrorExtension.D :=
List.filter (fun (g : ObeliskV6.Bridges.MirrorExtension.D) => g.snd) ObeliskV6.Bridges.MirrorExtension.allD
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorTwoCategory.odd

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.conj_odd' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.conj_odd

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.conj_odd :
  (ObeliskV6.Bridges.MirrorTwoCategory.odd.all fun (g : ObeliskV6.Bridges.MirrorExtension.D) =>
      ObeliskV6.Bridges.MirrorTwoCategory.conj g
          (ObeliskV6.Bridges.MirrorExtension.iota ObeliskV6.Bridges.MirrorTwoCategory.X✝) ==
        ObeliskV6.Bridges.MirrorExtension.iota ObeliskV6.Bridges.MirrorTwoCategory.Z✝) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.conj_odd

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.conj_H' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.conj_H

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.conj_H :
  (ObeliskV6.Bridges.MirrorTwoCategory.odd.all fun (g : ObeliskV6.Bridges.MirrorExtension.D) =>
      List.map (ObeliskV6.Bridges.MirrorTwoCategory.conj g) ObeliskV6.Bridges.MirrorTwoCategory.Hset ==
        [ObeliskV6.Bridges.MirrorExtension.one,
          ObeliskV6.Bridges.MirrorExtension.iota ObeliskV6.Bridges.MirrorTwoCategory.Z✝]) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.conj_H

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.one_double_coset' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.one_double_coset

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.one_double_coset :
  (ObeliskV6.Bridges.MirrorTwoCategory.odd.all fun (g : ObeliskV6.Bridges.MirrorExtension.D) =>
      ObeliskV6.Bridges.MirrorTwoCategory.odd.all fun (g' : ObeliskV6.Bridges.MirrorExtension.D) =>
        ObeliskV6.Bridges.MirrorTwoCategory.Hset.any fun (h1 : ObeliskV6.Bridges.MirrorExtension.D) =>
          ObeliskV6.Bridges.MirrorTwoCategory.Hset.any fun (h2 : ObeliskV6.Bridges.MirrorExtension.D) =>
            ObeliskV6.Bridges.MirrorExtension.mul (ObeliskV6.Bridges.MirrorExtension.mul h1 g) h2 == g') =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.one_double_coset

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.exact_factorization' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.exact_factorization

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.exact_factorization :
  List.filter
        (fun (h : ObeliskV6.Bridges.MirrorExtension.D) =>
          [ObeliskV6.Bridges.MirrorExtension.one,
                ObeliskV6.Bridges.MirrorExtension.iota ObeliskV6.Bridges.MirrorTwoCategory.Z✝].contains
            h)
        ObeliskV6.Bridges.MirrorTwoCategory.Hset =
      [ObeliskV6.Bridges.MirrorExtension.one] ∧
    (List.flatMap
              (fun (h : ObeliskV6.Bridges.MirrorExtension.D) =>
                List.map (fun (f : ObeliskV6.Bridges.MirrorExtension.D) => ObeliskV6.Bridges.MirrorExtension.mul h f)
                  [ObeliskV6.Bridges.MirrorExtension.one,
                    ObeliskV6.Bridges.MirrorExtension.iota ObeliskV6.Bridges.MirrorTwoCategory.Z✝])
              ObeliskV6.Bridges.MirrorTwoCategory.Hset).eraseDups.length =
        4 ∧
      ((List.flatMap
              (fun (h : ObeliskV6.Bridges.MirrorExtension.D) =>
                List.map (fun (f : ObeliskV6.Bridges.MirrorExtension.D) => ObeliskV6.Bridges.MirrorExtension.mul h f)
                  [ObeliskV6.Bridges.MirrorExtension.one,
                    ObeliskV6.Bridges.MirrorExtension.iota ObeliskV6.Bridges.MirrorTwoCategory.Z✝])
              ObeliskV6.Bridges.MirrorTwoCategory.Hset).all
          fun (y : ObeliskV6.Bridges.MirrorExtension.D) => !y.snd) =
        true
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.exact_factorization

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.closure_is_K' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.closure_is_K

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.closure_is_K :
  (ObeliskV6.Bridges.MirrorExtension.allD.any fun (g : ObeliskV6.Bridges.MirrorExtension.D) =>
        !ObeliskV6.Bridges.MirrorTwoCategory.Hset.contains
            (ObeliskV6.Bridges.MirrorTwoCategory.conj g
              (ObeliskV6.Bridges.MirrorExtension.iota ObeliskV6.Bridges.MirrorTwoCategory.X✝))) =
      true ∧
    (ObeliskV6.Bridges.MirrorExtension.allD.all fun (g : ObeliskV6.Bridges.MirrorExtension.D) =>
          ObeliskV6.Cocycles.Z2xZ2.allG.all fun (k : ObeliskV6.Cocycles.Z2xZ2.G) =>
            (ObeliskV6.Bridges.MirrorTwoCategory.conj g (ObeliskV6.Bridges.MirrorExtension.iota k)).snd == false) =
        true ∧
      (List.map
                (fun (g : ObeliskV6.Bridges.MirrorExtension.D) =>
                  ObeliskV6.Bridges.MirrorTwoCategory.conj g
                    (ObeliskV6.Bridges.MirrorExtension.iota ObeliskV6.Bridges.MirrorTwoCategory.X✝))
                ObeliskV6.Bridges.MirrorExtension.allD).contains
            (ObeliskV6.Bridges.MirrorExtension.iota ObeliskV6.Bridges.MirrorTwoCategory.Z✝) =
          true ∧
        ObeliskV6.Bridges.MirrorExtension.mul
            (ObeliskV6.Bridges.MirrorExtension.iota ObeliskV6.Bridges.MirrorTwoCategory.X✝)
            (ObeliskV6.Bridges.MirrorExtension.iota ObeliskV6.Bridges.MirrorTwoCategory.Z✝) =
          ObeliskV6.Bridges.MirrorExtension.iota (true, true)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.closure_is_K

/--
info: def ObeliskV6.Bridges.MirrorTwoCategory.tyData : Bool :=
((ObeliskV6.Bridges.MirrorTwoCategory.odd.all fun (g : ObeliskV6.Bridges.MirrorExtension.D) =>
        ObeliskV6.Bridges.MirrorTwoCategory.conj g
            (ObeliskV6.Bridges.MirrorExtension.iota ObeliskV6.Bridges.MirrorTwoCategory.X✝) ==
          ObeliskV6.Bridges.MirrorExtension.iota ObeliskV6.Bridges.MirrorTwoCategory.Z✝) &&
      ObeliskV6.Bridges.MirrorTwoCategory.odd.all fun (g : ObeliskV6.Bridges.MirrorExtension.D) =>
        ObeliskV6.Bridges.MirrorTwoCategory.odd.all fun (g' : ObeliskV6.Bridges.MirrorExtension.D) =>
          ObeliskV6.Bridges.MirrorTwoCategory.Hset.any fun (h1 : ObeliskV6.Bridges.MirrorExtension.D) =>
            ObeliskV6.Bridges.MirrorTwoCategory.Hset.any fun (h2 : ObeliskV6.Bridges.MirrorExtension.D) =>
              ObeliskV6.Bridges.MirrorExtension.mul (ObeliskV6.Bridges.MirrorExtension.mul h1 g) h2 == g') &&
    List.filter
        (fun (h : ObeliskV6.Bridges.MirrorExtension.D) =>
          [ObeliskV6.Bridges.MirrorExtension.one,
                ObeliskV6.Bridges.MirrorExtension.iota ObeliskV6.Bridges.MirrorTwoCategory.Z✝].contains
            h)
        ObeliskV6.Bridges.MirrorTwoCategory.Hset ==
      [ObeliskV6.Bridges.MirrorExtension.one] &&
  (List.flatMap
          (fun (h : ObeliskV6.Bridges.MirrorExtension.D) =>
            List.map (fun (f : ObeliskV6.Bridges.MirrorExtension.D) => ObeliskV6.Bridges.MirrorExtension.mul h f)
              [ObeliskV6.Bridges.MirrorExtension.one,
                ObeliskV6.Bridges.MirrorExtension.iota ObeliskV6.Bridges.MirrorTwoCategory.Z✝])
          ObeliskV6.Bridges.MirrorTwoCategory.Hset).eraseDups.length ==
    4
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorTwoCategory.tyData

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.tyData_holds' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.tyData_holds

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.tyData_holds : ObeliskV6.Bridges.MirrorTwoCategory.tyData = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.tyData_holds

/--
info: def ObeliskV6.Bridges.MirrorTwoCategory.d8X : ObeliskV6.Cited.FusionExtensions.TYGroupData
  ObeliskV6.Bridges.MirrorExtension.D :=
{ elts := ObeliskV6.Bridges.MirrorExtension.allD, mul := ObeliskV6.Bridges.MirrorExtension.mul,
  inv := ObeliskV6.Bridges.MirrorExtension.inv, one := ObeliskV6.Bridges.MirrorExtension.one,
  odd := fun (g : ObeliskV6.Bridges.MirrorExtension.D) => g.snd,
  inH := ObeliskV6.Bridges.MirrorTwoCategory.Hset.contains, pi := ObeliskV6.Bridges.MirrorTwoCategory.pt }
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorTwoCategory.d8X

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.d8X_conditions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.d8X_conditions

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.d8X_conditions : ObeliskV6.Bridges.MirrorTwoCategory.d8X.conditions = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.d8X_conditions

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.d8X_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.d8X_cocycle

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.d8X_cocycle : ObeliskV6.Bridges.MirrorTwoCategory.d8X.IsCocycle
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.d8X_cocycle

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.mirror_ty_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.mirror_ty_defect

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.mirror_ty_defect
  (hasDefect : ObeliskV6.Cited.FusionExtensions.TYGroupData ObeliskV6.Bridges.MirrorExtension.D → Prop)
  (hDY : ObeliskV6.Cited.FusionExtensions.TYDefectCriterion ObeliskV6.Bridges.MirrorTwoCategory.d8X hasDefect) :
  hasDefect ObeliskV6.Bridges.MirrorTwoCategory.d8X
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.mirror_ty_defect

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.mirror_ty_fusion' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.mirror_ty_fusion

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.mirror_ty_fusion (fusionIs : List ObeliskV6.Bridges.MirrorExtension.D → Prop)
  (hDY : ObeliskV6.Cited.FusionExtensions.TYDefectFusion ObeliskV6.Bridges.MirrorTwoCategory.d8X fusionIs) :
  fusionIs
    [ObeliskV6.Bridges.MirrorExtension.one,
      ObeliskV6.Bridges.MirrorExtension.iota ObeliskV6.Bridges.MirrorTwoCategory.Z✝]
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.mirror_ty_fusion

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.even_components' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.even_components

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.even_components :
  (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (k : ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Cocycles.Z2xZ2.allG.all fun (k' : ObeliskV6.Cocycles.Z2xZ2.G) =>
          (ObeliskV6.Bridges.MirrorTwoCategory.Hset.any fun (h1 : ObeliskV6.Bridges.MirrorExtension.D) =>
              ObeliskV6.Bridges.MirrorTwoCategory.Hset.any fun (h2 : ObeliskV6.Bridges.MirrorExtension.D) =>
                ObeliskV6.Bridges.MirrorExtension.mul
                    (ObeliskV6.Bridges.MirrorExtension.mul h1 (ObeliskV6.Bridges.MirrorExtension.iota k)) h2 ==
                  ObeliskV6.Bridges.MirrorExtension.iota k') ==
            (k.snd == k'.snd)) =
      true ∧
    (List.map (fun (k : ObeliskV6.Cocycles.Z2xZ2.G) => k.snd) ObeliskV6.Cocycles.Z2xZ2.allG).eraseDups.length = 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.even_components

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.pt_on_XZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.pt_on_XZ

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.pt_on_XZ :
  ([ObeliskV6.Bridges.MirrorExtension.one, ObeliskV6.Bridges.MirrorExtension.iota (true, true)].all
      fun (a : ObeliskV6.Bridges.MirrorExtension.D) =>
      [ObeliskV6.Bridges.MirrorExtension.one, ObeliskV6.Bridges.MirrorExtension.iota (true, true)].all
        fun (b : ObeliskV6.Bridges.MirrorExtension.D) =>
        [ObeliskV6.Bridges.MirrorExtension.one, ObeliskV6.Bridges.MirrorExtension.iota (true, true)].all
          fun (c : ObeliskV6.Bridges.MirrorExtension.D) =>
          [ObeliskV6.Bridges.MirrorExtension.one, ObeliskV6.Bridges.MirrorExtension.iota (true, true)].all
            fun (d : ObeliskV6.Bridges.MirrorExtension.D) => ObeliskV6.Bridges.MirrorTwoCategory.pt a b c d == 0) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.pt_on_XZ

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.XZ_central' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.XZ_central

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.XZ_central :
  (ObeliskV6.Bridges.MirrorExtension.allD.all fun (g : ObeliskV6.Bridges.MirrorExtension.D) =>
      ObeliskV6.Bridges.MirrorExtension.mul
          (ObeliskV6.Bridges.MirrorExtension.mul g (ObeliskV6.Bridges.MirrorExtension.iota (true, true)))
          (ObeliskV6.Bridges.MirrorExtension.inv g) ==
        ObeliskV6.Bridges.MirrorExtension.iota (true, true)) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.XZ_central

/--
info: def ObeliskV6.Bridges.MirrorTwoCategory.cyc : ObeliskV6.Bridges.MirrorExtension.D →
  ObeliskV6.Bridges.MirrorExtension.D → Prop :=
fun (a y : ObeliskV6.Bridges.MirrorExtension.D) => y = ObeliskV6.Bridges.MirrorExtension.one ∨ y = a
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorTwoCategory.cyc

/--
info: def ObeliskV6.Bridges.MirrorTwoCategory.ConjD : (ObeliskV6.Bridges.MirrorExtension.D → Prop) →
  (ObeliskV6.Bridges.MirrorExtension.D → Prop) → Prop :=
fun (A B : ObeliskV6.Bridges.MirrorExtension.D → Prop) =>
  ∃ (g : ObeliskV6.Bridges.MirrorExtension.D),
    ∀ (y : ObeliskV6.Bridges.MirrorExtension.D), A y ↔ B (ObeliskV6.Bridges.MirrorTwoCategory.conj g y)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorTwoCategory.ConjD

/--
info: def ObeliskV6.Bridges.MirrorTwoCategory.ConjK : (ObeliskV6.Bridges.MirrorExtension.D → Prop) →
  (ObeliskV6.Bridges.MirrorExtension.D → Prop) → Prop :=
fun (A B : ObeliskV6.Bridges.MirrorExtension.D → Prop) =>
  ∃ (k : ObeliskV6.Cocycles.Z2xZ2.G),
    ∀ (y : ObeliskV6.Bridges.MirrorExtension.D),
      A y ↔ B (ObeliskV6.Bridges.MirrorTwoCategory.conj (ObeliskV6.Bridges.MirrorExtension.iota k) y)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorTwoCategory.ConjK

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.conj_one' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.conj_one

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.conj_one (g : ObeliskV6.Bridges.MirrorExtension.D) :
  ObeliskV6.Bridges.MirrorTwoCategory.conj g ObeliskV6.Bridges.MirrorExtension.one =
    ObeliskV6.Bridges.MirrorExtension.one
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.conj_one

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.conj_inj' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.conj_inj

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.conj_inj (g y y' : ObeliskV6.Bridges.MirrorExtension.D)
  (h : ObeliskV6.Bridges.MirrorTwoCategory.conj g y = ObeliskV6.Bridges.MirrorTwoCategory.conj g y') : y = y'
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.conj_inj

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.conj_XZ' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.conj_XZ

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.conj_XZ (g : ObeliskV6.Bridges.MirrorExtension.D) :
  ObeliskV6.Bridges.MirrorTwoCategory.conj g (ObeliskV6.Bridges.MirrorExtension.iota (true, true)) =
    ObeliskV6.Bridges.MirrorExtension.iota (true, true)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.conj_XZ

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.cyc_conj_iff' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.cyc_conj_iff

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.cyc_conj_iff (g a b : ObeliskV6.Bridges.MirrorExtension.D)
  (ha : a ≠ ObeliskV6.Bridges.MirrorExtension.one) :
  (∀ (y : ObeliskV6.Bridges.MirrorExtension.D),
      ObeliskV6.Bridges.MirrorTwoCategory.cyc a y ↔
        ObeliskV6.Bridges.MirrorTwoCategory.cyc b (ObeliskV6.Bridges.MirrorTwoCategory.conj g y)) ↔
    ObeliskV6.Bridges.MirrorTwoCategory.conj g a = b
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.cyc_conj_iff

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.X_conj_Z' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.X_conj_Z

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.X_conj_Z :
  ObeliskV6.Bridges.MirrorTwoCategory.ConjD
    (ObeliskV6.Bridges.MirrorTwoCategory.cyc (ObeliskV6.Bridges.MirrorExtension.iota (true, false)))
    (ObeliskV6.Bridges.MirrorTwoCategory.cyc (ObeliskV6.Bridges.MirrorExtension.iota (false, true)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.X_conj_Z

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.XZ_self_conj' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.XZ_self_conj

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.XZ_self_conj (A : ObeliskV6.Bridges.MirrorExtension.D) :
  ObeliskV6.Bridges.MirrorTwoCategory.ConjD
      (ObeliskV6.Bridges.MirrorTwoCategory.cyc (ObeliskV6.Bridges.MirrorExtension.iota (true, true)))
      (ObeliskV6.Bridges.MirrorTwoCategory.cyc A) ↔
    A = ObeliskV6.Bridges.MirrorExtension.iota (true, true)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.XZ_self_conj

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.XZ_not_conj_X' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.XZ_not_conj_X

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.XZ_not_conj_X :
  ¬ObeliskV6.Bridges.MirrorTwoCategory.ConjD
      (ObeliskV6.Bridges.MirrorTwoCategory.cyc (ObeliskV6.Bridges.MirrorExtension.iota (true, true)))
      (ObeliskV6.Bridges.MirrorTwoCategory.cyc (ObeliskV6.Bridges.MirrorExtension.iota (true, false)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.XZ_not_conj_X

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.conjK_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.conjK_iff

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.conjK_iff (a b : ObeliskV6.Cocycles.Z2xZ2.G)
  (ha : a ≠ ObeliskV6.Cocycles.Z2xZ2.zero) :
  ObeliskV6.Bridges.MirrorTwoCategory.ConjK
      (ObeliskV6.Bridges.MirrorTwoCategory.cyc (ObeliskV6.Bridges.MirrorExtension.iota a))
      (ObeliskV6.Bridges.MirrorTwoCategory.cyc (ObeliskV6.Bridges.MirrorExtension.iota b)) ↔
    a = b
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.conjK_iff

/--
info: def ObeliskV6.Bridges.MirrorTwoCategory.lines : List ObeliskV6.Cocycles.Z2xZ2.G :=
[(true, false), (false, true), (true, true)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorTwoCategory.lines

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.lines_count' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.lines_count

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.lines_count :
  (∀ (a : ObeliskV6.Cocycles.Z2xZ2.G),
      a ∈ ObeliskV6.Bridges.MirrorTwoCategory.lines →
        ObeliskV6.Bridges.MirrorTwoCategory.ConjD
            (ObeliskV6.Bridges.MirrorTwoCategory.cyc (ObeliskV6.Bridges.MirrorExtension.iota (true, false)))
            (ObeliskV6.Bridges.MirrorTwoCategory.cyc (ObeliskV6.Bridges.MirrorExtension.iota a)) ∨
          ObeliskV6.Bridges.MirrorTwoCategory.ConjD
            (ObeliskV6.Bridges.MirrorTwoCategory.cyc (ObeliskV6.Bridges.MirrorExtension.iota (true, true)))
            (ObeliskV6.Bridges.MirrorTwoCategory.cyc (ObeliskV6.Bridges.MirrorExtension.iota a))) ∧
    ¬ObeliskV6.Bridges.MirrorTwoCategory.ConjD
          (ObeliskV6.Bridges.MirrorTwoCategory.cyc (ObeliskV6.Bridges.MirrorExtension.iota (true, true)))
          (ObeliskV6.Bridges.MirrorTwoCategory.cyc (ObeliskV6.Bridges.MirrorExtension.iota (true, false))) ∧
      ∀ (a : ObeliskV6.Cocycles.Z2xZ2.G),
        a ∈ ObeliskV6.Bridges.MirrorTwoCategory.lines →
          ∀ (b : ObeliskV6.Cocycles.Z2xZ2.G),
            b ∈ ObeliskV6.Bridges.MirrorTwoCategory.lines →
              (ObeliskV6.Bridges.MirrorTwoCategory.ConjK
                  (ObeliskV6.Bridges.MirrorTwoCategory.cyc (ObeliskV6.Bridges.MirrorExtension.iota a))
                  (ObeliskV6.Bridges.MirrorTwoCategory.cyc (ObeliskV6.Bridges.MirrorExtension.iota b)) ↔
                a = b)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.lines_count

/--
info: 'ObeliskV6.Bridges.MirrorTwoCategory.involution_classes' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorTwoCategory.involution_classes

/--
info: ObeliskV6.Bridges.MirrorTwoCategory.involution_classes :
  (List.filter
          (fun (y : ObeliskV6.Bridges.MirrorExtension.D) =>
            y != ObeliskV6.Bridges.MirrorExtension.one &&
              ObeliskV6.Bridges.MirrorExtension.mul y y == ObeliskV6.Bridges.MirrorExtension.one)
          ObeliskV6.Bridges.MirrorExtension.allD).length =
      5 ∧
    ((List.filter
              (fun (y : ObeliskV6.Bridges.MirrorExtension.D) =>
                y != ObeliskV6.Bridges.MirrorExtension.one &&
                  ObeliskV6.Bridges.MirrorExtension.mul y y == ObeliskV6.Bridges.MirrorExtension.one)
              ObeliskV6.Bridges.MirrorExtension.allD).all
          fun (y : ObeliskV6.Bridges.MirrorExtension.D) =>
          (ObeliskV6.Bridges.MirrorExtension.allD.any fun (g : ObeliskV6.Bridges.MirrorExtension.D) =>
                ObeliskV6.Bridges.MirrorTwoCategory.conj g y == ObeliskV6.Bridges.MirrorExtension.iota (true, false)) ||
              y == ObeliskV6.Bridges.MirrorExtension.iota (true, true) ||
            ObeliskV6.Bridges.MirrorExtension.allD.any fun (g : ObeliskV6.Bridges.MirrorExtension.D) =>
              ObeliskV6.Bridges.MirrorTwoCategory.conj g y == ObeliskV6.Bridges.MirrorExtension.mirror) =
        true ∧
      (ObeliskV6.Bridges.MirrorExtension.allD.all fun (g : ObeliskV6.Bridges.MirrorExtension.D) =>
          ObeliskV6.Bridges.MirrorTwoCategory.conj g ObeliskV6.Bridges.MirrorExtension.mirror !=
              ObeliskV6.Bridges.MirrorExtension.iota (true, false) &&
            ObeliskV6.Bridges.MirrorTwoCategory.conj g ObeliskV6.Bridges.MirrorExtension.mirror !=
              ObeliskV6.Bridges.MirrorExtension.iota (true, true)) =
        true
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorTwoCategory.involution_classes
