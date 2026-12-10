import ObeliskV6.Cocycles.Z2xZ2

/-! # Guard entries for `ObeliskV6.Cocycles.Z2xZ2`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Cocycles: a 4-cocycle on `ℤ/2 × ℤ/2` (Lemma 4) — `ObeliskV6/Cocycles/Z2xZ2.lean` -/

/--
info: @[reducible] def ObeliskV6.Cocycles.Z2xZ2.G : Type :=
Bool × Bool
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Z2xZ2.G

/--
info: def ObeliskV6.Cocycles.Z2xZ2.add : ObeliskV6.Cocycles.Z2xZ2.G →
  ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G :=
fun (x y : ObeliskV6.Cocycles.Z2xZ2.G) => (x.fst ^^ y.fst, x.snd ^^ y.snd)
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Z2xZ2.add

/--
info: def ObeliskV6.Cocycles.Z2xZ2.zero : ObeliskV6.Cocycles.Z2xZ2.G :=
(false, false)
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Z2xZ2.zero

/--
info: def ObeliskV6.Cocycles.Z2xZ2.v : Bool → Int :=
fun (b : Bool) => if b = true then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Z2xZ2.v

/--
info: def ObeliskV6.Cocycles.Z2xZ2.allG : List ObeliskV6.Cocycles.Z2xZ2.G :=
[(false, false), (false, true), (true, false), (true, true)]
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Z2xZ2.allG

/--
info: def ObeliskV6.Cocycles.Z2xZ2.pi : ObeliskV6.Cocycles.Z2xZ2.G →
  ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun (a b c d : ObeliskV6.Cocycles.Z2xZ2.G) =>
  ObeliskV6.Cocycles.Z2xZ2.v a.fst * ObeliskV6.Cocycles.Z2xZ2.v b.snd * ObeliskV6.Cocycles.Z2xZ2.v c.snd *
    ObeliskV6.Cocycles.Z2xZ2.v d.snd
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Z2xZ2.pi

/--
info: def ObeliskV6.Cocycles.Z2xZ2.d4 : (ObeliskV6.Cocycles.Z2xZ2.G →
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
#print ObeliskV6.Cocycles.Z2xZ2.d4

/--
info: def ObeliskV6.Cocycles.Z2xZ2.cob : (ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int) →
  ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun (β : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int)
    (a b c d : ObeliskV6.Cocycles.Z2xZ2.G) =>
  β b c d - β (ObeliskV6.Cocycles.Z2xZ2.add a b) c d + β a (ObeliskV6.Cocycles.Z2xZ2.add b c) d -
      β a b (ObeliskV6.Cocycles.Z2xZ2.add c d) +
    β a b c
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Z2xZ2.cob

/--
info: def ObeliskV6.Cocycles.Z2xZ2.slant : (ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int) →
  ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun
    (f :
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int)
    (g a b c : ObeliskV6.Cocycles.Z2xZ2.G) =>
  f g a b c - f a g b c + f a b g c - f a b c g
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Z2xZ2.slant

/--
info: def ObeliskV6.Cocycles.Z2xZ2.J : (ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int) →
  ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun
    (f :
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int)
    (g k : ObeliskV6.Cocycles.Z2xZ2.G) =>
  ObeliskV6.Cocycles.Z2xZ2.slant f g k ObeliskV6.Cocycles.Z2xZ2.zero k + ObeliskV6.Cocycles.Z2xZ2.slant f g k k k
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Z2xZ2.J

/--
info: def ObeliskV6.Cocycles.Z2xZ2.cobQ : (ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat) →
  ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat :=
fun (β : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat)
    (a b c d : ObeliskV6.Cocycles.Z2xZ2.G) =>
  β b c d - β (ObeliskV6.Cocycles.Z2xZ2.add a b) c d + β a (ObeliskV6.Cocycles.Z2xZ2.add b c) d -
      β a b (ObeliskV6.Cocycles.Z2xZ2.add c d) +
    β a b c
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Z2xZ2.cobQ

/--
info: def ObeliskV6.Cocycles.Z2xZ2.slantQ : (ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat) →
  ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat :=
fun
    (f :
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat)
    (g a b c : ObeliskV6.Cocycles.Z2xZ2.G) =>
  f g a b c - f a g b c + f a b g c - f a b c g
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Z2xZ2.slantQ

/--
info: def ObeliskV6.Cocycles.Z2xZ2.JQ : (ObeliskV6.Cocycles.Z2xZ2.G →
    ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat) →
  ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat :=
fun
    (f :
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat)
    (g k : ObeliskV6.Cocycles.Z2xZ2.G) =>
  ObeliskV6.Cocycles.Z2xZ2.slantQ f g k ObeliskV6.Cocycles.Z2xZ2.zero k + ObeliskV6.Cocycles.Z2xZ2.slantQ f g k k k
-/
#guard_msgs in
#print ObeliskV6.Cocycles.Z2xZ2.JQ

/--
info: 'ObeliskV6.Cocycles.Z2xZ2.pi_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Z2xZ2.pi_cocycle

/--
info: ObeliskV6.Cocycles.Z2xZ2.pi_cocycle :
  (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
      ObeliskV6.Cocycles.Z2xZ2.allG.all fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Cocycles.Z2xZ2.allG.all fun (c : ObeliskV6.Cocycles.Z2xZ2.G) =>
          ObeliskV6.Cocycles.Z2xZ2.allG.all fun (d : ObeliskV6.Cocycles.Z2xZ2.G) =>
            ObeliskV6.Cocycles.Z2xZ2.allG.all fun (e : ObeliskV6.Cocycles.Z2xZ2.G) =>
              ObeliskV6.Cocycles.Z2xZ2.d4 ObeliskV6.Cocycles.Z2xZ2.pi a b c d e % 2 == 0) =
    true
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Z2xZ2.pi_cocycle

/--
info: 'ObeliskV6.Cocycles.Z2xZ2.J_kills_coboundary' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Z2xZ2.J_kills_coboundary

/--
info: ObeliskV6.Cocycles.Z2xZ2.J_kills_coboundary
  (β : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int)
  (g k : ObeliskV6.Cocycles.Z2xZ2.G) : ObeliskV6.Cocycles.Z2xZ2.J (ObeliskV6.Cocycles.Z2xZ2.cob β) g k = 0
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Z2xZ2.J_kills_coboundary

/--
info: 'ObeliskV6.Cocycles.Z2xZ2.J_mod' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Z2xZ2.J_mod

/--
info: ObeliskV6.Cocycles.Z2xZ2.J_mod
  (f f' :
    ObeliskV6.Cocycles.Z2xZ2.G →
      ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int)
  (g k : ObeliskV6.Cocycles.Z2xZ2.G) (h : ∀ (a b c d : ObeliskV6.Cocycles.Z2xZ2.G), (f a b c d - f' a b c d) % 2 = 0) :
  (ObeliskV6.Cocycles.Z2xZ2.J f g k - ObeliskV6.Cocycles.Z2xZ2.J f' g k) % 2 = 0
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Z2xZ2.J_mod

/--
info: 'ObeliskV6.Cocycles.Z2xZ2.J_pi' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Z2xZ2.J_pi

/--
info: ObeliskV6.Cocycles.Z2xZ2.J_pi :
  ObeliskV6.Cocycles.Z2xZ2.J ObeliskV6.Cocycles.Z2xZ2.pi (true, false) (false, true) % 2 = 1
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Z2xZ2.J_pi

/--
info: 'ObeliskV6.Cocycles.Z2xZ2.pi_not_coboundary' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Z2xZ2.pi_not_coboundary

/--
info: ObeliskV6.Cocycles.Z2xZ2.pi_not_coboundary :
  ¬∃ (β : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int),
      ∀ (a b c d : ObeliskV6.Cocycles.Z2xZ2.G),
        (ObeliskV6.Cocycles.Z2xZ2.pi a b c d - ObeliskV6.Cocycles.Z2xZ2.cob β a b c d) % 2 = 0
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Z2xZ2.pi_not_coboundary

/--
info: 'ObeliskV6.Cocycles.Z2xZ2.JQ_kills_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Z2xZ2.JQ_kills_coboundary

/--
info: ObeliskV6.Cocycles.Z2xZ2.JQ_kills_coboundary
  (β : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat)
  (g k : ObeliskV6.Cocycles.Z2xZ2.G) : ObeliskV6.Cocycles.Z2xZ2.JQ (ObeliskV6.Cocycles.Z2xZ2.cobQ β) g k = 0
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Z2xZ2.JQ_kills_coboundary

/--
info: 'ObeliskV6.Cocycles.Z2xZ2.pi_not_coboundary_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.Z2xZ2.pi_not_coboundary_Q

/--
info: ObeliskV6.Cocycles.Z2xZ2.pi_not_coboundary_Q :
  ¬∃ (β : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat),
      ∀ (a b c d : ObeliskV6.Cocycles.Z2xZ2.G),
        ∃ (m : Int),
          (↑(ObeliskV6.Cocycles.Z2xZ2.pi a b c d) : Rat) / 2 - ObeliskV6.Cocycles.Z2xZ2.cobQ β a b c d = (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Cocycles.Z2xZ2.pi_not_coboundary_Q
