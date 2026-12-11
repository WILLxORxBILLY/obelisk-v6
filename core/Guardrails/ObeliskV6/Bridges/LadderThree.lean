import ObeliskV6.Bridges.LadderThree

/-! # Guard entries for `ObeliskV6.Bridges.LadderThree`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.LadderThree — `core/ObeliskV6/Bridges/LadderThree.lean` -/

/--
info: @[reducible] def ObeliskV6.Bridges.LadderThree.T6 : Type :=
ObeliskV6.Cocycles.Z2xZ2.G ×
  ObeliskV6.Cocycles.Z2xZ2.G ×
    ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderThree.T6

/--
info: @[reducible] def ObeliskV6.Bridges.LadderThree.T5 : Type :=
ObeliskV6.Cocycles.Z2xZ2.G ×
  ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderThree.T5

/--
info: def ObeliskV6.Bridges.LadderThree.d6 : {R : Type} →
  [Sub R] →
    [Add R] →
      (ObeliskV6.Cocycles.Z2xZ2.G →
          ObeliskV6.Cocycles.Z2xZ2.G →
            ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → R) →
        ObeliskV6.Bridges.LadderThree.T6 → R :=
fun {R : Type} [Sub R] [Add R]
    (f :
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G →
          ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → R)
    (x : ObeliskV6.Bridges.LadderThree.T6) =>
  match x with
  | (a, b, c, d, e, g) =>
    f b c d e g - f (ObeliskV6.Cocycles.Z2xZ2.add a b) c d e g + f a (ObeliskV6.Cocycles.Z2xZ2.add b c) d e g -
            f a b (ObeliskV6.Cocycles.Z2xZ2.add c d) e g +
          f a b c (ObeliskV6.Cocycles.Z2xZ2.add d e) g -
        f a b c d (ObeliskV6.Cocycles.Z2xZ2.add e g) +
      f a b c d e
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderThree.d6

/--
info: def ObeliskV6.Bridges.LadderThree.faces : ObeliskV6.Bridges.LadderThree.T6 → List ObeliskV6.Bridges.LadderThree.T5 :=
fun (x : ObeliskV6.Bridges.LadderThree.T6) =>
  match x with
  | (a, b, c, d, e, g) =>
    [(b, c, d, e, g), (ObeliskV6.Cocycles.Z2xZ2.add a b, c, d, e, g), (a, ObeliskV6.Cocycles.Z2xZ2.add b c, d, e, g),
      (a, b, ObeliskV6.Cocycles.Z2xZ2.add c d, e, g), (a, b, c, ObeliskV6.Cocycles.Z2xZ2.add d e, g),
      (a, b, c, d, ObeliskV6.Cocycles.Z2xZ2.add e g), (a, b, c, d, e)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderThree.faces

/--
info: def ObeliskV6.Bridges.LadderThree.evenFaces : List ObeliskV6.Bridges.LadderThree.T6 → Bool :=
fun (z : List ObeliskV6.Bridges.LadderThree.T6) =>
  have F := List.flatMap ObeliskV6.Bridges.LadderThree.faces z;
  F.all fun (t : ObeliskV6.Bridges.LadderThree.T5) => List.count t F % 2 == 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderThree.evenFaces

/--
info: 'ObeliskV6.Bridges.LadderThree.add_assoc'' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderThree.add_assoc'

/--
info: ObeliskV6.Bridges.LadderThree.add_assoc' (x y w : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Cocycles.Z2xZ2.add (ObeliskV6.Cocycles.Z2xZ2.add x y) w =
    ObeliskV6.Cocycles.Z2xZ2.add x (ObeliskV6.Cocycles.Z2xZ2.add y w)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderThree.add_assoc'

/--
info: 'ObeliskV6.Bridges.LadderThree.dd_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderThree.dd_zero

/--
info: ObeliskV6.Bridges.LadderThree.dd_zero
  (β :
    ObeliskV6.Cocycles.Z2xZ2.G →
      ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat)
  (x : ObeliskV6.Bridges.LadderThree.T6) : ObeliskV6.Bridges.LadderThree.d6 (ObeliskV6.Bridges.LadderFive.cob5Q β) x = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderThree.dd_zero

/--
info: 'ObeliskV6.Bridges.LadderThree.sum_erase' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderThree.sum_erase

/--
info: ObeliskV6.Bridges.LadderThree.sum_erase (g : ObeliskV6.Bridges.LadderThree.T5 → Int)
  (L : List ObeliskV6.Bridges.LadderThree.T5) (t : ObeliskV6.Bridges.LadderThree.T5) (h : t ∈ L) :
  (List.map g L).sum = g t + (List.map g (L.erase t)).sum
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderThree.sum_erase

/--
info: 'ObeliskV6.Bridges.LadderThree.sum_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderThree.sum_even

/--
info: ObeliskV6.Bridges.LadderThree.sum_even (F : List ObeliskV6.Bridges.LadderThree.T5)
  (g : ObeliskV6.Bridges.LadderThree.T5 → Int)
  (h : ∀ (t : ObeliskV6.Bridges.LadderThree.T5), t ∈ F → List.count t F % 2 = 0) : (List.map g F).sum % 2 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderThree.sum_even

/--
info: 'ObeliskV6.Bridges.LadderThree.d6_faces' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderThree.d6_faces

/--
info: ObeliskV6.Bridges.LadderThree.d6_faces
  (M :
    ObeliskV6.Cocycles.Z2xZ2.G →
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int)
  (x : ObeliskV6.Bridges.LadderThree.T6) :
  (ObeliskV6.Bridges.LadderThree.d6 M x -
        (List.map
            (fun (t : ObeliskV6.Bridges.LadderThree.T5) =>
              M t.fst t.snd.fst t.snd.snd.fst t.snd.snd.snd.fst t.snd.snd.snd.snd)
            (ObeliskV6.Bridges.LadderThree.faces x)).sum) %
      2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderThree.d6_faces

/--
info: 'ObeliskV6.Bridges.LadderThree.sum_faces_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderThree.sum_faces_even

/--
info: ObeliskV6.Bridges.LadderThree.sum_faces_even
  (M :
    ObeliskV6.Cocycles.Z2xZ2.G →
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int)
  (z : List ObeliskV6.Bridges.LadderThree.T6) (hz : ObeliskV6.Bridges.LadderThree.evenFaces z = true) :
  (List.map (ObeliskV6.Bridges.LadderThree.d6 M) z).sum % 2 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderThree.sum_faces_even

/--
info: 'ObeliskV6.Bridges.LadderThree.detector' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderThree.detector

/--
info: ObeliskV6.Bridges.LadderThree.detector
  (f :
    ObeliskV6.Cocycles.Z2xZ2.G →
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int)
  (z : List ObeliskV6.Bridges.LadderThree.T6) (hz : ObeliskV6.Bridges.LadderThree.evenFaces z = true)
  (hs : (List.map (ObeliskV6.Bridges.LadderThree.d6 f) z).sum % 4 = 2) :
  ¬∃ (β :
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat),
      ∀ (a b c d e : ObeliskV6.Cocycles.Z2xZ2.G),
        ∃ (m : Int), (↑(f a b c d e) : Rat) / 2 - ObeliskV6.Bridges.LadderFive.cob5Q β a b c d e = (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderThree.detector

/--
info: def ObeliskV6.Bridges.LadderThree.vec3 : Nat → ObeliskV6.Bridges.LadderN.V 3 :=
fun (k : Nat) (i : Fin 3) => k.testBit (↑i : Nat)
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderThree.vec3

/--
info: def ObeliskV6.Bridges.LadderThree.jmap : ObeliskV6.Bridges.LadderN.V 3 →
  ObeliskV6.Bridges.LadderN.V 3 → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Bridges.LadderN.V 3 :=
fun (u w : ObeliskV6.Bridges.LadderN.V 3) (a : ObeliskV6.Cocycles.Z2xZ2.G) (i : Fin 3) => a.fst && u i ^^ a.snd && w i
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderThree.jmap

/--
info: 'ObeliskV6.Bridges.LadderThree.jmap_add' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderThree.jmap_add

/--
info: ObeliskV6.Bridges.LadderThree.jmap_add (u w : ObeliskV6.Bridges.LadderN.V 3) (a b : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.LadderThree.jmap u w (ObeliskV6.Cocycles.Z2xZ2.add a b) =
    ObeliskV6.Bridges.LadderN.vadd (ObeliskV6.Bridges.LadderThree.jmap u w a) (ObeliskV6.Bridges.LadderThree.jmap u w b)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderThree.jmap_add

/--
info: def ObeliskV6.Bridges.LadderThree.omJ : ObeliskV6.Bridges.LadderN.V 3 →
  ObeliskV6.Bridges.LadderN.V 3 → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun (u w : ObeliskV6.Bridges.LadderN.V 3) (a b : ObeliskV6.Cocycles.Z2xZ2.G) =>
  ObeliskV6.Bridges.LadderN.omI 3 (ObeliskV6.Bridges.LadderThree.jmap u w a) (ObeliskV6.Bridges.LadderThree.jmap u w b)
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderThree.omJ

/--
info: def ObeliskV6.Bridges.LadderThree.sq1J : ObeliskV6.Bridges.LadderN.V 3 →
  ObeliskV6.Bridges.LadderN.V 3 →
    ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun (u w : ObeliskV6.Bridges.LadderN.V 3) (a b c : ObeliskV6.Cocycles.Z2xZ2.G) =>
  (ObeliskV6.Bridges.LadderThree.omJ u w b c -
            ObeliskV6.Bridges.LadderThree.omJ u w (ObeliskV6.Cocycles.Z2xZ2.add a b) c +
          ObeliskV6.Bridges.LadderThree.omJ u w a (ObeliskV6.Cocycles.Z2xZ2.add b c) -
        ObeliskV6.Bridges.LadderThree.omJ u w a b) /
      2 %
    2
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderThree.sq1J

/--
info: def ObeliskV6.Bridges.LadderThree.res : ObeliskV6.Bridges.LadderN.V 3 →
  ObeliskV6.Bridges.LadderN.V 3 →
    ObeliskV6.Cocycles.Z2xZ2.G →
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Int :=
fun (u w : ObeliskV6.Bridges.LadderN.V 3) (a b c d e : ObeliskV6.Cocycles.Z2xZ2.G) =>
  ObeliskV6.Bridges.LadderThree.omJ u w a b * ObeliskV6.Bridges.LadderThree.sq1J u w c d e
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderThree.res

/--
info: 'ObeliskV6.Bridges.LadderThree.res_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderThree.res_eq

/--
info: ObeliskV6.Bridges.LadderThree.res_eq (u w : ObeliskV6.Bridges.LadderN.V 3) (a b c d e : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.LadderThree.res u w a b c d e =
    ObeliskV6.Bridges.LadderN.c1N 3 (ObeliskV6.Bridges.LadderThree.jmap u w a)
      (ObeliskV6.Bridges.LadderThree.jmap u w b) (ObeliskV6.Bridges.LadderThree.jmap u w c)
      (ObeliskV6.Bridges.LadderThree.jmap u w d) (ObeliskV6.Bridges.LadderThree.jmap u w e)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderThree.res_eq

/--
info: def ObeliskV6.Bridges.LadderThree.anti : ObeliskV6.Bridges.LadderN.V 3 → ObeliskV6.Bridges.LadderN.V 3 → Bool :=
fun (u w : ObeliskV6.Bridges.LadderN.V 3) =>
  ObeliskV6.Bridges.LadderN.par 3 u && ObeliskV6.Bridges.LadderN.par 3 w ^^ ObeliskV6.Bridges.LadderN.dotB 3 u w
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderThree.anti

/--
info: def ObeliskV6.Bridges.LadderThree.z12 : List ObeliskV6.Bridges.LadderThree.T6 :=
have y :=
  have y :=
    have y :=
      [((true, true), (true, false), (true, true), (true, false), (true, true), true, true),
        ((true, true), (true, false), (true, true), (true, true), (true, true), true, false),
        ((true, true), (true, true), (true, true), (false, true), (true, true), true, false),
        ((true, true), (true, true), (true, true), (true, false), (true, true), false, true),
        ((true, true), (true, true), (true, true), (true, false), (true, true), true, false)];
    ((true, true), (true, false), (true, false), (true, false), (true, true), true, false) ::
      ((true, true), (true, false), (true, true), (false, true), (true, false), true, false) ::
        ((true, true), (true, false), (true, true), (false, true), (true, true), true, true) ::
          ((true, true), (true, false), (true, true), (true, false), (false, true), true, true) ::
            ((true, true), (true, false), (true, true), (true, false), (true, false), true, false) :: y;
  have y :=
    ((true, true), (true, false), (false, true), (true, false), (true, true), true, false) ::
      ((true, true), (true, false), (false, true), (true, true), (false, true), true, false) ::
        ((true, true), (true, false), (false, true), (true, true), (true, false), false, true) ::
          ((true, true), (true, false), (true, false), (false, true), (true, true), true, false) ::
            ((true, true), (true, false), (true, false), (true, false), (true, true), false, true) :: y;
  ((true, true), (false, true), (true, true), (true, false), (true, true), true, true) ::
    ((true, true), (false, true), (true, true), (true, true), (true, true), true, false) ::
      ((true, true), (true, false), (false, true), (false, true), (true, true), false, true) ::
        ((true, true), (true, false), (false, true), (true, false), (true, true), false, true) :: y;
have y :=
  have y :=
    ((true, true), (false, true), (true, false), (true, true), (false, true), true, true) ::
      ((true, true), (false, true), (true, true), (false, true), (true, false), true, false) ::
        ((true, true), (false, true), (true, true), (false, true), (true, true), true, true) ::
          ((true, true), (false, true), (true, true), (true, false), (false, true), true, true) ::
            ((true, true), (false, true), (true, true), (true, false), (true, false), true, false) :: y;
  ((true, false), (true, true), (true, false), (false, true), (true, true), true, false) ::
    ((true, false), (true, true), (true, false), (true, true), (false, true), true, false) ::
      ((true, false), (true, true), (true, false), (true, true), (true, false), false, true) ::
        ((true, true), (false, true), (true, false), (false, true), (true, true), false, true) ::
          ((true, true), (false, true), (true, false), (true, false), (true, true), true, false) :: y;
have y :=
  ((true, false), (true, true), (false, true), (true, false), (true, true), false, true) ::
    ((true, false), (true, true), (false, true), (true, false), (true, true), true, false) ::
      ((true, false), (true, true), (false, true), (true, true), (false, true), true, false) ::
        ((true, false), (true, true), (false, true), (true, true), (true, false), false, true) ::
          ((true, false), (true, true), (true, false), (false, true), (true, true), false, true) :: y;
((false, true), (true, false), (true, true), (false, true), (true, true), false, true) ::
  ((true, false), (true, false), (true, true), (false, true), (true, true), true, false) ::
    ((true, false), (true, false), (true, true), (true, false), (true, true), false, true) ::
      ((true, false), (true, false), (true, true), (true, false), (true, true), true, false) :: y
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderThree.z12

/--
info: def ObeliskV6.Bridges.LadderThree.z14 : List ObeliskV6.Bridges.LadderThree.T6 :=
have y :=
  have y :=
    have y :=
      [((true, true), (true, false), (true, true), (true, false), (true, true), true, true),
        ((true, true), (true, false), (true, true), (true, true), (true, true), true, false),
        ((true, true), (true, true), (true, true), (false, true), (true, true), true, false),
        ((true, true), (true, true), (true, true), (true, false), (true, true), false, true),
        ((true, true), (true, true), (true, true), (true, false), (true, true), true, false)];
    ((true, true), (true, false), (true, false), (true, false), (true, true), true, false) ::
      ((true, true), (true, false), (true, true), (false, true), (true, false), true, false) ::
        ((true, true), (true, false), (true, true), (false, true), (true, true), true, true) ::
          ((true, true), (true, false), (true, true), (true, false), (false, true), true, true) ::
            ((true, true), (true, false), (true, true), (true, false), (true, false), true, false) :: y;
  have y :=
    ((true, true), (true, false), (false, true), (true, false), (true, true), true, false) ::
      ((true, true), (true, false), (false, true), (true, true), (false, true), true, false) ::
        ((true, true), (true, false), (false, true), (true, true), (true, false), false, true) ::
          ((true, true), (true, false), (true, false), (false, true), (true, true), true, false) ::
            ((true, true), (true, false), (true, false), (true, false), (true, true), false, true) :: y;
  ((true, true), (false, true), (true, true), (true, false), (true, true), true, true) ::
    ((true, true), (false, true), (true, true), (true, true), (true, true), true, false) ::
      ((true, true), (true, false), (false, true), (false, true), (true, true), false, true) ::
        ((true, true), (true, false), (false, true), (true, false), (true, true), false, true) :: y;
have y :=
  have y :=
    ((true, true), (false, true), (true, false), (true, true), (false, true), true, true) ::
      ((true, true), (false, true), (true, true), (false, true), (true, false), true, false) ::
        ((true, true), (false, true), (true, true), (false, true), (true, true), true, true) ::
          ((true, true), (false, true), (true, true), (true, false), (false, true), true, true) ::
            ((true, true), (false, true), (true, true), (true, false), (true, false), true, false) :: y;
  ((true, false), (true, true), (true, false), (false, true), (true, true), true, false) ::
    ((true, false), (true, true), (true, false), (true, true), (false, true), true, false) ::
      ((true, false), (true, true), (true, false), (true, true), (true, false), false, true) ::
        ((true, true), (false, true), (true, false), (false, true), (true, true), false, true) ::
          ((true, true), (false, true), (true, false), (true, false), (true, true), true, false) :: y;
have y :=
  ((true, false), (true, true), (false, true), (true, false), (true, true), false, true) ::
    ((true, false), (true, true), (false, true), (true, false), (true, true), true, false) ::
      ((true, false), (true, true), (false, true), (true, true), (false, true), true, false) ::
        ((true, false), (true, true), (false, true), (true, true), (true, false), false, true) ::
          ((true, false), (true, true), (true, false), (false, true), (true, true), false, true) :: y;
((false, true), (true, false), (true, true), (false, true), (true, true), false, true) ::
  ((true, false), (true, false), (true, true), (false, true), (true, true), true, false) ::
    ((true, false), (true, false), (true, true), (true, false), (true, true), false, true) ::
      ((true, false), (true, false), (true, true), (true, false), (true, true), true, false) :: y
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderThree.z14

/--
info: def ObeliskV6.Bridges.LadderThree.k16 : List (ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G) :=
[]
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderThree.k16

/--
info: def ObeliskV6.Bridges.LadderThree.z24 : List ObeliskV6.Bridges.LadderThree.T6 :=
have y :=
  have y :=
    have y :=
      [((true, true), (true, false), (true, true), (true, false), (true, true), true, true),
        ((true, true), (true, false), (true, true), (true, true), (true, true), true, false),
        ((true, true), (true, true), (true, true), (false, true), (true, true), true, false),
        ((true, true), (true, true), (true, true), (true, false), (true, true), false, true),
        ((true, true), (true, true), (true, true), (true, false), (true, true), true, false)];
    ((true, true), (true, false), (true, false), (true, false), (true, true), true, false) ::
      ((true, true), (true, false), (true, true), (false, true), (true, false), true, false) ::
        ((true, true), (true, false), (true, true), (false, true), (true, true), true, true) ::
          ((true, true), (true, false), (true, true), (true, false), (false, true), true, true) ::
            ((true, true), (true, false), (true, true), (true, false), (true, false), true, false) :: y;
  have y :=
    ((true, true), (true, false), (false, true), (true, false), (true, true), true, false) ::
      ((true, true), (true, false), (false, true), (true, true), (false, true), true, false) ::
        ((true, true), (true, false), (false, true), (true, true), (true, false), false, true) ::
          ((true, true), (true, false), (true, false), (false, true), (true, true), true, false) ::
            ((true, true), (true, false), (true, false), (true, false), (true, true), false, true) :: y;
  ((true, true), (false, true), (true, true), (true, false), (true, true), true, true) ::
    ((true, true), (false, true), (true, true), (true, true), (true, true), true, false) ::
      ((true, true), (true, false), (false, true), (false, true), (true, true), false, true) ::
        ((true, true), (true, false), (false, true), (true, false), (true, true), false, true) :: y;
have y :=
  have y :=
    ((true, true), (false, true), (true, false), (true, true), (false, true), true, true) ::
      ((true, true), (false, true), (true, true), (false, true), (true, false), true, false) ::
        ((true, true), (false, true), (true, true), (false, true), (true, true), true, true) ::
          ((true, true), (false, true), (true, true), (true, false), (false, true), true, true) ::
            ((true, true), (false, true), (true, true), (true, false), (true, false), true, false) :: y;
  ((true, false), (true, true), (true, false), (false, true), (true, true), true, false) ::
    ((true, false), (true, true), (true, false), (true, true), (false, true), true, false) ::
      ((true, false), (true, true), (true, false), (true, true), (true, false), false, true) ::
        ((true, true), (false, true), (true, false), (false, true), (true, true), false, true) ::
          ((true, true), (false, true), (true, false), (true, false), (true, true), true, false) :: y;
have y :=
  ((true, false), (true, true), (false, true), (true, false), (true, true), false, true) ::
    ((true, false), (true, true), (false, true), (true, false), (true, true), true, false) ::
      ((true, false), (true, true), (false, true), (true, true), (false, true), true, false) ::
        ((true, false), (true, true), (false, true), (true, true), (true, false), false, true) ::
          ((true, false), (true, true), (true, false), (false, true), (true, true), false, true) :: y;
((false, true), (true, false), (true, true), (false, true), (true, true), false, true) ::
  ((true, false), (true, false), (true, true), (false, true), (true, true), true, false) ::
    ((true, false), (true, false), (true, true), (true, false), (true, true), false, true) ::
      ((true, false), (true, false), (true, true), (true, false), (true, true), true, false) :: y
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderThree.z24

/--
info: def ObeliskV6.Bridges.LadderThree.k25 : List (ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G) :=
[((true, false), true, true), ((true, true), true, false), ((true, true), true, true)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderThree.k25

/--
info: def ObeliskV6.Bridges.LadderThree.k34 : List (ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G) :=
[]
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderThree.k34

/--
info: def ObeliskV6.Bridges.LadderThree.z35 : List ObeliskV6.Bridges.LadderThree.T6 :=
have y :=
  have y :=
    have y :=
      [((true, true), (true, false), (true, true), (true, false), (true, true), true, true),
        ((true, true), (true, false), (true, true), (true, true), (true, true), true, false),
        ((true, true), (true, true), (true, true), (false, true), (true, true), true, false),
        ((true, true), (true, true), (true, true), (true, false), (true, true), false, true),
        ((true, true), (true, true), (true, true), (true, false), (true, true), true, false)];
    ((true, true), (true, false), (true, false), (true, false), (true, true), true, false) ::
      ((true, true), (true, false), (true, true), (false, true), (true, false), true, false) ::
        ((true, true), (true, false), (true, true), (false, true), (true, true), true, true) ::
          ((true, true), (true, false), (true, true), (true, false), (false, true), true, true) ::
            ((true, true), (true, false), (true, true), (true, false), (true, false), true, false) :: y;
  have y :=
    ((true, true), (true, false), (false, true), (true, false), (true, true), true, false) ::
      ((true, true), (true, false), (false, true), (true, true), (false, true), true, false) ::
        ((true, true), (true, false), (false, true), (true, true), (true, false), false, true) ::
          ((true, true), (true, false), (true, false), (false, true), (true, true), true, false) ::
            ((true, true), (true, false), (true, false), (true, false), (true, true), false, true) :: y;
  ((true, true), (false, true), (true, true), (true, false), (true, true), true, true) ::
    ((true, true), (false, true), (true, true), (true, true), (true, true), true, false) ::
      ((true, true), (true, false), (false, true), (false, true), (true, true), false, true) ::
        ((true, true), (true, false), (false, true), (true, false), (true, true), false, true) :: y;
have y :=
  have y :=
    ((true, true), (false, true), (true, false), (true, true), (false, true), true, true) ::
      ((true, true), (false, true), (true, true), (false, true), (true, false), true, false) ::
        ((true, true), (false, true), (true, true), (false, true), (true, true), true, true) ::
          ((true, true), (false, true), (true, true), (true, false), (false, true), true, true) ::
            ((true, true), (false, true), (true, true), (true, false), (true, false), true, false) :: y;
  ((true, false), (true, true), (true, false), (false, true), (true, true), true, false) ::
    ((true, false), (true, true), (true, false), (true, true), (false, true), true, false) ::
      ((true, false), (true, true), (true, false), (true, true), (true, false), false, true) ::
        ((true, true), (false, true), (true, false), (false, true), (true, true), false, true) ::
          ((true, true), (false, true), (true, false), (true, false), (true, true), true, false) :: y;
have y :=
  ((true, false), (true, true), (false, true), (true, false), (true, true), false, true) ::
    ((true, false), (true, true), (false, true), (true, false), (true, true), true, false) ::
      ((true, false), (true, true), (false, true), (true, true), (false, true), true, false) ::
        ((true, false), (true, true), (false, true), (true, true), (true, false), false, true) ::
          ((true, false), (true, true), (true, false), (false, true), (true, true), false, true) :: y;
((false, true), (true, false), (true, true), (false, true), (true, true), false, true) ::
  ((true, false), (true, false), (true, true), (false, true), (true, true), true, false) ::
    ((true, false), (true, false), (true, true), (true, false), (true, true), false, true) ::
      ((true, false), (true, false), (true, true), (true, false), (true, true), true, false) :: y
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderThree.z35

/--
info: def ObeliskV6.Bridges.LadderThree.prim : ObeliskV6.Bridges.LadderN.V 3 →
  ObeliskV6.Bridges.LadderN.V 3 →
    List (ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G) →
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat :=
fun (u w : ObeliskV6.Bridges.LadderN.V 3) (κ : List (ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G))
    (a b c d : ObeliskV6.Cocycles.Z2xZ2.G) =>
  (↑(ObeliskV6.Bridges.LadderThree.omJ u w a b * if κ.contains (c, d) = true then 1 else 0) : Rat) / 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderThree.prim

/--
info: def ObeliskV6.Bridges.LadderThree.gap : ObeliskV6.Bridges.LadderN.V 3 →
  ObeliskV6.Bridges.LadderN.V 3 →
    List (ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G) →
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G →
          ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat :=
fun (u w : ObeliskV6.Bridges.LadderN.V 3) (κ : List (ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G))
    (a b c d e : ObeliskV6.Cocycles.Z2xZ2.G) =>
  (↑(ObeliskV6.Bridges.LadderThree.res u w a b c d e) : Rat) / 2 -
    ObeliskV6.Bridges.LadderFive.cob5Q (ObeliskV6.Bridges.LadderThree.prim u w κ) a b c d e
-/
#guard_msgs in
#print ObeliskV6.Bridges.LadderThree.gap

/--
info: 'ObeliskV6.Bridges.LadderThree.blind_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderThree.blind_of

/--
info: ObeliskV6.Bridges.LadderThree.blind_of (u w : ObeliskV6.Bridges.LadderN.V 3)
  (κ : List (ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G))
  (h :
    (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
        ObeliskV6.Cocycles.Z2xZ2.allG.all fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
          ObeliskV6.Cocycles.Z2xZ2.allG.all fun (c : ObeliskV6.Cocycles.Z2xZ2.G) =>
            ObeliskV6.Cocycles.Z2xZ2.allG.all fun (d : ObeliskV6.Cocycles.Z2xZ2.G) =>
              ObeliskV6.Cocycles.Z2xZ2.allG.all fun (e : ObeliskV6.Cocycles.Z2xZ2.G) =>
                (ObeliskV6.Bridges.LadderThree.gap u w κ a b c d e).den == 1) =
      true) :
  ∃ (β :
    ObeliskV6.Cocycles.Z2xZ2.G →
      ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat),
    ∀ (a b c d e : ObeliskV6.Cocycles.Z2xZ2.G),
      ∃ (m : Int),
        (↑(ObeliskV6.Bridges.LadderThree.res u w a b c d e) : Rat) / 2 -
            ObeliskV6.Bridges.LadderFive.cob5Q β a b c d e =
          (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderThree.blind_of

/--
info: 'ObeliskV6.Bridges.LadderThree.sees_12' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderThree.sees_12

/--
info: ObeliskV6.Bridges.LadderThree.sees_12 :
  ¬∃ (β :
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat),
      ∀ (a b c d e : ObeliskV6.Cocycles.Z2xZ2.G),
        ∃ (m : Int),
          (↑(ObeliskV6.Bridges.LadderThree.res (ObeliskV6.Bridges.LadderThree.vec3 1)
                      (ObeliskV6.Bridges.LadderThree.vec3 2) a b c d e) :
                  Rat) /
                2 -
              ObeliskV6.Bridges.LadderFive.cob5Q β a b c d e =
            (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderThree.sees_12

/--
info: 'ObeliskV6.Bridges.LadderThree.sees_14' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderThree.sees_14

/--
info: ObeliskV6.Bridges.LadderThree.sees_14 :
  ¬∃ (β :
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat),
      ∀ (a b c d e : ObeliskV6.Cocycles.Z2xZ2.G),
        ∃ (m : Int),
          (↑(ObeliskV6.Bridges.LadderThree.res (ObeliskV6.Bridges.LadderThree.vec3 1)
                      (ObeliskV6.Bridges.LadderThree.vec3 4) a b c d e) :
                  Rat) /
                2 -
              ObeliskV6.Bridges.LadderFive.cob5Q β a b c d e =
            (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderThree.sees_14

/--
info: 'ObeliskV6.Bridges.LadderThree.sees_24' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderThree.sees_24

/--
info: ObeliskV6.Bridges.LadderThree.sees_24 :
  ¬∃ (β :
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat),
      ∀ (a b c d e : ObeliskV6.Cocycles.Z2xZ2.G),
        ∃ (m : Int),
          (↑(ObeliskV6.Bridges.LadderThree.res (ObeliskV6.Bridges.LadderThree.vec3 2)
                      (ObeliskV6.Bridges.LadderThree.vec3 4) a b c d e) :
                  Rat) /
                2 -
              ObeliskV6.Bridges.LadderFive.cob5Q β a b c d e =
            (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderThree.sees_24

/--
info: 'ObeliskV6.Bridges.LadderThree.sees_35' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderThree.sees_35

/--
info: ObeliskV6.Bridges.LadderThree.sees_35 :
  ¬∃ (β :
      ObeliskV6.Cocycles.Z2xZ2.G →
        ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat),
      ∀ (a b c d e : ObeliskV6.Cocycles.Z2xZ2.G),
        ∃ (m : Int),
          (↑(ObeliskV6.Bridges.LadderThree.res (ObeliskV6.Bridges.LadderThree.vec3 3)
                      (ObeliskV6.Bridges.LadderThree.vec3 5) a b c d e) :
                  Rat) /
                2 -
              ObeliskV6.Bridges.LadderFive.cob5Q β a b c d e =
            (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderThree.sees_35

/--
info: 'ObeliskV6.Bridges.LadderThree.blind_16' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderThree.blind_16

/--
info: ObeliskV6.Bridges.LadderThree.blind_16 :
  ∃ (β :
    ObeliskV6.Cocycles.Z2xZ2.G →
      ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat),
    ∀ (a b c d e : ObeliskV6.Cocycles.Z2xZ2.G),
      ∃ (m : Int),
        (↑(ObeliskV6.Bridges.LadderThree.res (ObeliskV6.Bridges.LadderThree.vec3 1)
                    (ObeliskV6.Bridges.LadderThree.vec3 6) a b c d e) :
                Rat) /
              2 -
            ObeliskV6.Bridges.LadderFive.cob5Q β a b c d e =
          (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderThree.blind_16

/--
info: 'ObeliskV6.Bridges.LadderThree.blind_25' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderThree.blind_25

/--
info: ObeliskV6.Bridges.LadderThree.blind_25 :
  ∃ (β :
    ObeliskV6.Cocycles.Z2xZ2.G →
      ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat),
    ∀ (a b c d e : ObeliskV6.Cocycles.Z2xZ2.G),
      ∃ (m : Int),
        (↑(ObeliskV6.Bridges.LadderThree.res (ObeliskV6.Bridges.LadderThree.vec3 2)
                    (ObeliskV6.Bridges.LadderThree.vec3 5) a b c d e) :
                Rat) /
              2 -
            ObeliskV6.Bridges.LadderFive.cob5Q β a b c d e =
          (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderThree.blind_25

/--
info: 'ObeliskV6.Bridges.LadderThree.blind_34' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderThree.blind_34

/--
info: ObeliskV6.Bridges.LadderThree.blind_34 :
  ∃ (β :
    ObeliskV6.Cocycles.Z2xZ2.G →
      ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Cocycles.Z2xZ2.G → Rat),
    ∀ (a b c d e : ObeliskV6.Cocycles.Z2xZ2.G),
      ∃ (m : Int),
        (↑(ObeliskV6.Bridges.LadderThree.res (ObeliskV6.Bridges.LadderThree.vec3 3)
                    (ObeliskV6.Bridges.LadderThree.vec3 4) a b c d e) :
                Rat) /
              2 -
            ObeliskV6.Bridges.LadderFive.cob5Q β a b c d e =
          (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderThree.blind_34

/--
info: 'ObeliskV6.Bridges.LadderThree.anticommute_iff_sees' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderThree.anticommute_iff_sees

/--
info: ObeliskV6.Bridges.LadderThree.anticommute_iff_sees :
  ObeliskV6.Bridges.LadderThree.anti (ObeliskV6.Bridges.LadderThree.vec3 1) (ObeliskV6.Bridges.LadderThree.vec3 2) =
      true ∧
    ObeliskV6.Bridges.LadderThree.anti (ObeliskV6.Bridges.LadderThree.vec3 1) (ObeliskV6.Bridges.LadderThree.vec3 4) =
        true ∧
      ObeliskV6.Bridges.LadderThree.anti (ObeliskV6.Bridges.LadderThree.vec3 2) (ObeliskV6.Bridges.LadderThree.vec3 4) =
          true ∧
        ObeliskV6.Bridges.LadderThree.anti (ObeliskV6.Bridges.LadderThree.vec3 3)
              (ObeliskV6.Bridges.LadderThree.vec3 5) =
            true ∧
          ObeliskV6.Bridges.LadderThree.anti (ObeliskV6.Bridges.LadderThree.vec3 1)
                (ObeliskV6.Bridges.LadderThree.vec3 6) =
              false ∧
            ObeliskV6.Bridges.LadderThree.anti (ObeliskV6.Bridges.LadderThree.vec3 2)
                  (ObeliskV6.Bridges.LadderThree.vec3 5) =
                false ∧
              ObeliskV6.Bridges.LadderThree.anti (ObeliskV6.Bridges.LadderThree.vec3 3)
                  (ObeliskV6.Bridges.LadderThree.vec3 4) =
                false
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderThree.anticommute_iff_sees

/--
info: 'ObeliskV6.Bridges.LadderThree.seven_subgroups' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LadderThree.seven_subgroups

/--
info: ObeliskV6.Bridges.LadderThree.seven_subgroups :
  List.map (fun (p : Nat × Nat) => [0, p.fst, p.snd, p.fst ^^^ p.snd])
      [(1, 2), (1, 4), (2, 4), (3, 5), (1, 6), (2, 5), (3, 4)] =
    [[0, 1, 2, 3], [0, 1, 4, 5], [0, 2, 4, 6], [0, 3, 5, 6], [0, 1, 6, 7], [0, 2, 5, 7], [0, 3, 4, 7]]
-/
#guard_msgs in
#check ObeliskV6.Bridges.LadderThree.seven_subgroups
