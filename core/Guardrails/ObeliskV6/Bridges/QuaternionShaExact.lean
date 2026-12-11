import ObeliskV6.Bridges.QuaternionShaExact

/-! # Guard entries for `ObeliskV6.Bridges.QuaternionShaExact`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.QuaternionShaExact — `core/ObeliskV6/Bridges/QuaternionShaExact.lean` -/

/--
info: @[reducible] def ObeliskV6.Bridges.QuaternionShaExact.G : Type :=
Fin 16
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaExact.G

/--
info: def ObeliskV6.Bridges.QuaternionShaExact.f3 : (ObeliskV6.Bridges.QuaternionShaExact.G →
    ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat) →
  List ObeliskV6.Bridges.QuaternionShaExact.G → Rat :=
fun
    (f :
      ObeliskV6.Bridges.QuaternionShaExact.G →
        ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat)
    (x : List ObeliskV6.Bridges.QuaternionShaExact.G) =>
  match x with
  | [a, b, c] => f a b c
  | x => 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaExact.f3

/--
info: def ObeliskV6.Bridges.QuaternionShaExact.ev3 : (ObeliskV6.Bridges.QuaternionShaExact.G →
    ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat) →
  ObeliskV6.Cited.Comparison.BChain 16 → Rat :=
fun
    (f :
      ObeliskV6.Bridges.QuaternionShaExact.G →
        ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat)
    (x : ObeliskV6.Cited.Comparison.BChain 16) =>
  ObeliskV6.Cited.Comparison.evalB (fun (x : Fin 16) (t : List (Fin 16)) => ObeliskV6.Bridges.QuaternionShaExact.f3 f t)
    x
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaExact.ev3

/--
info: def ObeliskV6.Bridges.QuaternionShaExact.cob2 : (ObeliskV6.Bridges.QuaternionShaExact.G →
    ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G) →
  (ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat) →
    ObeliskV6.Bridges.QuaternionShaExact.G →
      ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat :=
fun
    (mul :
      ObeliskV6.Bridges.QuaternionShaExact.G →
        ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G)
    (η : ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat)
    (g h k : ObeliskV6.Bridges.QuaternionShaExact.G) =>
  η h k - η (mul g h) k + η g (mul h k) - η g h
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaExact.cob2

/--
info: 'ObeliskV6.Bridges.QuaternionShaExact.gm_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaExact.gm_eq

/--
info: ObeliskV6.Bridges.QuaternionShaExact.gm_eq :
  ObeliskV6.Bridges.QuaternionShaThree.gm = ObeliskV6.Bridges.QuaternionFourClass.gmul
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaExact.gm_eq

/--
info: def ObeliskV6.Bridges.QuaternionShaExact.utab : List Nat :=
have y :=
  have y :=
    have y :=
      have y :=
        have y :=
          have y :=
            have y := [4, 4, 1, 1];
            0 :: 4 :: 1 :: 1 :: y;
          have y := 0 :: 0 :: 1 :: 1 :: y;
          0 :: 0 :: 1 :: 1 :: y;
        have y :=
          have y := 0 :: 0 :: 0 :: 4 :: y;
          0 :: 0 :: 0 :: 0 :: y;
        have y := 0 :: 0 :: 0 :: 4 :: y;
        0 :: 0 :: 4 :: 0 :: y;
      have y :=
        have y :=
          have y := 0 :: 4 :: 1 :: 1 :: y;
          0 :: 0 :: 1 :: 1 :: y;
        have y := 4 :: 4 :: 1 :: 1 :: y;
        0 :: 0 :: 1 :: 1 :: y;
      have y :=
        have y := 0 :: 0 :: 0 :: 4 :: y;
        0 :: 0 :: 4 :: 4 :: y;
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y :=
        have y :=
          have y := 6 :: 6 :: 0 :: 6 :: y;
          0 :: 6 :: 6 :: 6 :: y;
        have y := 0 :: 0 :: 6 :: 4 :: y;
        0 :: 0 :: 4 :: 6 :: y;
      have y :=
        have y := 6 :: 6 :: 2 :: 0 :: y;
        0 :: 6 :: 2 :: 2 :: y;
      have y := 6 :: 6 :: 2 :: 0 :: y;
      0 :: 0 :: 0 :: 2 :: y;
    have y :=
      have y :=
        have y := 0 :: 6 :: 6 :: 4 :: y;
        0 :: 0 :: 6 :: 6 :: y;
      have y := 6 :: 6 :: 6 :: 6 :: y;
      0 :: 0 :: 6 :: 6 :: y;
    have y :=
      have y := 0 :: 6 :: 2 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y :=
      have y :=
        have y :=
          have y := 6 :: 6 :: 1 :: 3 :: y;
          0 :: 6 :: 3 :: 3 :: y;
        have y := 0 :: 0 :: 7 :: 1 :: y;
        0 :: 0 :: 1 :: 7 :: y;
      have y :=
        have y := 2 :: 2 :: 2 :: 0 :: y;
        0 :: 2 :: 2 :: 2 :: y;
      have y := 2 :: 2 :: 2 :: 0 :: y;
      0 :: 0 :: 0 :: 2 :: y;
    have y :=
      have y :=
        have y := 0 :: 6 :: 7 :: 1 :: y;
        0 :: 0 :: 7 :: 7 :: y;
      have y := 6 :: 6 :: 7 :: 7 :: y;
      0 :: 0 :: 7 :: 7 :: y;
    have y :=
      have y := 0 :: 2 :: 2 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y :=
      have y :=
        have y := 4 :: 4 :: 6 :: 2 :: y;
        0 :: 4 :: 2 :: 2 :: y;
      have y := 0 :: 0 :: 6 :: 2 :: y;
      0 :: 0 :: 2 :: 6 :: y;
    have y :=
      have y := 4 :: 4 :: 4 :: 0 :: y;
      0 :: 4 :: 4 :: 4 :: y;
    have y := 4 :: 4 :: 4 :: 0 :: y;
    0 :: 0 :: 0 :: 4 :: y;
  have y :=
    have y :=
      have y := 0 :: 4 :: 6 :: 2 :: y;
      0 :: 0 :: 6 :: 6 :: y;
    have y := 4 :: 4 :: 2 :: 2 :: y;
    0 :: 0 :: 2 :: 2 :: y;
  have y :=
    have y := 0 :: 4 :: 4 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y :=
    have y :=
      have y :=
        have y :=
          have y := 0 :: 0 :: 3 :: 7 :: y;
          0 :: 0 :: 7 :: 7 :: y;
        have y := 0 :: 0 :: 7 :: 3 :: y;
        0 :: 0 :: 3 :: 7 :: y;
      have y :=
        have y := 4 :: 4 :: 4 :: 4 :: y;
        0 :: 4 :: 4 :: 4 :: y;
      have y := 4 :: 4 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y :=
      have y :=
        have y := 0 :: 0 :: 7 :: 3 :: y;
        0 :: 0 :: 7 :: 7 :: y;
      have y := 0 :: 0 :: 7 :: 7 :: y;
      0 :: 0 :: 7 :: 7 :: y;
    have y :=
      have y := 0 :: 4 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y :=
      have y :=
        have y := 2 :: 2 :: 6 :: 0 :: y;
        0 :: 2 :: 0 :: 0 :: y;
      have y := 0 :: 0 :: 0 :: 2 :: y;
      0 :: 0 :: 2 :: 0 :: y;
    have y :=
      have y := 2 :: 2 :: 2 :: 4 :: y;
      0 :: 2 :: 2 :: 2 :: y;
    have y := 2 :: 2 :: 2 :: 4 :: y;
    0 :: 0 :: 4 :: 2 :: y;
  have y :=
    have y :=
      have y := 0 :: 2 :: 0 :: 2 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 2 :: 2 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y := 0 :: 2 :: 6 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y :=
    have y :=
      have y :=
        have y := 2 :: 2 :: 3 :: 1 :: y;
        0 :: 2 :: 1 :: 1 :: y;
      have y := 0 :: 0 :: 5 :: 3 :: y;
      0 :: 0 :: 3 :: 5 :: y;
    have y :=
      have y := 6 :: 6 :: 6 :: 0 :: y;
      0 :: 6 :: 6 :: 6 :: y;
    have y := 6 :: 6 :: 6 :: 0 :: y;
    0 :: 0 :: 0 :: 6 :: y;
  have y :=
    have y :=
      have y := 0 :: 2 :: 1 :: 7 :: y;
      0 :: 0 :: 1 :: 1 :: y;
    have y := 2 :: 2 :: 1 :: 1 :: y;
    0 :: 0 :: 1 :: 1 :: y;
  have y :=
    have y := 0 :: 6 :: 6 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y :=
    have y :=
      have y := 0 :: 0 :: 0 :: 0 :: y;
      0 :: 0 :: 0 :: 0 :: y;
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y :=
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y :=
    have y := 0 :: 0 :: 0 :: 0 :: y;
    0 :: 0 :: 0 :: 0 :: y;
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y :=
  have y := 0 :: 0 :: 0 :: 0 :: y;
  0 :: 0 :: 0 :: 0 :: y;
have y := 0 :: 0 :: 0 :: 0 :: y;
0 :: 0 :: 0 :: 0 :: y
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaExact.utab

/--
info: def ObeliskV6.Bridges.QuaternionShaExact.uQ : ObeliskV6.Bridges.QuaternionClass.Q →
  ObeliskV6.Bridges.QuaternionClass.Q → ObeliskV6.Bridges.QuaternionClass.Q → Nat :=
fun (a b c : ObeliskV6.Bridges.QuaternionClass.Q) =>
  ObeliskV6.Bridges.QuaternionShaExact.utab.getD (64 * (↑a : Nat) + 8 * (↑b : Nat) + (↑c : Nat)) 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaExact.uQ

/--
info: 'ObeliskV6.Bridges.QuaternionShaExact.uQ_cocycle' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaExact.uQ_cocycle

/--
info: ObeliskV6.Bridges.QuaternionShaExact.uQ_cocycle (a b c d : ObeliskV6.Bridges.QuaternionClass.Q) :
  ((↑(ObeliskV6.Bridges.QuaternionShaExact.uQ b c d) : Int) -
              (↑(ObeliskV6.Bridges.QuaternionShaExact.uQ (ObeliskV6.Bridges.QuaternionClass.mul a b) c d) : Int) +
            (↑(ObeliskV6.Bridges.QuaternionShaExact.uQ a (ObeliskV6.Bridges.QuaternionClass.mul b c) d) : Int) -
          (↑(ObeliskV6.Bridges.QuaternionShaExact.uQ a b (ObeliskV6.Bridges.QuaternionClass.mul c d)) : Int) +
        (↑(ObeliskV6.Bridges.QuaternionShaExact.uQ a b c) : Int)) %
      8 =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaExact.uQ_cocycle

/--
info: def ObeliskV6.Bridges.QuaternionShaExact.U : ObeliskV6.Bridges.QuaternionShaExact.G →
  ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat :=
fun (g h k : ObeliskV6.Bridges.QuaternionShaExact.G) =>
  (↑(ObeliskV6.Bridges.QuaternionShaExact.uQ (ObeliskV6.Bridges.QuaternionFourClass.pq g)
          (ObeliskV6.Bridges.QuaternionFourClass.pq h) (ObeliskV6.Bridges.QuaternionFourClass.pq k)) :
      Rat) /
    8
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaExact.U

/--
info: def ObeliskV6.Bridges.QuaternionShaExact.caaa : ObeliskV6.Bridges.QuaternionShaExact.G →
  ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Nat :=
ObeliskV6.Bridges.QuaternionShaThree.cup3 ObeliskV6.Bridges.QuaternionShaThree.A ObeliskV6.Bridges.QuaternionShaThree.A
  ObeliskV6.Bridges.QuaternionShaThree.A
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaExact.caaa

/--
info: def ObeliskV6.Bridges.QuaternionShaExact.Coc : (ObeliskV6.Bridges.QuaternionShaExact.G →
    ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G) →
  (ObeliskV6.Bridges.QuaternionShaExact.G →
      ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat) →
    Prop :=
fun
    (mul :
      ObeliskV6.Bridges.QuaternionShaExact.G →
        ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G)
    (f :
      ObeliskV6.Bridges.QuaternionShaExact.G →
        ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat) =>
  ∀ (g h k l : Fin 16), ∃ (z : Int), ObeliskV6.Cited.PointedMorita.cob3 mul f g h k l = (↑z : Rat)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaExact.Coc

/--
info: 'ObeliskV6.Bridges.QuaternionShaExact.U_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaExact.U_cocycle

/--
info: ObeliskV6.Bridges.QuaternionShaExact.U_cocycle :
  ObeliskV6.Bridges.QuaternionShaExact.Coc ObeliskV6.Bridges.QuaternionShaThree.gm
    ObeliskV6.Bridges.QuaternionShaExact.U
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaExact.U_cocycle

/--
info: 'ObeliskV6.Bridges.QuaternionShaExact.half_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaExact.half_cocycle

/--
info: ObeliskV6.Bridges.QuaternionShaExact.half_cocycle
  (c :
    ObeliskV6.Bridges.QuaternionShaExact.G →
      ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Nat)
  (hc :
    ∀ (g h k l : ObeliskV6.Bridges.QuaternionShaExact.G),
      (c h k l + c (ObeliskV6.Bridges.QuaternionShaThree.gm g h) k l +
                c g (ObeliskV6.Bridges.QuaternionShaThree.gm h k) l +
              c g h (ObeliskV6.Bridges.QuaternionShaThree.gm k l) +
            c g h k) %
          2 =
        0) :
  ObeliskV6.Bridges.QuaternionShaExact.Coc ObeliskV6.Bridges.QuaternionShaThree.gm
    (ObeliskV6.Bridges.QuaternionClass.half c)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaExact.half_cocycle

/--
info: 'ObeliskV6.Bridges.QuaternionShaExact.xxy_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaExact.xxy_cocycle

/--
info: ObeliskV6.Bridges.QuaternionShaExact.xxy_cocycle :
  ObeliskV6.Bridges.QuaternionShaExact.Coc ObeliskV6.Bridges.QuaternionShaThree.gm
    (ObeliskV6.Bridges.QuaternionClass.half ObeliskV6.Bridges.QuaternionShaThree.cxxy)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaExact.xxy_cocycle

/--
info: 'ObeliskV6.Bridges.QuaternionShaExact.xaa_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaExact.xaa_cocycle

/--
info: ObeliskV6.Bridges.QuaternionShaExact.xaa_cocycle :
  ObeliskV6.Bridges.QuaternionShaExact.Coc ObeliskV6.Bridges.QuaternionShaThree.gm
    (ObeliskV6.Bridges.QuaternionClass.half ObeliskV6.Bridges.QuaternionShaThree.cxaa)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaExact.xaa_cocycle

/--
info: 'ObeliskV6.Bridges.QuaternionShaExact.yaa_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaExact.yaa_cocycle

/--
info: ObeliskV6.Bridges.QuaternionShaExact.yaa_cocycle :
  ObeliskV6.Bridges.QuaternionShaExact.Coc ObeliskV6.Bridges.QuaternionShaThree.gm
    (ObeliskV6.Bridges.QuaternionClass.half ObeliskV6.Bridges.QuaternionShaThree.cyaa)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaExact.yaa_cocycle

/--
info: 'ObeliskV6.Bridges.QuaternionShaExact.aaa_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaExact.aaa_cocycle

/--
info: ObeliskV6.Bridges.QuaternionShaExact.aaa_cocycle :
  ObeliskV6.Bridges.QuaternionShaExact.Coc ObeliskV6.Bridges.QuaternionShaThree.gm
    (ObeliskV6.Bridges.QuaternionClass.half ObeliskV6.Bridges.QuaternionShaExact.caaa)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaExact.aaa_cocycle

/--
info: def ObeliskV6.Bridges.QuaternionShaExact.lin : Rat →
  Rat →
    Rat →
      Rat →
        Rat →
          (ObeliskV6.Bridges.QuaternionShaExact.G →
              ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat) →
            (ObeliskV6.Bridges.QuaternionShaExact.G →
                ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat) →
              (ObeliskV6.Bridges.QuaternionShaExact.G →
                  ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat) →
                (ObeliskV6.Bridges.QuaternionShaExact.G →
                    ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat) →
                  (ObeliskV6.Bridges.QuaternionShaExact.G →
                      ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat) →
                    ObeliskV6.Bridges.QuaternionShaExact.G →
                      ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat :=
fun (a b c d e : Rat)
    (X₁ X₂ X₃ X₄ X₅ :
      ObeliskV6.Bridges.QuaternionShaExact.G →
        ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat)
    (g h k : ObeliskV6.Bridges.QuaternionShaExact.G) =>
  a * X₁ g h k + b * X₂ g h k + c * X₃ g h k + d * X₄ g h k + e * X₅ g h k
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaExact.lin

/--
info: def ObeliskV6.Bridges.QuaternionShaExact.C : Nat →
  Nat →
    Nat →
      Nat →
        Nat →
          ObeliskV6.Bridges.QuaternionShaExact.G →
            ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat :=
fun (e₁ e₂ e₃ n m : Nat) =>
  ObeliskV6.Bridges.QuaternionShaExact.lin (↑e₁ : Rat) (↑e₂ : Rat) (↑e₃ : Rat) (↑n : Rat) (↑m : Rat)
    (ObeliskV6.Bridges.QuaternionClass.half ObeliskV6.Bridges.QuaternionShaThree.cxxy)
    (ObeliskV6.Bridges.QuaternionClass.half ObeliskV6.Bridges.QuaternionShaThree.cxaa)
    (ObeliskV6.Bridges.QuaternionClass.half ObeliskV6.Bridges.QuaternionShaThree.cyaa)
    ObeliskV6.Bridges.QuaternionShaExact.U
    (ObeliskV6.Bridges.QuaternionClass.half ObeliskV6.Bridges.QuaternionShaExact.caaa)
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaExact.C

/--
info: 'ObeliskV6.Bridges.QuaternionShaExact.C_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaExact.C_cocycle

/--
info: ObeliskV6.Bridges.QuaternionShaExact.C_cocycle (e₁ e₂ e₃ n m : Nat) :
  ObeliskV6.Bridges.QuaternionShaExact.Coc ObeliskV6.Bridges.QuaternionShaThree.gm
    (ObeliskV6.Bridges.QuaternionShaExact.C e₁ e₂ e₃ n m)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaExact.C_cocycle

/--
info: 'ObeliskV6.Bridges.QuaternionShaExact.sub_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaExact.sub_cocycle

/--
info: ObeliskV6.Bridges.QuaternionShaExact.sub_cocycle
  (f F :
    ObeliskV6.Bridges.QuaternionShaExact.G →
      ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat)
  (hf : ObeliskV6.Bridges.QuaternionShaExact.Coc ObeliskV6.Bridges.QuaternionShaThree.gm f)
  (hF : ObeliskV6.Bridges.QuaternionShaExact.Coc ObeliskV6.Bridges.QuaternionShaThree.gm F) :
  ObeliskV6.Bridges.QuaternionShaExact.Coc ObeliskV6.Bridges.QuaternionShaThree.gm
    fun (g h k : ObeliskV6.Bridges.QuaternionShaExact.G) => f g h k - F g h k
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaExact.sub_cocycle

/--
info: 'ObeliskV6.Bridges.QuaternionShaExact.f3_lin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaExact.f3_lin

/--
info: ObeliskV6.Bridges.QuaternionShaExact.f3_lin (a b c d e : Rat)
  (X₁ X₂ X₃ X₄ X₅ :
    ObeliskV6.Bridges.QuaternionShaExact.G →
      ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat)
  (t : List ObeliskV6.Bridges.QuaternionShaExact.G) :
  ObeliskV6.Bridges.QuaternionShaExact.f3 (ObeliskV6.Bridges.QuaternionShaExact.lin a b c d e X₁ X₂ X₃ X₄ X₅) t =
    a * ObeliskV6.Bridges.QuaternionShaExact.f3 X₁ t + b * ObeliskV6.Bridges.QuaternionShaExact.f3 X₂ t +
          c * ObeliskV6.Bridges.QuaternionShaExact.f3 X₃ t +
        d * ObeliskV6.Bridges.QuaternionShaExact.f3 X₄ t +
      e * ObeliskV6.Bridges.QuaternionShaExact.f3 X₅ t
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaExact.f3_lin

/--
info: 'ObeliskV6.Bridges.QuaternionShaExact.ev3_lin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaExact.ev3_lin

/--
info: ObeliskV6.Bridges.QuaternionShaExact.ev3_lin (a b c d e : Rat)
  (X₁ X₂ X₃ X₄ X₅ :
    ObeliskV6.Bridges.QuaternionShaExact.G →
      ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat)
  (x : ObeliskV6.Cited.Comparison.BChain 16) :
  ObeliskV6.Bridges.QuaternionShaExact.ev3 (ObeliskV6.Bridges.QuaternionShaExact.lin a b c d e X₁ X₂ X₃ X₄ X₅) x =
    a * ObeliskV6.Bridges.QuaternionShaExact.ev3 X₁ x + b * ObeliskV6.Bridges.QuaternionShaExact.ev3 X₂ x +
          c * ObeliskV6.Bridges.QuaternionShaExact.ev3 X₃ x +
        d * ObeliskV6.Bridges.QuaternionShaExact.ev3 X₄ x +
      e * ObeliskV6.Bridges.QuaternionShaExact.ev3 X₅ x
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaExact.ev3_lin

/--
info: 'ObeliskV6.Bridges.QuaternionShaExact.f3_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaExact.f3_sub

/--
info: ObeliskV6.Bridges.QuaternionShaExact.f3_sub
  (f F :
    ObeliskV6.Bridges.QuaternionShaExact.G →
      ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat)
  (t : List ObeliskV6.Bridges.QuaternionShaExact.G) :
  ObeliskV6.Bridges.QuaternionShaExact.f3 (fun (g h k : ObeliskV6.Bridges.QuaternionShaExact.G) => f g h k - F g h k)
      t =
    ObeliskV6.Bridges.QuaternionShaExact.f3 f t - ObeliskV6.Bridges.QuaternionShaExact.f3 F t
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaExact.f3_sub

/--
info: 'ObeliskV6.Bridges.QuaternionShaExact.ev3_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaExact.ev3_sub

/--
info: ObeliskV6.Bridges.QuaternionShaExact.ev3_sub
  (f F :
    ObeliskV6.Bridges.QuaternionShaExact.G →
      ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat)
  (x : ObeliskV6.Cited.Comparison.BChain 16) :
  ObeliskV6.Bridges.QuaternionShaExact.ev3 (fun (g h k : ObeliskV6.Bridges.QuaternionShaExact.G) => f g h k - F g h k)
      x =
    ObeliskV6.Bridges.QuaternionShaExact.ev3 f x - ObeliskV6.Bridges.QuaternionShaExact.ev3 F x
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaExact.ev3_sub

/--
info: 'ObeliskV6.Bridges.QuaternionShaExact.pullbacks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaExact.pullbacks

/--
info: ObeliskV6.Bridges.QuaternionShaExact.pullbacks (j : Nat) :
  j < 6 →
    ObeliskV6.Bridges.QuaternionShaExact.ev3
          (ObeliskV6.Bridges.QuaternionClass.half ObeliskV6.Bridges.QuaternionShaThree.cxxy)
          (ObeliskV6.Bridges.QuaternionResolution.Φ 3 j) =
        [0, 0, 0, 0, 0, 1 / 2].getD j 0 ∧
      ObeliskV6.Bridges.QuaternionShaExact.ev3
            (ObeliskV6.Bridges.QuaternionClass.half ObeliskV6.Bridges.QuaternionShaThree.cxaa)
            (ObeliskV6.Bridges.QuaternionResolution.Φ 3 j) =
          [0, 1 / 2, 0, 0, 0, 0].getD j 0 ∧
        ObeliskV6.Bridges.QuaternionShaExact.ev3
              (ObeliskV6.Bridges.QuaternionClass.half ObeliskV6.Bridges.QuaternionShaThree.cyaa)
              (ObeliskV6.Bridges.QuaternionResolution.Φ 3 j) =
            [0, 0, 1 / 2, 0, 0, 0].getD j 0 ∧
          ObeliskV6.Bridges.QuaternionShaExact.ev3 ObeliskV6.Bridges.QuaternionShaExact.U
                (ObeliskV6.Bridges.QuaternionResolution.Φ 3 j) =
              [0, 0, 0, 0, 0, 1 / 8].getD j 0 ∧
            ObeliskV6.Bridges.QuaternionShaExact.ev3
                (ObeliskV6.Bridges.QuaternionClass.half ObeliskV6.Bridges.QuaternionShaExact.caaa)
                (ObeliskV6.Bridges.QuaternionResolution.Φ 3 j) =
              [1 / 2, 0, 0, 0, 0, 0].getD j 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaExact.pullbacks

/--
info: 'ObeliskV6.Bridges.QuaternionShaExact.ev3_dB_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaExact.ev3_dB_int

/--
info: ObeliskV6.Bridges.QuaternionShaExact.ev3_dB_int
  (f :
    ObeliskV6.Bridges.QuaternionShaExact.G →
      ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat)
  (hf : ObeliskV6.Bridges.QuaternionShaExact.Coc ObeliskV6.Bridges.QuaternionFourClass.gmul f)
  (x : ObeliskV6.Cited.Comparison.BChain 16) (hx : ∀ (t : Int × Fin 16 × List (Fin 16)), t ∈ x → t.snd.snd.length = 4) :
  ∃ (m : Int),
    ObeliskV6.Bridges.QuaternionShaExact.ev3 f
        (ObeliskV6.Cited.Comparison.dB ObeliskV6.Bridges.QuaternionFourClass.gmul x) =
      (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaExact.ev3_dB_int

/--
info: 'ObeliskV6.Bridges.QuaternionShaExact.pull_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaExact.pull_int

/--
info: ObeliskV6.Bridges.QuaternionShaExact.pull_int
  (f :
    ObeliskV6.Bridges.QuaternionShaExact.G →
      ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat)
  (hf : ObeliskV6.Bridges.QuaternionShaExact.Coc ObeliskV6.Bridges.QuaternionFourClass.gmul f) (j : Nat)
  (hj : j < ObeliskV6.Bridges.QuaternionResolution.r 4) :
  ∃ (m : Int),
    ObeliskV6.Cited.Comparison.evalP
        (fun (x : Fin 16) (i : Nat) =>
          ObeliskV6.Bridges.QuaternionShaExact.ev3 f (ObeliskV6.Bridges.QuaternionResolution.Φ 3 i))
        (ObeliskV6.Bridges.QuaternionResolution.D 3 j) =
      (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaExact.pull_int

/--
info: 'ObeliskV6.Bridges.QuaternionShaExact.comparison_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaExact.comparison_three

/--
info: ObeliskV6.Bridges.QuaternionShaExact.comparison_three
  (f :
    ObeliskV6.Bridges.QuaternionShaExact.G →
      ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat)
  (hf : ObeliskV6.Bridges.QuaternionShaExact.Coc ObeliskV6.Bridges.QuaternionFourClass.gmul f) (η : Nat → Rat)
  (hη :
    ∀ (j : Nat),
      j < ObeliskV6.Bridges.QuaternionResolution.r 3 →
        ∃ (m : Int),
          ObeliskV6.Bridges.QuaternionShaExact.ev3 f (ObeliskV6.Bridges.QuaternionResolution.Φ 3 j) -
              ObeliskV6.Cited.Comparison.evalP (fun (x : Fin 16) (i : Nat) => η i)
                (ObeliskV6.Bridges.QuaternionResolution.D 2 j) =
            (↑m : Rat)) :
  ∃ (β : ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat),
    ∀ (a b c : ObeliskV6.Bridges.QuaternionShaExact.G),
      ∃ (m : Int),
        f a b c - ObeliskV6.Bridges.QuaternionShaExact.cob2 ObeliskV6.Bridges.QuaternionFourClass.gmul β a b c =
          (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaExact.comparison_three

/--
info: 'ObeliskV6.Bridges.QuaternionShaExact.residue2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaExact.residue2

/--
info: ObeliskV6.Bridges.QuaternionShaExact.residue2 (N : Int) (A : Rat) (hA : 2 * A = (↑N : Rat)) :
  ∃ (m : Int), A - (↑(N % 2).toNat : Rat) / 2 = (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaExact.residue2

/--
info: 'ObeliskV6.Bridges.QuaternionShaExact.residue8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaExact.residue8

/--
info: ObeliskV6.Bridges.QuaternionShaExact.residue8 (N : Int) (A : Rat) (hA : 8 * A = (↑N : Rat)) :
  ∃ (m : Int), A - (↑(N % 8).toNat : Rat) / 8 = (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaExact.residue8

/--
info: def ObeliskV6.Bridges.QuaternionShaExact.zi : List
  (Int ×
    ObeliskV6.Bridges.QuaternionShaExact.G ×
      ObeliskV6.Bridges.QuaternionShaExact.G × ObeliskV6.Bridges.QuaternionShaExact.G) :=
[(1, 1, 0, 1), (1, 1, 1, 1), (1, 1, 4, 1), (1, 1, 5, 1)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaExact.zi

/--
info: def ObeliskV6.Bridges.QuaternionShaExact.za : List
  (Int ×
    ObeliskV6.Bridges.QuaternionShaExact.G ×
      ObeliskV6.Bridges.QuaternionShaExact.G × ObeliskV6.Bridges.QuaternionShaExact.G) :=
[(1, 8, 8, 8), (1, 8, 0, 8)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.QuaternionShaExact.za

/--
info: 'ObeliskV6.Bridges.QuaternionShaExact.zi_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaExact.zi_closed

/--
info: ObeliskV6.Bridges.QuaternionShaExact.zi_closed :
  (ObeliskV6.Bridges.QuaternionClass.bd ObeliskV6.Bridges.QuaternionShaThree.gm ObeliskV6.Bridges.QuaternionShaThree.one
        ObeliskV6.Bridges.QuaternionShaExact.zi).Perm
    (ObeliskV6.Bridges.QuaternionClass.posPart
        (ObeliskV6.Bridges.QuaternionClass.bd ObeliskV6.Bridges.QuaternionShaThree.gm
          ObeliskV6.Bridges.QuaternionShaThree.one ObeliskV6.Bridges.QuaternionShaExact.zi) ++
      List.map ObeliskV6.Bridges.QuaternionClass.negc
        (ObeliskV6.Bridges.QuaternionClass.posPart
          (ObeliskV6.Bridges.QuaternionClass.bd ObeliskV6.Bridges.QuaternionShaThree.gm
            ObeliskV6.Bridges.QuaternionShaThree.one ObeliskV6.Bridges.QuaternionShaExact.zi)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaExact.zi_closed

/--
info: 'ObeliskV6.Bridges.QuaternionShaExact.za_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaExact.za_closed

/--
info: ObeliskV6.Bridges.QuaternionShaExact.za_closed :
  (ObeliskV6.Bridges.QuaternionClass.bd ObeliskV6.Bridges.QuaternionShaThree.gm ObeliskV6.Bridges.QuaternionShaThree.one
        ObeliskV6.Bridges.QuaternionShaExact.za).Perm
    (ObeliskV6.Bridges.QuaternionClass.posPart
        (ObeliskV6.Bridges.QuaternionClass.bd ObeliskV6.Bridges.QuaternionShaThree.gm
          ObeliskV6.Bridges.QuaternionShaThree.one ObeliskV6.Bridges.QuaternionShaExact.za) ++
      List.map ObeliskV6.Bridges.QuaternionClass.negc
        (ObeliskV6.Bridges.QuaternionClass.posPart
          (ObeliskV6.Bridges.QuaternionClass.bd ObeliskV6.Bridges.QuaternionShaThree.gm
            ObeliskV6.Bridges.QuaternionShaThree.one ObeliskV6.Bridges.QuaternionShaExact.za)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaExact.za_closed

/--
info: 'ObeliskV6.Bridges.QuaternionShaExact.zi_in' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaExact.zi_in

/--
info: ObeliskV6.Bridges.QuaternionShaExact.zi_in
  (t :
    Int ×
      ObeliskV6.Bridges.QuaternionShaExact.G ×
        ObeliskV6.Bridges.QuaternionShaExact.G × ObeliskV6.Bridges.QuaternionShaExact.G) :
  t ∈ ObeliskV6.Bridges.QuaternionShaExact.zi →
    ObeliskV6.Bridges.QuaternionShaThree.si t.snd.fst = true ∧
      ObeliskV6.Bridges.QuaternionShaThree.si t.snd.snd.fst = true ∧
        ObeliskV6.Bridges.QuaternionShaThree.si t.snd.snd.snd = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaExact.zi_in

/--
info: 'ObeliskV6.Bridges.QuaternionShaExact.za_in' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaExact.za_in

/--
info: ObeliskV6.Bridges.QuaternionShaExact.za_in
  (t :
    Int ×
      ObeliskV6.Bridges.QuaternionShaExact.G ×
        ObeliskV6.Bridges.QuaternionShaExact.G × ObeliskV6.Bridges.QuaternionShaExact.G) :
  t ∈ ObeliskV6.Bridges.QuaternionShaExact.za →
    ObeliskV6.Bridges.QuaternionShaThree.si t.snd.fst = true ∧
      ObeliskV6.Bridges.QuaternionShaThree.si t.snd.snd.fst = true ∧
        ObeliskV6.Bridges.QuaternionShaThree.si t.snd.snd.snd = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaExact.za_in

/--
info: 'ObeliskV6.Bridges.QuaternionShaExact.pairings' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaExact.pairings

/--
info: ObeliskV6.Bridges.QuaternionShaExact.pairings :
  ObeliskV6.Bridges.QuaternionClass.pair3
        (ObeliskV6.Bridges.QuaternionClass.half ObeliskV6.Bridges.QuaternionShaThree.cxxy)
        ObeliskV6.Bridges.QuaternionShaExact.zi =
      0 ∧
    ObeliskV6.Bridges.QuaternionClass.pair3
          (ObeliskV6.Bridges.QuaternionClass.half ObeliskV6.Bridges.QuaternionShaThree.cxaa)
          ObeliskV6.Bridges.QuaternionShaExact.zi =
        0 ∧
      ObeliskV6.Bridges.QuaternionClass.pair3
            (ObeliskV6.Bridges.QuaternionClass.half ObeliskV6.Bridges.QuaternionShaThree.cyaa)
            ObeliskV6.Bridges.QuaternionShaExact.zi =
          0 ∧
        ObeliskV6.Bridges.QuaternionClass.pair3 ObeliskV6.Bridges.QuaternionShaExact.U
              ObeliskV6.Bridges.QuaternionShaExact.zi =
            3 / 4 ∧
          ObeliskV6.Bridges.QuaternionClass.pair3
                (ObeliskV6.Bridges.QuaternionClass.half ObeliskV6.Bridges.QuaternionShaExact.caaa)
                ObeliskV6.Bridges.QuaternionShaExact.zi =
              0 ∧
            ObeliskV6.Bridges.QuaternionClass.pair3
                  (ObeliskV6.Bridges.QuaternionClass.half ObeliskV6.Bridges.QuaternionShaThree.cxxy)
                  ObeliskV6.Bridges.QuaternionShaExact.za =
                0 ∧
              ObeliskV6.Bridges.QuaternionClass.pair3
                    (ObeliskV6.Bridges.QuaternionClass.half ObeliskV6.Bridges.QuaternionShaThree.cxaa)
                    ObeliskV6.Bridges.QuaternionShaExact.za =
                  0 ∧
                ObeliskV6.Bridges.QuaternionClass.pair3
                      (ObeliskV6.Bridges.QuaternionClass.half ObeliskV6.Bridges.QuaternionShaThree.cyaa)
                      ObeliskV6.Bridges.QuaternionShaExact.za =
                    0 ∧
                  ObeliskV6.Bridges.QuaternionClass.pair3 ObeliskV6.Bridges.QuaternionShaExact.U
                        ObeliskV6.Bridges.QuaternionShaExact.za =
                      0 ∧
                    ObeliskV6.Bridges.QuaternionClass.pair3
                        (ObeliskV6.Bridges.QuaternionClass.half ObeliskV6.Bridges.QuaternionShaExact.caaa)
                        ObeliskV6.Bridges.QuaternionShaExact.za =
                      1 / 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaExact.pairings

/--
info: 'ObeliskV6.Bridges.QuaternionShaExact.pair3_lin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaExact.pair3_lin

/--
info: ObeliskV6.Bridges.QuaternionShaExact.pair3_lin (a b c d e : Rat)
  (X₁ X₂ X₃ X₄ X₅ :
    ObeliskV6.Bridges.QuaternionShaExact.G →
      ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat)
  (z :
    List
      (Int ×
        ObeliskV6.Bridges.QuaternionShaExact.G ×
          ObeliskV6.Bridges.QuaternionShaExact.G × ObeliskV6.Bridges.QuaternionShaExact.G)) :
  ObeliskV6.Bridges.QuaternionClass.pair3 (ObeliskV6.Bridges.QuaternionShaExact.lin a b c d e X₁ X₂ X₃ X₄ X₅) z =
    a * ObeliskV6.Bridges.QuaternionClass.pair3 X₁ z + b * ObeliskV6.Bridges.QuaternionClass.pair3 X₂ z +
          c * ObeliskV6.Bridges.QuaternionClass.pair3 X₃ z +
        d * ObeliskV6.Bridges.QuaternionClass.pair3 X₄ z +
      e * ObeliskV6.Bridges.QuaternionClass.pair3 X₅ z
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaExact.pair3_lin

/--
info: 'ObeliskV6.Bridges.QuaternionShaExact.pair3_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaExact.pair3_sub

/--
info: ObeliskV6.Bridges.QuaternionShaExact.pair3_sub
  (f F :
    ObeliskV6.Bridges.QuaternionShaExact.G →
      ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat)
  (z :
    List
      (Int ×
        ObeliskV6.Bridges.QuaternionShaExact.G ×
          ObeliskV6.Bridges.QuaternionShaExact.G × ObeliskV6.Bridges.QuaternionShaExact.G)) :
  ObeliskV6.Bridges.QuaternionClass.pair3 (fun (g h k : Fin 16) => f g h k - F g h k) z =
    ObeliskV6.Bridges.QuaternionClass.pair3 f z - ObeliskV6.Bridges.QuaternionClass.pair3 F z
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaExact.pair3_sub

/--
info: 'ObeliskV6.Bridges.QuaternionShaExact.pair_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaExact.pair_int

/--
info: ObeliskV6.Bridges.QuaternionShaExact.pair_int
  (F :
    ObeliskV6.Bridges.QuaternionShaExact.G →
      ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat)
  (η : ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat)
  (z :
    List
      (Int ×
        ObeliskV6.Bridges.QuaternionShaExact.G ×
          ObeliskV6.Bridges.QuaternionShaExact.G × ObeliskV6.Bridges.QuaternionShaExact.G))
  (hcl :
    (ObeliskV6.Bridges.QuaternionClass.bd ObeliskV6.Bridges.QuaternionShaThree.gm
          ObeliskV6.Bridges.QuaternionShaThree.one z).Perm
      (ObeliskV6.Bridges.QuaternionClass.posPart
          (ObeliskV6.Bridges.QuaternionClass.bd ObeliskV6.Bridges.QuaternionShaThree.gm
            ObeliskV6.Bridges.QuaternionShaThree.one z) ++
        List.map ObeliskV6.Bridges.QuaternionClass.negc
          (ObeliskV6.Bridges.QuaternionClass.posPart
            (ObeliskV6.Bridges.QuaternionClass.bd ObeliskV6.Bridges.QuaternionShaThree.gm
              ObeliskV6.Bridges.QuaternionShaThree.one z))))
  (h :
    ∀
      (t :
        Int ×
          ObeliskV6.Bridges.QuaternionShaExact.G ×
            ObeliskV6.Bridges.QuaternionShaExact.G × ObeliskV6.Bridges.QuaternionShaExact.G),
      t ∈ z →
        ∃ (m : Int),
          F t.snd.fst t.snd.snd.fst t.snd.snd.snd -
              ObeliskV6.Bridges.QuaternionClass.δ2 ObeliskV6.Bridges.QuaternionShaThree.gm
                ObeliskV6.Bridges.QuaternionShaThree.one η t.snd.fst t.snd.snd.fst t.snd.snd.snd =
            (↑m : Rat)) :
  ∃ (M : Int), ObeliskV6.Bridges.QuaternionClass.pair3 F z = (↑M : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaExact.pair_int

/--
info: 'ObeliskV6.Bridges.QuaternionShaExact.δ2_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaExact.δ2_one

/--
info: ObeliskV6.Bridges.QuaternionShaExact.δ2_one
  (η : ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat)
  (g h k : ObeliskV6.Bridges.QuaternionShaExact.G) :
  ObeliskV6.Bridges.QuaternionClass.δ2 ObeliskV6.Bridges.QuaternionShaThree.gm ObeliskV6.Bridges.QuaternionShaThree.one
      η g h k =
    ObeliskV6.Bridges.QuaternionShaExact.cob2 ObeliskV6.Bridges.QuaternionFourClass.gmul η g h k
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaExact.δ2_one

/--
info: 'ObeliskV6.Bridges.QuaternionShaExact.nat_quarter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaExact.nat_quarter

/--
info: ObeliskV6.Bridges.QuaternionShaExact.nat_quarter (n : Nat) (hn : n < 4) (M : Int)
  (h : (↑n : Rat) * (3 / 4) = (↑M : Rat)) : n = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaExact.nat_quarter

/--
info: 'ObeliskV6.Bridges.QuaternionShaExact.nat_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaExact.nat_half

/--
info: ObeliskV6.Bridges.QuaternionShaExact.nat_half (n : Nat) (hn : n < 2) (M : Int) (h : (↑n : Rat) * (1 / 2) = (↑M : Rat)) :
  n = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaExact.nat_half

/--
info: 'ObeliskV6.Bridges.QuaternionShaExact.trivial_on_i' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaExact.trivial_on_i

/--
info: ObeliskV6.Bridges.QuaternionShaExact.trivial_on_i
  (f :
    ObeliskV6.Bridges.QuaternionShaExact.G →
      ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat)
  (hf : ObeliskV6.Bridges.QuaternionShaExact.Coc ObeliskV6.Bridges.QuaternionShaThree.gm f)
  (hi :
    ∃ (η : ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat),
      ∀ (g h k : ObeliskV6.Bridges.QuaternionShaExact.G),
        ObeliskV6.Bridges.QuaternionShaThree.si g = true →
          ObeliskV6.Bridges.QuaternionShaThree.si h = true →
            ObeliskV6.Bridges.QuaternionShaThree.si k = true →
              ∃ (m : Int),
                f g h k -
                    ObeliskV6.Bridges.QuaternionClass.δ2 ObeliskV6.Bridges.QuaternionShaThree.gm
                      ObeliskV6.Bridges.QuaternionShaThree.one η g h k =
                  (↑m : Rat)) :
  ∃ (e₁ : Fin 2),
    ∃ (e₂ : Fin 2),
      ∃ (e₃ : Fin 2),
        ∃ (η : ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat),
          ∀ (g h k : ObeliskV6.Bridges.QuaternionShaExact.G),
            ∃ (m : Int),
              f g h k -
                    ObeliskV6.Bridges.QuaternionClass.half
                      (ObeliskV6.Bridges.QuaternionShaThree.comb (↑e₁ : Nat) (↑e₂ : Nat) (↑e₃ : Nat)) g h k -
                  ObeliskV6.Bridges.QuaternionClass.δ2 ObeliskV6.Bridges.QuaternionShaThree.gm
                    ObeliskV6.Bridges.QuaternionShaThree.one η g h k =
                (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaExact.trivial_on_i

/--
info: 'ObeliskV6.Bridges.QuaternionShaExact.si_abelian' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaExact.si_abelian

/--
info: ObeliskV6.Bridges.QuaternionShaExact.si_abelian (a b : ObeliskV6.Bridges.QuaternionShaExact.G) :
  ObeliskV6.Bridges.QuaternionShaThree.si a = true →
    ObeliskV6.Bridges.QuaternionShaThree.si b = true →
      ObeliskV6.Bridges.QuaternionShaThree.gm a b = ObeliskV6.Bridges.QuaternionShaThree.gm b a
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaExact.si_abelian

/--
info: 'ObeliskV6.Bridges.QuaternionShaExact.δ2_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaExact.δ2_add

/--
info: ObeliskV6.Bridges.QuaternionShaExact.δ2_add
  (η₁ η₂ : ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat) (a b c : Rat)
  (η₃ η₄ : ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat)
  (g h k : ObeliskV6.Bridges.QuaternionShaExact.G) :
  ObeliskV6.Bridges.QuaternionClass.δ2 ObeliskV6.Bridges.QuaternionShaThree.gm ObeliskV6.Bridges.QuaternionShaThree.one
      (fun (u v : Fin 16) => η₁ u v + a * η₂ u v + b * η₃ u v + c * η₄ u v) g h k =
    ObeliskV6.Bridges.QuaternionClass.δ2 ObeliskV6.Bridges.QuaternionShaThree.gm
            ObeliskV6.Bridges.QuaternionShaThree.one η₁ g h k +
          a *
            ObeliskV6.Bridges.QuaternionClass.δ2 ObeliskV6.Bridges.QuaternionShaThree.gm
              ObeliskV6.Bridges.QuaternionShaThree.one η₂ g h k +
        b *
          ObeliskV6.Bridges.QuaternionClass.δ2 ObeliskV6.Bridges.QuaternionShaThree.gm
            ObeliskV6.Bridges.QuaternionShaThree.one η₃ g h k +
      c *
        ObeliskV6.Bridges.QuaternionClass.δ2 ObeliskV6.Bridges.QuaternionShaThree.gm
          ObeliskV6.Bridges.QuaternionShaThree.one η₄ g h k
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaExact.δ2_add

/--
info: 'ObeliskV6.Bridges.QuaternionShaExact.sha_three_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.QuaternionShaExact.sha_three_exact

/--
info: ObeliskV6.Bridges.QuaternionShaExact.sha_three_exact
  (f :
    ObeliskV6.Bridges.QuaternionShaExact.G →
      ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat)
  (hf : ObeliskV6.Bridges.QuaternionShaExact.Coc ObeliskV6.Bridges.QuaternionShaThree.gm f) :
  ((∀ (S : ObeliskV6.Bridges.QuaternionShaExact.G → Bool),
        (∀ (a b : ObeliskV6.Bridges.QuaternionShaExact.G),
            S a = true →
              S b = true → ObeliskV6.Bridges.QuaternionShaThree.gm a b = ObeliskV6.Bridges.QuaternionShaThree.gm b a) →
          ∃ (η : ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat),
            ∀ (g h k : ObeliskV6.Bridges.QuaternionShaExact.G),
              S g = true →
                S h = true →
                  S k = true →
                    ∃ (m : Int),
                      f g h k -
                          ObeliskV6.Bridges.QuaternionClass.δ2 ObeliskV6.Bridges.QuaternionShaThree.gm
                            ObeliskV6.Bridges.QuaternionShaThree.one η g h k =
                        (↑m : Rat)) →
      ∃ (η : ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat),
        ∀ (g h k : ObeliskV6.Bridges.QuaternionShaExact.G),
          ObeliskV6.Bridges.QuaternionShaThree.si g = true →
            ObeliskV6.Bridges.QuaternionShaThree.si h = true →
              ObeliskV6.Bridges.QuaternionShaThree.si k = true →
                ∃ (m : Int),
                  f g h k -
                      ObeliskV6.Bridges.QuaternionClass.δ2 ObeliskV6.Bridges.QuaternionShaThree.gm
                        ObeliskV6.Bridges.QuaternionShaThree.one η g h k =
                    (↑m : Rat)) ∧
    ((∃ (η : ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat),
          ∀ (g h k : ObeliskV6.Bridges.QuaternionShaExact.G),
            ObeliskV6.Bridges.QuaternionShaThree.si g = true →
              ObeliskV6.Bridges.QuaternionShaThree.si h = true →
                ObeliskV6.Bridges.QuaternionShaThree.si k = true →
                  ∃ (m : Int),
                    f g h k -
                        ObeliskV6.Bridges.QuaternionClass.δ2 ObeliskV6.Bridges.QuaternionShaThree.gm
                          ObeliskV6.Bridges.QuaternionShaThree.one η g h k =
                      (↑m : Rat)) →
        ∃ (e₁ : Fin 2),
          ∃ (e₂ : Fin 2),
            ∃ (e₃ : Fin 2),
              ∃ (η : ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat),
                ∀ (g h k : ObeliskV6.Bridges.QuaternionShaExact.G),
                  ∃ (m : Int),
                    f g h k -
                          ObeliskV6.Bridges.QuaternionClass.half
                            (ObeliskV6.Bridges.QuaternionShaThree.comb (↑e₁ : Nat) (↑e₂ : Nat) (↑e₃ : Nat)) g h k -
                        ObeliskV6.Bridges.QuaternionClass.δ2 ObeliskV6.Bridges.QuaternionShaThree.gm
                          ObeliskV6.Bridges.QuaternionShaThree.one η g h k =
                      (↑m : Rat)) ∧
      ((∃ (e₁ : Fin 2),
          ∃ (e₂ : Fin 2),
            ∃ (e₃ : Fin 2),
              ∃ (η : ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat),
                ∀ (g h k : ObeliskV6.Bridges.QuaternionShaExact.G),
                  ∃ (m : Int),
                    f g h k -
                          ObeliskV6.Bridges.QuaternionClass.half
                            (ObeliskV6.Bridges.QuaternionShaThree.comb (↑e₁ : Nat) (↑e₂ : Nat) (↑e₃ : Nat)) g h k -
                        ObeliskV6.Bridges.QuaternionClass.δ2 ObeliskV6.Bridges.QuaternionShaThree.gm
                          ObeliskV6.Bridges.QuaternionShaThree.one η g h k =
                      (↑m : Rat)) →
        ∀ (S : ObeliskV6.Bridges.QuaternionShaExact.G → Bool),
          (∀ (a b : ObeliskV6.Bridges.QuaternionShaExact.G),
              S a = true →
                S b = true →
                  ObeliskV6.Bridges.QuaternionShaThree.gm a b = ObeliskV6.Bridges.QuaternionShaThree.gm b a) →
            ∃ (η : ObeliskV6.Bridges.QuaternionShaExact.G → ObeliskV6.Bridges.QuaternionShaExact.G → Rat),
              ∀ (g h k : ObeliskV6.Bridges.QuaternionShaExact.G),
                S g = true →
                  S h = true →
                    S k = true →
                      ∃ (m : Int),
                        f g h k -
                            ObeliskV6.Bridges.QuaternionClass.δ2 ObeliskV6.Bridges.QuaternionShaThree.gm
                              ObeliskV6.Bridges.QuaternionShaThree.one η g h k =
                          (↑m : Rat))
-/
#guard_msgs in
#check ObeliskV6.Bridges.QuaternionShaExact.sha_three_exact
