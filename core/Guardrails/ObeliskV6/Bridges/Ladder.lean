import ObeliskV6.Bridges.Ladder

/-! # Guard entries for `ObeliskV6.Bridges.Ladder`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.Ladder — `ObeliskV6/Bridges/Ladder.lean` -/

/--
info: def ObeliskV6.Bridges.Ladder.xLab : ObeliskV6.Forms.CodePair.W :=
[0, 0, 1, 1]
-/
#guard_msgs in
#print ObeliskV6.Bridges.Ladder.xLab

/--
info: def ObeliskV6.Bridges.Ladder.zLab : ObeliskV6.Forms.CodePair.W :=
[0, 2, 0, 2]
-/
#guard_msgs in
#print ObeliskV6.Bridges.Ladder.zLab

/--
info: def ObeliskV6.Bridges.Ladder.lab : ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Forms.CodePair.W :=
fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
  ObeliskV6.Forms.CodePair.addW
    (ObeliskV6.Forms.CodePair.smul (ObeliskV6.Cocycles.Z2xZ2.v a.fst).toNat ObeliskV6.Bridges.Ladder.xLab)
    (ObeliskV6.Forms.CodePair.smul (ObeliskV6.Cocycles.Z2xZ2.v a.snd).toNat ObeliskV6.Bridges.Ladder.zLab)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Ladder.lab

/--
info: 'ObeliskV6.Bridges.Ladder.junction_is_pauli' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Ladder.junction_is_pauli

/--
info: ObeliskV6.Bridges.Ladder.junction_is_pauli :
  (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
      ObeliskV6.Cocycles.Z2xZ2.allG.all fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
        decide
          ((↑(ObeliskV6.Forms.CodePair.beta (ObeliskV6.Bridges.Ladder.lab a) (ObeliskV6.Bridges.Ladder.lab b)) : Int) =
            2 * ((ObeliskV6.Bridges.SignedWords.omega a b + ObeliskV6.Bridges.SignedWords.omega b a) % 2))) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.Ladder.junction_is_pauli

/--
info: def ObeliskV6.Bridges.Ladder.Rung : ObeliskV6.Fusion.FusionRing → Nat → Nat → Bool :=
fun (F : ObeliskV6.Fusion.FusionRing) (a n : Nat) =>
  F.outcomes a (F.dual a) == n &&
    ObeliskV6.Fusion.allTo F.size fun (c : Nat) =>
      F.N a (F.dual a) c == 0 || F.N a (F.dual a) c == 1 && F.outcomes c (F.dual c) == 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.Ladder.Rung

/--
info: 'ObeliskV6.Bridges.Ladder.rung_rings' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Ladder.rung_rings

/--
info: ObeliskV6.Bridges.Ladder.rung_rings :
  ObeliskV6.Bridges.Ladder.Rung ObeliskV6.Fusion.ising 2 2 = true ∧
    ObeliskV6.Bridges.Ladder.Rung ObeliskV6.Fusion.ty3 3 3 = true ∧
      ObeliskV6.Bridges.Ladder.Rung ObeliskV6.Fusion.tyKlein 4 4 = true ∧
        ObeliskV6.Bridges.Ladder.Rung ObeliskV6.Fusion.ty4 4 4 = true ∧
          ObeliskV6.Bridges.Ladder.Rung ObeliskV6.Fusion.ty5 5 5 = true ∧
            (∀ (n : Nat), n < 6 → ObeliskV6.Bridges.Ladder.Rung ObeliskV6.Fusion.fib 1 n = false) ∧
              ∀ (n : Nat), n < 6 → ObeliskV6.Bridges.Ladder.Rung ObeliskV6.Fusion.repS3 2 n = false
-/
#guard_msgs in
#check ObeliskV6.Bridges.Ladder.rung_rings

/--
info: structure ObeliskV6.Bridges.Ladder.M2 : Type
number of parameters: 0
fields:
  ObeliskV6.Bridges.Ladder.M2.a : Int
  ObeliskV6.Bridges.Ladder.M2.b : Int
  ObeliskV6.Bridges.Ladder.M2.c : Int
  ObeliskV6.Bridges.Ladder.M2.d : Int
constructor:
  ObeliskV6.Bridges.Ladder.M2.mk (a b c d : Int) : ObeliskV6.Bridges.Ladder.M2
-/
#guard_msgs in
#print ObeliskV6.Bridges.Ladder.M2

/--
info: def ObeliskV6.Bridges.Ladder.mul : ObeliskV6.Bridges.Ladder.M2 →
  ObeliskV6.Bridges.Ladder.M2 → ObeliskV6.Bridges.Ladder.M2 :=
fun (P Q : ObeliskV6.Bridges.Ladder.M2) =>
  { a := P.a * Q.a + P.b * Q.c, b := P.a * Q.b + P.b * Q.d, c := P.c * Q.a + P.d * Q.c, d := P.c * Q.b + P.d * Q.d }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Ladder.mul

/--
info: def ObeliskV6.Bridges.Ladder.sub : ObeliskV6.Bridges.Ladder.M2 →
  ObeliskV6.Bridges.Ladder.M2 → ObeliskV6.Bridges.Ladder.M2 :=
fun (P Q : ObeliskV6.Bridges.Ladder.M2) => { a := P.a - Q.a, b := P.b - Q.b, c := P.c - Q.c, d := P.d - Q.d }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Ladder.sub

/--
info: def ObeliskV6.Bridges.Ladder.plus : ObeliskV6.Bridges.Ladder.M2 →
  ObeliskV6.Bridges.Ladder.M2 → ObeliskV6.Bridges.Ladder.M2 :=
fun (P Q : ObeliskV6.Bridges.Ladder.M2) => { a := P.a + Q.a, b := P.b + Q.b, c := P.c + Q.c, d := P.d + Q.d }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Ladder.plus

/--
info: def ObeliskV6.Bridges.Ladder.br : ObeliskV6.Bridges.Ladder.M2 →
  ObeliskV6.Bridges.Ladder.M2 → ObeliskV6.Bridges.Ladder.M2 :=
fun (P Q : ObeliskV6.Bridges.Ladder.M2) =>
  ObeliskV6.Bridges.Ladder.sub (ObeliskV6.Bridges.Ladder.mul P Q) (ObeliskV6.Bridges.Ladder.mul Q P)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Ladder.br

/--
info: def ObeliskV6.Bridges.Ladder.tr : ObeliskV6.Bridges.Ladder.M2 → Int :=
fun (P : ObeliskV6.Bridges.Ladder.M2) => P.a + P.d
-/
#guard_msgs in
#print ObeliskV6.Bridges.Ladder.tr

/--
info: def ObeliskV6.Bridges.Ladder.zero2 : ObeliskV6.Bridges.Ladder.M2 :=
{ a := 0, b := 0, c := 0, d := 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Ladder.zero2

/--
info: def ObeliskV6.Bridges.Ladder.one2 : ObeliskV6.Bridges.Ladder.M2 :=
{ a := 1, b := 0, c := 0, d := 1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Ladder.one2

/--
info: def ObeliskV6.Bridges.Ladder.tl : Int → Int → Int → ObeliskV6.Bridges.Ladder.M2 :=
fun (x z t : Int) => { a := x, b := z - t, c := z + t, d := -x }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Ladder.tl

/--
info: 'ObeliskV6.Bridges.Ladder.jacobi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Ladder.jacobi

/--
info: ObeliskV6.Bridges.Ladder.jacobi (A B C : ObeliskV6.Bridges.Ladder.M2) :
  ObeliskV6.Bridges.Ladder.plus
      (ObeliskV6.Bridges.Ladder.plus (ObeliskV6.Bridges.Ladder.br A (ObeliskV6.Bridges.Ladder.br B C))
        (ObeliskV6.Bridges.Ladder.br B (ObeliskV6.Bridges.Ladder.br C A)))
      (ObeliskV6.Bridges.Ladder.br C (ObeliskV6.Bridges.Ladder.br A B)) =
    ObeliskV6.Bridges.Ladder.zero2
-/
#guard_msgs in
#check ObeliskV6.Bridges.Ladder.jacobi

/--
info: 'ObeliskV6.Bridges.Ladder.triple_is_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Ladder.triple_is_det

/--
info: ObeliskV6.Bridges.Ladder.triple_is_det (x1 z1 t1 x2 z2 t2 x3 z3 t3 : Int) :
  ObeliskV6.Bridges.Ladder.tr
      (ObeliskV6.Bridges.Ladder.mul (ObeliskV6.Bridges.Ladder.tl x1 z1 t1)
        (ObeliskV6.Bridges.Ladder.br (ObeliskV6.Bridges.Ladder.tl x2 z2 t2) (ObeliskV6.Bridges.Ladder.tl x3 z3 t3))) =
    4 * (x1 * (z2 * t3 - t2 * z3) - z1 * (x2 * t3 - t2 * x3) + t1 * (x2 * z3 - z2 * x3))
-/
#guard_msgs in
#check ObeliskV6.Bridges.Ladder.triple_is_det

/--
info: 'ObeliskV6.Bridges.Ladder.star_triple_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Ladder.star_triple_zero

/--
info: ObeliskV6.Bridges.Ladder.star_triple_zero (a1 b1 a2 b2 a3 b3 : Int) :
  ObeliskV6.Bridges.Ladder.tr
      (ObeliskV6.Bridges.Ladder.mul { a := a1, b := b1, c := 0, d := -a1 }
        (ObeliskV6.Bridges.Ladder.br { a := a2, b := b2, c := 0, d := -a2 } { a := a3, b := b3, c := 0, d := -a3 })) =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Ladder.star_triple_zero

/--
info: def ObeliskV6.Bridges.Ladder.tA : ObeliskV6.Bridges.Ladder.M2 :=
{ a := 1, b := 0, c := 0, d := -1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Ladder.tA

/--
info: def ObeliskV6.Bridges.Ladder.tB : ObeliskV6.Bridges.Ladder.M2 :=
{ a := 1, b := 0, c := 2, d := -1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Ladder.tB

/--
info: def ObeliskV6.Bridges.Ladder.tC : ObeliskV6.Bridges.Ladder.M2 :=
{ a := -1, b := 2, c := 0, d := 1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Ladder.tC

/--
info: 'ObeliskV6.Bridges.Ladder.triangle' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Ladder.triangle

/--
info: ObeliskV6.Bridges.Ladder.triangle :
  ObeliskV6.Bridges.Ladder.mul ObeliskV6.Bridges.Ladder.tA ObeliskV6.Bridges.Ladder.tA = ObeliskV6.Bridges.Ladder.one2 ∧
    ObeliskV6.Bridges.Ladder.mul ObeliskV6.Bridges.Ladder.tB ObeliskV6.Bridges.Ladder.tB =
        ObeliskV6.Bridges.Ladder.one2 ∧
      ObeliskV6.Bridges.Ladder.mul ObeliskV6.Bridges.Ladder.tC ObeliskV6.Bridges.Ladder.tC =
          ObeliskV6.Bridges.Ladder.one2 ∧
        ObeliskV6.Bridges.Ladder.br ObeliskV6.Bridges.Ladder.tA ObeliskV6.Bridges.Ladder.tB ≠
            ObeliskV6.Bridges.Ladder.zero2 ∧
          ObeliskV6.Bridges.Ladder.mul
                (ObeliskV6.Bridges.Ladder.br ObeliskV6.Bridges.Ladder.tA ObeliskV6.Bridges.Ladder.tB)
                (ObeliskV6.Bridges.Ladder.br ObeliskV6.Bridges.Ladder.tA ObeliskV6.Bridges.Ladder.tB) =
              ObeliskV6.Bridges.Ladder.zero2 ∧
            ObeliskV6.Bridges.Ladder.br ObeliskV6.Bridges.Ladder.tB ObeliskV6.Bridges.Ladder.tC ≠
                ObeliskV6.Bridges.Ladder.zero2 ∧
              ObeliskV6.Bridges.Ladder.mul
                    (ObeliskV6.Bridges.Ladder.br ObeliskV6.Bridges.Ladder.tB ObeliskV6.Bridges.Ladder.tC)
                    (ObeliskV6.Bridges.Ladder.br ObeliskV6.Bridges.Ladder.tB ObeliskV6.Bridges.Ladder.tC) =
                  ObeliskV6.Bridges.Ladder.zero2 ∧
                ObeliskV6.Bridges.Ladder.br ObeliskV6.Bridges.Ladder.tC ObeliskV6.Bridges.Ladder.tA ≠
                    ObeliskV6.Bridges.Ladder.zero2 ∧
                  ObeliskV6.Bridges.Ladder.mul
                        (ObeliskV6.Bridges.Ladder.br ObeliskV6.Bridges.Ladder.tC ObeliskV6.Bridges.Ladder.tA)
                        (ObeliskV6.Bridges.Ladder.br ObeliskV6.Bridges.Ladder.tC ObeliskV6.Bridges.Ladder.tA) =
                      ObeliskV6.Bridges.Ladder.zero2 ∧
                    ObeliskV6.Bridges.Ladder.tr
                        (ObeliskV6.Bridges.Ladder.mul ObeliskV6.Bridges.Ladder.tA
                          (ObeliskV6.Bridges.Ladder.br ObeliskV6.Bridges.Ladder.tB ObeliskV6.Bridges.Ladder.tC)) =
                      -8
-/
#guard_msgs in
#check ObeliskV6.Bridges.Ladder.triangle
