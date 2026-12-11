import ObeliskV6.Bridges.SignedCycleHolonomy

/-! # Guard entries for `ObeliskV6.Bridges.SignedCycleHolonomy`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.SignedCycleHolonomy — `core/ObeliskV6/Bridges/SignedCycleHolonomy.lean` -/

/--
info: 'ObeliskV6.Bridges.SignedCycleHolonomy.square_tested' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SignedCycleHolonomy.square_tested

/--
info: ObeliskV6.Bridges.SignedCycleHolonomy.square_tested {R : Type} [Lean.Grind.Ring R] (U : Nat → R) (s : R)
  (hs : ∀ (x : R), s * x = x * s) (h1 : U 1 * U 1 = 1) (h3 : U 3 * U 3 = 1)
  (h13 : ObeliskV6.Forms.SignedCycle.A U 1 3 = 0) (l1 : s * U 2 = U 1 + U 3) (l2 : s * U 4 = U 3 - U 1) :
  s * ObeliskV6.Forms.SignedCycle.A U 1 2 = 2 ∧
    s * ObeliskV6.Forms.SignedCycle.A U 2 3 = 2 ∧
      s * ObeliskV6.Forms.SignedCycle.A U 3 4 = 2 ∧ s * ObeliskV6.Forms.SignedCycle.A U 1 4 = -2
-/
#guard_msgs in
#check ObeliskV6.Bridges.SignedCycleHolonomy.square_tested

/--
info: 'ObeliskV6.Bridges.SignedCycleHolonomy.rotation_closes_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SignedCycleHolonomy.rotation_closes_square

/--
info: ObeliskV6.Bridges.SignedCycleHolonomy.rotation_closes_square {R : Type} [Lean.Grind.Ring R] (x : Nat → R) (s : R)
  (hss : s * s = 2) (hrec : ∀ (k : Nat), s * x (k + 1) = x k + x (k + 2)) (k : Nat) : x (k + 4) = -x k
-/
#guard_msgs in
#check ObeliskV6.Bridges.SignedCycleHolonomy.rotation_closes_square

/--
info: 'ObeliskV6.Bridges.SignedCycleHolonomy.rotation_closes_triangle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SignedCycleHolonomy.rotation_closes_triangle

/--
info: ObeliskV6.Bridges.SignedCycleHolonomy.rotation_closes_triangle {R : Type} [Lean.Grind.Ring R] (x : Nat → R)
  (hrec : ∀ (k : Nat), x (k + 1) = x k + x (k + 2)) (k : Nat) : x (k + 3) = -x k
-/
#guard_msgs in
#check ObeliskV6.Bridges.SignedCycleHolonomy.rotation_closes_triangle

/--
info: 'ObeliskV6.Bridges.SignedCycleHolonomy.cycle_closes_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SignedCycleHolonomy.cycle_closes_triangle

/--
info: ObeliskV6.Bridges.SignedCycleHolonomy.cycle_closes_triangle {R : Type} [Lean.Grind.Ring R] (U : Nat → R)
  (hsat : U 2 = U 1 + U 3) (hnext : U 3 = U 2 + U 4) : U 4 = -U 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.SignedCycleHolonomy.cycle_closes_triangle

/--
info: 'ObeliskV6.Bridges.SignedCycleHolonomy.cycle_closes_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SignedCycleHolonomy.cycle_closes_square

/--
info: ObeliskV6.Bridges.SignedCycleHolonomy.cycle_closes_square {R : Type} [Lean.Grind.Ring R] (U : Nat → R) (s : R)
  (l2 : s * U 4 = U 3 - U 1) (hnext : s * U 4 = U 3 + U 5) : U 5 = -U 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.SignedCycleHolonomy.cycle_closes_square

/--
info: 'ObeliskV6.Bridges.SignedCycleHolonomy.square_recursion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SignedCycleHolonomy.square_recursion

/--
info: ObeliskV6.Bridges.SignedCycleHolonomy.square_recursion {R : Type} [Lean.Grind.Ring R] (U : Nat → R) (s : R)
  (hss : s * s = 2) (two : ∀ (x y : R), x + x = y + y → x = y) (l1 : s * U 2 = U 1 + U 3) (l2 : s * U 4 = U 3 - U 1) :
  s * U 3 = U 2 + U 4
-/
#guard_msgs in
#check ObeliskV6.Bridges.SignedCycleHolonomy.square_recursion

/--
info: def ObeliskV6.Bridges.SignedCycleHolonomy.pInf : Obelisk.ExteriorField.Port Rat :=
{ u := 1, v := 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SignedCycleHolonomy.pInf

/--
info: def ObeliskV6.Bridges.SignedCycleHolonomy.pZero : Obelisk.ExteriorField.Port Rat :=
{ u := 0, v := 1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SignedCycleHolonomy.pZero

/--
info: def ObeliskV6.Bridges.SignedCycleHolonomy.pOne : Obelisk.ExteriorField.Port Rat :=
{ u := 1, v := 1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SignedCycleHolonomy.pOne

/--
info: def ObeliskV6.Bridges.SignedCycleHolonomy.pMinus : Obelisk.ExteriorField.Port Rat :=
{ u := 1, v := -1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SignedCycleHolonomy.pMinus

/--
info: 'ObeliskV6.Bridges.SignedCycleHolonomy.dualities_flat_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SignedCycleHolonomy.dualities_flat_square

/--
info: ObeliskV6.Bridges.SignedCycleHolonomy.dualities_flat_square (v : Obelisk.ExteriorField.Port Rat) :
  ObeliskV6.Bridges.PortTransport.squareHol ObeliskV6.Bridges.SignedCycleHolonomy.pInf
      ObeliskV6.Bridges.SignedCycleHolonomy.pOne ObeliskV6.Bridges.SignedCycleHolonomy.pZero
      ObeliskV6.Bridges.SignedCycleHolonomy.pMinus v =
    ObeliskV6.Bridges.PortTransport.negP v
-/
#guard_msgs in
#check ObeliskV6.Bridges.SignedCycleHolonomy.dualities_flat_square

/--
info: def ObeliskV6.Bridges.SignedCycleHolonomy.ip : ObeliskV6.Forms.Gauss.GQ →
  ObeliskV6.Forms.Gauss.GQ → ObeliskV6.Forms.Gauss.GQ → ObeliskV6.Forms.Gauss.GQ → ObeliskV6.Forms.Gauss.GQ :=
fun (v1 v2 w1 w2 : ObeliskV6.Forms.Gauss.GQ) => v1.conj * w1 + v2.conj * w2
-/
#guard_msgs in
#print ObeliskV6.Bridges.SignedCycleHolonomy.ip

/--
info: 'ObeliskV6.Bridges.SignedCycleHolonomy.gram_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SignedCycleHolonomy.gram_two

/--
info: ObeliskV6.Bridges.SignedCycleHolonomy.gram_two (a1 a2 b1 b2 c1 c2 : ObeliskV6.Forms.Gauss.GQ) :
  have g12 := ObeliskV6.Bridges.SignedCycleHolonomy.ip a1 a2 b1 b2;
  have g23 := ObeliskV6.Bridges.SignedCycleHolonomy.ip b1 b2 c1 c2;
  have g31 := ObeliskV6.Bridges.SignedCycleHolonomy.ip c1 c2 a1 a2;
  have n1 := a1.normSq + a2.normSq;
  have n2 := b1.normSq + b2.normSq;
  have n3 := c1.normSq + c2.normSq;
  n1 * n2 * n3 + 2 * (g12 * g23 * g31).re - n1 * g23.normSq - n2 * g31.normSq - n3 * g12.normSq = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.SignedCycleHolonomy.gram_two

/--
info: 'ObeliskV6.Bridges.SignedCycleHolonomy.fair_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SignedCycleHolonomy.fair_triangle

/--
info: ObeliskV6.Bridges.SignedCycleHolonomy.fair_triangle (a1 a2 b1 b2 c1 c2 : ObeliskV6.Forms.Gauss.GQ)
  (f12 :
    2 * (ObeliskV6.Bridges.SignedCycleHolonomy.ip a1 a2 b1 b2).normSq =
      (a1.normSq + a2.normSq) * (b1.normSq + b2.normSq))
  (f23 :
    2 * (ObeliskV6.Bridges.SignedCycleHolonomy.ip b1 b2 c1 c2).normSq =
      (b1.normSq + b2.normSq) * (c1.normSq + c2.normSq))
  (f31 :
    2 * (ObeliskV6.Bridges.SignedCycleHolonomy.ip c1 c2 a1 a2).normSq =
      (c1.normSq + c2.normSq) * (a1.normSq + a2.normSq)) :
  have B :=
    ObeliskV6.Bridges.SignedCycleHolonomy.ip a1 a2 b1 b2 * ObeliskV6.Bridges.SignedCycleHolonomy.ip b1 b2 c1 c2 *
      ObeliskV6.Bridges.SignedCycleHolonomy.ip c1 c2 a1 a2;
  4 * B.re = (a1.normSq + a2.normSq) * (b1.normSq + b2.normSq) * (c1.normSq + c2.normSq) ∧ 2 * (B.re * B.re) = B.normSq
-/
#guard_msgs in
#check ObeliskV6.Bridges.SignedCycleHolonomy.fair_triangle

/--
info: 'ObeliskV6.Bridges.SignedCycleHolonomy.fair_example' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SignedCycleHolonomy.fair_example

/--
info: ObeliskV6.Bridges.SignedCycleHolonomy.fair_example :
  ObeliskV6.Bridges.SignedCycleHolonomy.ip 1 0 1 1 *
        ObeliskV6.Bridges.SignedCycleHolonomy.ip 1 1 1 ObeliskV6.Forms.Gauss.GQ.I *
      ObeliskV6.Bridges.SignedCycleHolonomy.ip 1 ObeliskV6.Forms.Gauss.GQ.I 1 0 =
    { re := 1, im := 1 }
-/
#guard_msgs in
#check ObeliskV6.Bridges.SignedCycleHolonomy.fair_example
