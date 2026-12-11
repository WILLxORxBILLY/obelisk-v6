import ObeliskV6.Fusion.CrossingPowers

/-! # Guard entries for `ObeliskV6.Fusion.CrossingPowers`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Fusion.CrossingPowers — `core/ObeliskV6/Fusion/CrossingPowers.lean` -/

/--
info: 'ObeliskV6.Fusion.CrossingPowers.hecke' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.CrossingPowers.hecke

/--
info: ObeliskV6.Fusion.CrossingPowers.hecke {α : Type} [Lean.Grind.CommRing α] {A B : α} (hAB : A * B = 1) :
  ObeliskV6.Fusion.Crossing.Two.mul (ObeliskV6.Fusion.Crossing.loop A B) (ObeliskV6.Fusion.Crossing.cross A B)
      (ObeliskV6.Fusion.Crossing.cross A B) =
    { one := (A - B * B * B) * A + B * B, e := (A - B * B * B) * B }
-/
#guard_msgs in
#check ObeliskV6.Fusion.CrossingPowers.hecke

/--
info: def ObeliskV6.Fusion.CrossingPowers.crossPow : {α : Type} →
  [Lean.Grind.CommRing α] → α → α → Nat → ObeliskV6.Fusion.Crossing.Two α :=
fun {α : Type} [Lean.Grind.CommRing α] (A B : α) (x : Nat) =>
  Nat.brecOn x (ObeliskV6.Fusion.CrossingPowers.crossPow._f A B)
-/
#guard_msgs in
#print ObeliskV6.Fusion.CrossingPowers.crossPow

/--
info: 'ObeliskV6.Fusion.CrossingPowers.crossPow_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.CrossingPowers.crossPow_one

/--
info: ObeliskV6.Fusion.CrossingPowers.crossPow_one {α : Type} [Lean.Grind.CommRing α] (A B : α) (k : Nat) :
  (ObeliskV6.Fusion.CrossingPowers.crossPow A B k).one = A ^ k
-/
#guard_msgs in
#check ObeliskV6.Fusion.CrossingPowers.crossPow_one

/--
info: 'ObeliskV6.Fusion.CrossingPowers.crossPow_e' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.CrossingPowers.crossPow_e

/--
info: ObeliskV6.Fusion.CrossingPowers.crossPow_e {α : Type} [Lean.Grind.CommRing α] {A B : α} (hAB : A * B = 1) (k : Nat) :
  -ObeliskV6.Fusion.Crossing.loop A B * (ObeliskV6.Fusion.CrossingPowers.crossPow A B k).e = A ^ k - (-(B * B * B)) ^ k
-/
#guard_msgs in
#check ObeliskV6.Fusion.CrossingPowers.crossPow_e

/--
info: 'ObeliskV6.Fusion.CrossingPowers.reflection_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.CrossingPowers.reflection_sq

/--
info: ObeliskV6.Fusion.CrossingPowers.reflection_sq {α : Type} [Lean.Grind.CommRing α] (d : α) :
  ObeliskV6.Fusion.Crossing.Two.mul d { one := d, e := -2 } { one := d, e := -2 } = { one := d * d, e := 0 }
-/
#guard_msgs in
#check ObeliskV6.Fusion.CrossingPowers.reflection_sq

/--
info: 'ObeliskV6.Fusion.CrossingPowers.ising_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.CrossingPowers.ising_square

/--
info: ObeliskV6.Fusion.CrossingPowers.ising_square {α : Type} [Lean.Grind.CommRing α] {A B : α} (hAB : A * B = 1)
  (h8 : B * B * B * B * B * B * B * B = -1) :
  ObeliskV6.Fusion.Crossing.loop A B * (ObeliskV6.Fusion.CrossingPowers.crossPow A B 2).one =
      A * A * ObeliskV6.Fusion.Crossing.loop A B ∧
    ObeliskV6.Fusion.Crossing.loop A B * (ObeliskV6.Fusion.CrossingPowers.crossPow A B 2).e = A * A * -2
-/
#guard_msgs in
#check ObeliskV6.Fusion.CrossingPowers.ising_square

/--
info: 'ObeliskV6.Fusion.CrossingPowers.ising_fourth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.CrossingPowers.ising_fourth

/--
info: ObeliskV6.Fusion.CrossingPowers.ising_fourth {α : Type} [Lean.Grind.CommRing α] {A B : α} (hAB : A * B = 1)
  (h8 : B * B * B * B * B * B * B * B = -1) :
  ObeliskV6.Fusion.CrossingPowers.crossPow A B 4 = { one := A * A * A * A, e := 0 }
-/
#guard_msgs in
#check ObeliskV6.Fusion.CrossingPowers.ising_fourth

/--
info: 'ObeliskV6.Fusion.CrossingPowers.fibonacci_fifth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.CrossingPowers.fibonacci_fifth

/--
info: ObeliskV6.Fusion.CrossingPowers.fibonacci_fifth {α : Type} [Lean.Grind.CommRing α] {A B : α} (hAB : A * B = 1)
  (h20 : B * B * B * B * B * B * B * B * B * B * B * B * B * B * B * B * B * B * B * B = 1) :
  ObeliskV6.Fusion.Crossing.loop A B * (ObeliskV6.Fusion.CrossingPowers.crossPow A B 5).one =
      A * A * A * A * A * ObeliskV6.Fusion.Crossing.loop A B ∧
    ObeliskV6.Fusion.Crossing.loop A B * (ObeliskV6.Fusion.CrossingPowers.crossPow A B 5).e = A * A * A * A * A * -2
-/
#guard_msgs in
#check ObeliskV6.Fusion.CrossingPowers.fibonacci_fifth

/--
info: 'ObeliskV6.Fusion.CrossingPowers.three_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.CrossingPowers.three_square

/--
info: ObeliskV6.Fusion.CrossingPowers.three_square {α : Type} [Lean.Grind.CommRing α] {A B : α} (hAB : A * B = 1)
  (h8 : B * B * B * B * B * B * B * B = -1) :
  ObeliskV6.Fusion.Crossing.Three.mul (ObeliskV6.Fusion.Crossing.loop A B) (ObeliskV6.Fusion.Crossing.sigma1 A B)
        (ObeliskV6.Fusion.Crossing.sigma1 A B) =
      { one := A * A, e1 := 1 - B * B * B * B, e2 := 0, e12 := 0, e21 := 0 } ∧
    ObeliskV6.Fusion.Crossing.Three.mul (ObeliskV6.Fusion.Crossing.loop A B) (ObeliskV6.Fusion.Crossing.sigma2 A B)
          (ObeliskV6.Fusion.Crossing.sigma2 A B) =
        { one := A * A, e1 := 0, e2 := 1 - B * B * B * B, e12 := 0, e21 := 0 } ∧
      ObeliskV6.Fusion.Crossing.loop A B * (1 - B * B * B * B) = A * A * -2
-/
#guard_msgs in
#check ObeliskV6.Fusion.CrossingPowers.three_square
