import Obelisk.Readings.Games.Triangle

/-! # Guard entries for `Obelisk.Readings.Games.Triangle`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Games.Triangle — `Obelisk/Readings/Games/Triangle.lean` -/

/--
info: structure Obelisk.Games.TL (α : Type) : Type
number of parameters: 1
fields:
  Obelisk.Games.TL.a : α
  Obelisk.Games.TL.b : α
  Obelisk.Games.TL.c : α
constructor:
  Obelisk.Games.TL.mk {α : Type} (a b c : α) : Obelisk.Games.TL α
-/
#guard_msgs in
#print Obelisk.Games.TL

/--
info: def Obelisk.Games.el : {α : Type} → [Lean.Grind.CommRing α] → Obelisk.ExteriorField.Excitation α → Obelisk.Games.TL α :=
fun {α : Type} [Lean.Grind.CommRing α] (E : Obelisk.ExteriorField.Excitation α) =>
  { a := -(E.p.u * E.q.v + E.q.u * E.p.v), b := 2 * E.p.u * E.q.u, c := -(2 * E.p.v * E.q.v) }
-/
#guard_msgs in
#print Obelisk.Games.el

/--
info: def Obelisk.Games.comm : {α : Type} →
  [Lean.Grind.CommRing α] → Obelisk.Games.TL α → Obelisk.Games.TL α → Obelisk.Games.TL α :=
fun {α : Type} [Lean.Grind.CommRing α] (A B : Obelisk.Games.TL α) =>
  { a := A.b * B.c - A.c * B.b, b := 2 * (A.a * B.b - A.b * B.a), c := 2 * (A.c * B.a - A.a * B.c) }
-/
#guard_msgs in
#print Obelisk.Games.comm

/--
info: def Obelisk.Games.trMul : {α : Type} → [Lean.Grind.CommRing α] → Obelisk.Games.TL α → Obelisk.Games.TL α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (A N : Obelisk.Games.TL α) => 2 * A.a * N.a + A.b * N.c + A.c * N.b
-/
#guard_msgs in
#print Obelisk.Games.trMul

/--
info: def Obelisk.Games.triple : {α : Type} →
  [Lean.Grind.CommRing α] → Obelisk.Games.TL α → Obelisk.Games.TL α → Obelisk.Games.TL α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (A B C : Obelisk.Games.TL α) => Obelisk.Games.trMul A (Obelisk.Games.comm B C)
-/
#guard_msgs in
#print Obelisk.Games.triple

/--
info: 'Obelisk.Games.triple_cyclic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.triple_cyclic

/--
info: Obelisk.Games.triple_cyclic {α : Type} [Lean.Grind.CommRing α] (A B C : Obelisk.Games.TL α) :
  Obelisk.Games.triple B C A = Obelisk.Games.triple A B C
-/
#guard_msgs in
#check Obelisk.Games.triple_cyclic

/--
info: 'Obelisk.Games.triple_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.triple_swap

/--
info: Obelisk.Games.triple_swap {α : Type} [Lean.Grind.CommRing α] (A B C : Obelisk.Games.TL α) :
  Obelisk.Games.triple A C B = -Obelisk.Games.triple A B C
-/
#guard_msgs in
#check Obelisk.Games.triple_swap

/--
info: 'Obelisk.Games.el_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.el_flip

/--
info: Obelisk.Games.el_flip {α : Type} [Lean.Grind.CommRing α] (p q : Obelisk.ExteriorField.Port α) :
  Obelisk.Games.el { p := q, q := p } = Obelisk.Games.el { p := p, q := q }
-/
#guard_msgs in
#check Obelisk.Games.el_flip

/--
info: 'Obelisk.Games.triple_star' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.triple_star

/--
info: Obelisk.Games.triple_star {α : Type} [Lean.Grind.CommRing α] (a b c d : Obelisk.ExteriorField.Port α) :
  Obelisk.Games.triple (Obelisk.Games.el { p := a, q := b }) (Obelisk.Games.el { p := a, q := c })
      (Obelisk.Games.el { p := a, q := d }) =
    0
-/
#guard_msgs in
#check Obelisk.Games.triple_star

/--
info: 'Obelisk.Games.triple_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.triple_triangle

/--
info: Obelisk.Games.triple_triangle {α : Type} [Lean.Grind.CommRing α] (a b c : Obelisk.ExteriorField.Port α) :
  Obelisk.Games.triple (Obelisk.Games.el { p := a, q := b }) (Obelisk.Games.el { p := b, q := c })
      (Obelisk.Games.el { p := c, q := a }) =
    -8 * (Obelisk.ExteriorField.bracket a b * Obelisk.ExteriorField.bracket b c * Obelisk.ExteriorField.bracket c a)
-/
#guard_msgs in
#check Obelisk.Games.triple_triangle

/--
info: 'Obelisk.Games.triangle_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.triangle_ne_zero

/--
info: Obelisk.Games.triangle_ne_zero (a b c : Obelisk.ExteriorField.Port Rat) (hab : Obelisk.ExteriorField.bracket a b ≠ 0)
  (hbc : Obelisk.ExteriorField.bracket b c ≠ 0) (hca : Obelisk.ExteriorField.bracket c a ≠ 0) :
  Obelisk.Games.triple (Obelisk.Games.el { p := a, q := b }) (Obelisk.Games.el { p := b, q := c })
      (Obelisk.Games.el { p := c, q := a }) ≠
    0
-/
#guard_msgs in
#check Obelisk.Games.triangle_ne_zero

/--
info: def Obelisk.Games.rpsQ : Nat → Nat → Rat :=
fun (i j : Nat) => if j = (i + 1) % 3 then -1 else if i = (j + 1) % 3 then 1 else 0
-/
#guard_msgs in
#print Obelisk.Games.rpsQ

/--
info: 'Obelisk.Games.cyc_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.cyc_three

/--
info: Obelisk.Games.cyc_three (G : Nat → Nat → Rat) (h : ∀ (i j : Nat), G i j + G j i = 0) (i j : Nat) (hi : i < 3)
  (hj : j < 3) : Obelisk.Games.cyc 3 G i j = -(Obelisk.Games.triangle G 0 1 2 / 3) * Obelisk.Games.rpsQ i j
-/
#guard_msgs in
#check Obelisk.Games.cyc_three

/--
info: def Obelisk.Games.medium : {α : Type} →
  [Lean.Grind.CommRing α] →
    Obelisk.Games.TL α → Obelisk.Games.TL α → Obelisk.Games.TL α → Obelisk.Games.Table (Fin 3) α :=
fun {α : Type} [Lean.Grind.CommRing α] (X Y Z : Obelisk.Games.TL α) (i j : Fin 3) =>
  match (↑i : Nat), (↑j : Nat) with
  | 0, 1 => Obelisk.Games.triple X Y Z
  | 1, 0 => -Obelisk.Games.triple X Y Z
  | 1, 2 => Obelisk.Games.triple Y Z X
  | 2, 1 => -Obelisk.Games.triple Y Z X
  | 2, 0 => Obelisk.Games.triple Z X Y
  | 0, 2 => -Obelisk.Games.triple Z X Y
  | x, x_1 => 0
-/
#guard_msgs in
#print Obelisk.Games.medium

/--
info: 'Obelisk.Games.medium_zeroSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.medium_zeroSum

/--
info: Obelisk.Games.medium_zeroSum {α : Type} [Lean.Grind.CommRing α] (X Y Z : Obelisk.Games.TL α) :
  Obelisk.Games.ZeroSum (Obelisk.Games.medium X Y Z)
-/
#guard_msgs in
#check Obelisk.Games.medium_zeroSum

/--
info: 'Obelisk.Games.medium_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.medium_triangle

/--
info: Obelisk.Games.medium_triangle {α : Type} [Lean.Grind.CommRing α] (X Y Z : Obelisk.Games.TL α) :
  Obelisk.Games.triangle (Obelisk.Games.medium X Y Z) 0 1 2 = 3 * Obelisk.Games.triple X Y Z
-/
#guard_msgs in
#check Obelisk.Games.medium_triangle

/--
info: 'Obelisk.Games.medium_gradient_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.medium_gradient_iff

/--
info: Obelisk.Games.medium_gradient_iff {α : Type} [Lean.Grind.CommRing α] [Lean.Grind.NoNatZeroDivisors α]
  (X Y Z : Obelisk.Games.TL α) : Obelisk.Games.Gradient (Obelisk.Games.medium X Y Z) ↔ Obelisk.Games.triple X Y Z = 0
-/
#guard_msgs in
#check Obelisk.Games.medium_gradient_iff

/--
info: 'Obelisk.Games.star_gradient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.star_gradient

/--
info: Obelisk.Games.star_gradient {α : Type} [Lean.Grind.CommRing α] [Lean.Grind.NoNatZeroDivisors α]
  (a b c d : Obelisk.ExteriorField.Port α) :
  Obelisk.Games.Gradient
    (Obelisk.Games.medium (Obelisk.Games.el { p := a, q := b }) (Obelisk.Games.el { p := a, q := c })
      (Obelisk.Games.el { p := a, q := d }))
-/
#guard_msgs in
#check Obelisk.Games.star_gradient

/--
info: 'Obelisk.Games.triangle_not_gradient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.triangle_not_gradient

/--
info: Obelisk.Games.triangle_not_gradient (a b c : Obelisk.ExteriorField.Port Rat)
  (hab : Obelisk.ExteriorField.bracket a b ≠ 0) (hbc : Obelisk.ExteriorField.bracket b c ≠ 0)
  (hca : Obelisk.ExteriorField.bracket c a ≠ 0) :
  ¬Obelisk.Games.Gradient
      (Obelisk.Games.medium (Obelisk.Games.el { p := a, q := b }) (Obelisk.Games.el { p := b, q := c })
        (Obelisk.Games.el { p := c, q := a }))
-/
#guard_msgs in
#check Obelisk.Games.triangle_not_gradient
