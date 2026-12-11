import ObeliskV6.Forms.CyclotomicCarry

/-! # Guard entries for `ObeliskV6.Forms.CyclotomicCarry`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.CyclotomicCarry — `core/ObeliskV6/Forms/CyclotomicCarry.lean` -/

/--
info: def ObeliskV6.Forms.CyclotomicCarry.iz : {R : Type} → [Lean.Grind.CommRing R] → R → R :=
fun {R : Type} [Lean.Grind.CommRing R] (ζ : R) => ζ * ζ
-/
#guard_msgs in
#print ObeliskV6.Forms.CyclotomicCarry.iz

/--
info: def ObeliskV6.Forms.CyclotomicCarry.hz : {R : Type} → [Lean.Grind.CommRing R] → R → R :=
fun {R : Type} [Lean.Grind.CommRing R] (ζ : R) => ζ - ζ * ζ * ζ
-/
#guard_msgs in
#print ObeliskV6.Forms.CyclotomicCarry.hz

/--
info: 'ObeliskV6.Forms.CyclotomicCarry.i_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.CyclotomicCarry.i_sq

/--
info: ObeliskV6.Forms.CyclotomicCarry.i_sq {R : Type} [Lean.Grind.CommRing R] (ζ : R) (h4 : ζ * ζ * ζ * ζ = -1) :
  ObeliskV6.Forms.CyclotomicCarry.iz ζ * ObeliskV6.Forms.CyclotomicCarry.iz ζ = -1
-/
#guard_msgs in
#check ObeliskV6.Forms.CyclotomicCarry.i_sq

/--
info: 'ObeliskV6.Forms.CyclotomicCarry.h_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.CyclotomicCarry.h_sq

/--
info: ObeliskV6.Forms.CyclotomicCarry.h_sq {R : Type} [Lean.Grind.CommRing R] (ζ : R) (h4 : ζ * ζ * ζ * ζ = -1) :
  ObeliskV6.Forms.CyclotomicCarry.hz ζ * ObeliskV6.Forms.CyclotomicCarry.hz ζ = 2
-/
#guard_msgs in
#check ObeliskV6.Forms.CyclotomicCarry.h_sq

/--
info: 'ObeliskV6.Forms.CyclotomicCarry.sigma3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.CyclotomicCarry.sigma3

/--
info: ObeliskV6.Forms.CyclotomicCarry.sigma3 {R : Type} [Lean.Grind.CommRing R] (ζ : R) (h4 : ζ * ζ * ζ * ζ = -1) :
  ObeliskV6.Forms.CyclotomicCarry.iz (ζ * ζ * ζ) = -ObeliskV6.Forms.CyclotomicCarry.iz ζ ∧
    ObeliskV6.Forms.CyclotomicCarry.hz (ζ * ζ * ζ) = -ObeliskV6.Forms.CyclotomicCarry.hz ζ
-/
#guard_msgs in
#check ObeliskV6.Forms.CyclotomicCarry.sigma3

/--
info: 'ObeliskV6.Forms.CyclotomicCarry.sigma5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.CyclotomicCarry.sigma5

/--
info: ObeliskV6.Forms.CyclotomicCarry.sigma5 {R : Type} [Lean.Grind.CommRing R] (ζ : R) (h4 : ζ * ζ * ζ * ζ = -1) :
  ObeliskV6.Forms.CyclotomicCarry.iz (ζ * ζ * ζ * ζ * ζ) = ObeliskV6.Forms.CyclotomicCarry.iz ζ ∧
    ObeliskV6.Forms.CyclotomicCarry.hz (ζ * ζ * ζ * ζ * ζ) = -ObeliskV6.Forms.CyclotomicCarry.hz ζ
-/
#guard_msgs in
#check ObeliskV6.Forms.CyclotomicCarry.sigma5

/--
info: 'ObeliskV6.Forms.CyclotomicCarry.sigma7' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.CyclotomicCarry.sigma7

/--
info: ObeliskV6.Forms.CyclotomicCarry.sigma7 {R : Type} [Lean.Grind.CommRing R] (ζ : R) (h4 : ζ * ζ * ζ * ζ = -1) :
  ObeliskV6.Forms.CyclotomicCarry.iz (ζ * ζ * ζ * ζ * ζ * ζ * ζ) = -ObeliskV6.Forms.CyclotomicCarry.iz ζ ∧
    ObeliskV6.Forms.CyclotomicCarry.hz (ζ * ζ * ζ * ζ * ζ * ζ * ζ) = ObeliskV6.Forms.CyclotomicCarry.hz ζ
-/
#guard_msgs in
#check ObeliskV6.Forms.CyclotomicCarry.sigma7

/--
info: def ObeliskV6.Forms.CyclotomicCarry.flipI : Nat → Nat :=
fun (k : Nat) => if k % 8 = 3 ∨ k % 8 = 7 then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Forms.CyclotomicCarry.flipI

/--
info: def ObeliskV6.Forms.CyclotomicCarry.flipH : Nat → Nat :=
fun (k : Nat) => if k % 8 = 3 ∨ k % 8 = 5 then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Forms.CyclotomicCarry.flipH

/--
info: 'ObeliskV6.Forms.CyclotomicCarry.chi8_decomposition' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.CyclotomicCarry.chi8_decomposition

/--
info: ObeliskV6.Forms.CyclotomicCarry.chi8_decomposition (k : Nat) :
  k ∈ [1, 3, 5, 7] →
    (↑k : Int) % 8 = (-1) ^ ObeliskV6.Forms.CyclotomicCarry.flipI k * 5 ^ ObeliskV6.Forms.CyclotomicCarry.flipH k % 8
-/
#guard_msgs in
#check ObeliskV6.Forms.CyclotomicCarry.chi8_decomposition

/--
info: def ObeliskV6.Forms.CyclotomicCarry.sgn : {G : Type} → (G → Int) → G → Int :=
fun {G : Type} (b : G → Int) (g : G) => 1 - 2 * b g
-/
#guard_msgs in
#print ObeliskV6.Forms.CyclotomicCarry.sgn

/--
info: def ObeliskV6.Forms.CyclotomicCarry.chi : {G : Type} → (G → Int) → (G → Int) → G → Int :=
fun {G : Type} (b s : G → Int) (g : G) => ObeliskV6.Forms.CyclotomicCarry.sgn b g * (1 + 4 * s g)
-/
#guard_msgs in
#print ObeliskV6.Forms.CyclotomicCarry.chi

/--
info: def ObeliskV6.Forms.CyclotomicCarry.db : {G : Type} → [Mul G] → (G → Int) → (G → Int) → G → G → Int :=
fun {G : Type} [Mul G] (b K : G → Int) (g h : G) => ObeliskV6.Forms.CyclotomicCarry.sgn b g * K h - K (g * h) + K g
-/
#guard_msgs in
#print ObeliskV6.Forms.CyclotomicCarry.db

/--
info: 'ObeliskV6.Forms.CyclotomicCarry.carry_mod8' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.CyclotomicCarry.carry_mod8

/--
info: ObeliskV6.Forms.CyclotomicCarry.carry_mod8 {G : Type} [Mul G] (b s : G → Int) (hb : ∀ (g : G), b g = 0 ∨ b g = 1)
  (hs : ∀ (g : G), s g = 0 ∨ s g = 1) (K : G → Int)
  (hK : ∀ (g h : G), (K (g * h) - K g - ObeliskV6.Forms.CyclotomicCarry.chi b s g * K h) % 8 = 0) (g h : G) :
  (ObeliskV6.Forms.CyclotomicCarry.db b K g h - 4 * s g * K h) % 8 = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.CyclotomicCarry.carry_mod8

/--
info: 'ObeliskV6.Forms.CyclotomicCarry.carry_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.CyclotomicCarry.carry_parity

/--
info: ObeliskV6.Forms.CyclotomicCarry.carry_parity {G : Type} [Mul G] (b s : G → Int) (hb : ∀ (g : G), b g = 0 ∨ b g = 1)
  (hs : ∀ (g : G), s g = 0 ∨ s g = 1) (K : G → Int)
  (hK : ∀ (g h : G), (K (g * h) - K g - ObeliskV6.Forms.CyclotomicCarry.chi b s g * K h) % 8 = 0) (g h : G) :
  ObeliskV6.Forms.CyclotomicCarry.db b K g h % 4 = 0 ∧
    (ObeliskV6.Forms.CyclotomicCarry.db b K g h / 4 - s g * K h) % 2 = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.CyclotomicCarry.carry_parity

/--
info: 'ObeliskV6.Forms.CyclotomicCarry.carry_lift_change' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.CyclotomicCarry.carry_lift_change

/--
info: ObeliskV6.Forms.CyclotomicCarry.carry_lift_change {G : Type} [Mul G] (b K m : G → Int) (g h : G) :
  ObeliskV6.Forms.CyclotomicCarry.db b (fun (x : G) => K x + 4 * m x) g h =
    ObeliskV6.Forms.CyclotomicCarry.db b K g h + 4 * ObeliskV6.Forms.CyclotomicCarry.db b m g h
-/
#guard_msgs in
#check ObeliskV6.Forms.CyclotomicCarry.carry_lift_change

/--
info: def ObeliskV6.Forms.CyclotomicCarry.d1 : {G : Type} → [Mul G] → (G → Rat) → (G → Rat) → G → G → Rat :=
fun {G : Type} [Mul G] (ε f : G → Rat) (g h : G) => ε g * f h - f (g * h) + f g
-/
#guard_msgs in
#print ObeliskV6.Forms.CyclotomicCarry.d1

/--
info: def ObeliskV6.Forms.CyclotomicCarry.d1u : {G : Type} → [Mul G] → (G → Rat) → G → G → Rat :=
fun {G : Type} [Mul G] (c : G → Rat) (g h : G) => c h - c (g * h) + c g
-/
#guard_msgs in
#print ObeliskV6.Forms.CyclotomicCarry.d1u

/--
info: def ObeliskV6.Forms.CyclotomicCarry.d2 : {G : Type} → [Mul G] → (G → Rat) → (G → G → Rat) → G → G → G → Rat :=
fun {G : Type} [Mul G] (ε : G → Rat) (C : G → G → Rat) (g h k : G) => ε g * C h k - C (g * h) k + C g (h * k) - C g h
-/
#guard_msgs in
#print ObeliskV6.Forms.CyclotomicCarry.d2

/--
info: def ObeliskV6.Forms.CyclotomicCarry.cup11 : {G : Type} → (G → Rat) → (G → Rat) → G → G → Rat :=
fun {G : Type} (f c : G → Rat) (g h : G) => f g * c h
-/
#guard_msgs in
#print ObeliskV6.Forms.CyclotomicCarry.cup11

/--
info: def ObeliskV6.Forms.CyclotomicCarry.cup21 : {G : Type} → (G → G → Rat) → (G → Rat) → G → G → G → Rat :=
fun {G : Type} (W : G → G → Rat) (c : G → Rat) (g h k : G) => W g h * c k
-/
#guard_msgs in
#print ObeliskV6.Forms.CyclotomicCarry.cup21

/--
info: def ObeliskV6.Forms.CyclotomicCarry.cup12 : {G : Type} → (G → Rat) → (G → G → Rat) → G → G → G → Rat :=
fun {G : Type} (f : G → Rat) (Y : G → G → Rat) (g h k : G) => f g * Y h k
-/
#guard_msgs in
#print ObeliskV6.Forms.CyclotomicCarry.cup12

/--
info: 'ObeliskV6.Forms.CyclotomicCarry.leibniz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.CyclotomicCarry.leibniz

/--
info: ObeliskV6.Forms.CyclotomicCarry.leibniz {G : Type} [Mul G] (ε f c : G → Rat) (g h k : G) :
  ObeliskV6.Forms.CyclotomicCarry.d2 ε (ObeliskV6.Forms.CyclotomicCarry.cup11 f c) g h k =
    ObeliskV6.Forms.CyclotomicCarry.cup21 (ObeliskV6.Forms.CyclotomicCarry.d1 ε f) c g h k -
      ObeliskV6.Forms.CyclotomicCarry.cup12 f (ObeliskV6.Forms.CyclotomicCarry.d1u c) g h k
-/
#guard_msgs in
#check ObeliskV6.Forms.CyclotomicCarry.leibniz

/--
info: 'ObeliskV6.Forms.CyclotomicCarry.phase_carry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.CyclotomicCarry.phase_carry

/--
info: ObeliskV6.Forms.CyclotomicCarry.phase_carry {G : Type} [Mul G] (ε f c : G → Rat) (g h k : G) :
  ObeliskV6.Forms.CyclotomicCarry.d2 ε (fun (x y : G) => ObeliskV6.Forms.CyclotomicCarry.cup11 f c x y / 8) g h k =
    (ObeliskV6.Forms.CyclotomicCarry.cup21 (fun (x y : G) => ObeliskV6.Forms.CyclotomicCarry.d1 ε f x y / 4) c g h k -
        ObeliskV6.Forms.CyclotomicCarry.cup12 f (fun (x y : G) => ObeliskV6.Forms.CyclotomicCarry.d1u c x y / 4) g h
          k) /
      2
-/
#guard_msgs in
#check ObeliskV6.Forms.CyclotomicCarry.phase_carry

/--
info: structure ObeliskV6.Forms.CyclotomicCarry.E : Type
number of parameters: 0
fields:
  ObeliskV6.Forms.CyclotomicCarry.E.x : Fin 4
  ObeliskV6.Forms.CyclotomicCarry.E.y : Fin 4
constructor:
  ObeliskV6.Forms.CyclotomicCarry.E.mk (x y : Fin 4) : ObeliskV6.Forms.CyclotomicCarry.E
-/
#guard_msgs in
#print ObeliskV6.Forms.CyclotomicCarry.E

/--
info: def ObeliskV6.Forms.CyclotomicCarry.Iz : ObeliskV6.Forms.CyclotomicCarry.E → Int :=
fun (g : ObeliskV6.Forms.CyclotomicCarry.E) => (↑(↑g.x : Nat) : Int)
-/
#guard_msgs in
#print ObeliskV6.Forms.CyclotomicCarry.Iz

/--
info: def ObeliskV6.Forms.CyclotomicCarry.jz : ObeliskV6.Forms.CyclotomicCarry.E → Int :=
fun (g : ObeliskV6.Forms.CyclotomicCarry.E) => (↑(↑g.y : Nat) : Int)
-/
#guard_msgs in
#print ObeliskV6.Forms.CyclotomicCarry.jz

/--
info: def ObeliskV6.Forms.CyclotomicCarry.bE : ObeliskV6.Forms.CyclotomicCarry.E → Int :=
fun (g : ObeliskV6.Forms.CyclotomicCarry.E) => (↑(↑g.y : Nat) : Int) % 2
-/
#guard_msgs in
#print ObeliskV6.Forms.CyclotomicCarry.bE

/--
info: 'ObeliskV6.Forms.CyclotomicCarry.E_I_carry' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.CyclotomicCarry.E_I_carry

/--
info: ObeliskV6.Forms.CyclotomicCarry.E_I_carry (a b c d : Fin 4) :
  (ObeliskV6.Forms.CyclotomicCarry.sgn ObeliskV6.Forms.CyclotomicCarry.bE { x := a, y := b } *
            ObeliskV6.Forms.CyclotomicCarry.Iz { x := c, y := d } -
          ObeliskV6.Forms.CyclotomicCarry.Iz ({ x := a, y := b } * { x := c, y := d }) +
        ObeliskV6.Forms.CyclotomicCarry.Iz { x := a, y := b }) %
      4 =
    0
-/
#guard_msgs in
#check ObeliskV6.Forms.CyclotomicCarry.E_I_carry

/--
info: 'ObeliskV6.Forms.CyclotomicCarry.E_j_carry' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.CyclotomicCarry.E_j_carry

/--
info: ObeliskV6.Forms.CyclotomicCarry.E_j_carry (a b c d : Fin 4) :
  (ObeliskV6.Forms.CyclotomicCarry.jz { x := c, y := d } -
          ObeliskV6.Forms.CyclotomicCarry.jz ({ x := a, y := b } * { x := c, y := d }) +
        ObeliskV6.Forms.CyclotomicCarry.jz { x := a, y := b }) %
      4 =
    0
-/
#guard_msgs in
#check ObeliskV6.Forms.CyclotomicCarry.E_j_carry

/--
info: 'ObeliskV6.Forms.CyclotomicCarry.minus_one_two_splits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.CyclotomicCarry.minus_one_two_splits

/--
info: ObeliskV6.Forms.CyclotomicCarry.minus_one_two_splits {F : Type} [Lean.Grind.Field F] :
  ∃ (B : ObeliskV6.Forms.JointPorts.Mat F),
    (ObeliskV6.Forms.JointPorts.Ad (-1)).mul B = (B.mul (ObeliskV6.Forms.JointPorts.Ad (-1))).neg ∧
      B.mul B = ObeliskV6.Forms.JointPorts.Mat.scal 2
-/
#guard_msgs in
#check ObeliskV6.Forms.CyclotomicCarry.minus_one_two_splits

/--
info: 'ObeliskV6.Forms.CyclotomicCarry.two_minus_one_splits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.CyclotomicCarry.two_minus_one_splits

/--
info: ObeliskV6.Forms.CyclotomicCarry.two_minus_one_splits {F : Type} [Lean.Grind.Field F] (h2 : 2 ≠ 0) :
  ∃ (B : ObeliskV6.Forms.JointPorts.Mat F),
    (ObeliskV6.Forms.JointPorts.Ad 2).mul B = (B.mul (ObeliskV6.Forms.JointPorts.Ad 2)).neg ∧
      B.mul B = ObeliskV6.Forms.JointPorts.Mat.scal (-1)
-/
#guard_msgs in
#check ObeliskV6.Forms.CyclotomicCarry.two_minus_one_splits
