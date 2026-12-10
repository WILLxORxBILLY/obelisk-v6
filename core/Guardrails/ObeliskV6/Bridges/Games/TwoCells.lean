import ObeliskV6.Bridges.Games.TwoCells

/-! # Guard entries for `ObeliskV6.Bridges.Games.TwoCells`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.Games.TwoCells — `core/ObeliskV6/Bridges/Games/TwoCells.lean` -/

/--
info: @[reducible] def ObeliskV6.Bridges.Games.TwoCells.M2 : Type → Type :=
fun (α : Type) => Bool → Bool → α
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.TwoCells.M2

/--
info: @[reducible] def ObeliskV6.Bridges.Games.TwoCells.M4 : Type → Type :=
fun (α : Type) => Bool × Bool → Bool × Bool → α
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.TwoCells.M4

/--
info: def ObeliskV6.Bridges.Games.TwoCells.sumB : {α : Type} → [Lean.Grind.CommRing α] → (Bool → α) → α :=
fun {α : Type} [Lean.Grind.CommRing α] (f : Bool → α) => f false + f true
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.TwoCells.sumB

/--
info: def ObeliskV6.Bridges.Games.TwoCells.tr2 : {α : Type} →
  [Lean.Grind.CommRing α] → ObeliskV6.Bridges.Games.TwoCells.M2 α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (A : ObeliskV6.Bridges.Games.TwoCells.M2 α) =>
  ObeliskV6.Bridges.Games.TwoCells.sumB fun (i : Bool) => A i i
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.TwoCells.tr2

/--
info: def ObeliskV6.Bridges.Games.TwoCells.mul2 : {α : Type} →
  [Lean.Grind.CommRing α] →
    ObeliskV6.Bridges.Games.TwoCells.M2 α →
      ObeliskV6.Bridges.Games.TwoCells.M2 α → ObeliskV6.Bridges.Games.TwoCells.M2 α :=
fun {α : Type} [Lean.Grind.CommRing α] (A B : ObeliskV6.Bridges.Games.TwoCells.M2 α) (i k : Bool) =>
  ObeliskV6.Bridges.Games.TwoCells.sumB fun (j : Bool) => A i j * B j k
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.TwoCells.mul2

/--
info: def ObeliskV6.Bridges.Games.TwoCells.kron : {α : Type} →
  [Lean.Grind.CommRing α] →
    ObeliskV6.Bridges.Games.TwoCells.M2 α →
      ObeliskV6.Bridges.Games.TwoCells.M2 α → ObeliskV6.Bridges.Games.TwoCells.M4 α :=
fun {α : Type} [Lean.Grind.CommRing α] (A B : ObeliskV6.Bridges.Games.TwoCells.M2 α) (p q : Bool × Bool) =>
  A p.fst q.fst * B p.snd q.snd
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.TwoCells.kron

/--
info: def ObeliskV6.Bridges.Games.TwoCells.tr4 : {α : Type} →
  [Lean.Grind.CommRing α] → ObeliskV6.Bridges.Games.TwoCells.M4 α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (A : ObeliskV6.Bridges.Games.TwoCells.M4 α) =>
  ObeliskV6.Bridges.Games.TwoCells.sumB fun (i : Bool) =>
    ObeliskV6.Bridges.Games.TwoCells.sumB fun (j : Bool) => A (i, j) (i, j)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.TwoCells.tr4

/--
info: def ObeliskV6.Bridges.Games.TwoCells.mul4 : {α : Type} →
  [Lean.Grind.CommRing α] →
    ObeliskV6.Bridges.Games.TwoCells.M4 α →
      ObeliskV6.Bridges.Games.TwoCells.M4 α → ObeliskV6.Bridges.Games.TwoCells.M4 α :=
fun {α : Type} [Lean.Grind.CommRing α] (A B : ObeliskV6.Bridges.Games.TwoCells.M4 α) (p r : Bool × Bool) =>
  ObeliskV6.Bridges.Games.TwoCells.sumB fun (i : Bool) =>
    ObeliskV6.Bridges.Games.TwoCells.sumB fun (j : Bool) => A p (i, j) * B (i, j) r
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.TwoCells.mul4

/--
info: def ObeliskV6.Bridges.Games.TwoCells.tp4 : {α : Type} →
  ObeliskV6.Bridges.Games.TwoCells.M4 α → ObeliskV6.Bridges.Games.TwoCells.M4 α :=
fun {α : Type} (A : ObeliskV6.Bridges.Games.TwoCells.M4 α) (p q : Bool × Bool) => A q p
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.TwoCells.tp4

/--
info: def ObeliskV6.Bridges.Games.TwoCells.J : {α : Type} → [Lean.Grind.CommRing α] → ObeliskV6.Bridges.Games.TwoCells.M2 α :=
fun {α : Type} [Lean.Grind.CommRing α] (i k : Bool) => if i = k then 0 else if i = true then 1 else -1
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.TwoCells.J

/--
info: def ObeliskV6.Bridges.Games.TwoCells.X : {α : Type} → [Lean.Grind.CommRing α] → ObeliskV6.Bridges.Games.TwoCells.M2 α :=
fun {α : Type} [Lean.Grind.CommRing α] (i k : Bool) => if i = k then 0 else 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.TwoCells.X

/--
info: def ObeliskV6.Bridges.Games.TwoCells.Z : {α : Type} → [Lean.Grind.CommRing α] → ObeliskV6.Bridges.Games.TwoCells.M2 α :=
fun {α : Type} [Lean.Grind.CommRing α] (i k : Bool) => if i = k then if i = true then -1 else 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.TwoCells.Z

/--
info: def ObeliskV6.Bridges.Games.TwoCells.I2 : {α : Type} →
  [Lean.Grind.CommRing α] → ObeliskV6.Bridges.Games.TwoCells.M2 α :=
fun {α : Type} [Lean.Grind.CommRing α] (i k : Bool) => if i = k then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.TwoCells.I2

/--
info: def ObeliskV6.Bridges.Games.TwoCells.Q : {α : Type} → [Lean.Grind.CommRing α] → ObeliskV6.Bridges.Games.TwoCells.M4 α :=
fun {α : Type} [Lean.Grind.CommRing α] =>
  ObeliskV6.Bridges.Games.TwoCells.kron ObeliskV6.Bridges.Games.TwoCells.J ObeliskV6.Bridges.Games.TwoCells.J
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.TwoCells.Q

/--
info: 'ObeliskV6.Bridges.Games.TwoCells.tr_Q_kron' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.TwoCells.tr_Q_kron

/--
info: ObeliskV6.Bridges.Games.TwoCells.tr_Q_kron {α : Type} [Lean.Grind.CommRing α]
  (A B : ObeliskV6.Bridges.Games.TwoCells.M2 α) :
  ObeliskV6.Bridges.Games.TwoCells.tr4
      (ObeliskV6.Bridges.Games.TwoCells.mul4 ObeliskV6.Bridges.Games.TwoCells.Q
        (ObeliskV6.Bridges.Games.TwoCells.kron A B)) =
    ObeliskV6.Bridges.Games.TwoCells.tr2 (ObeliskV6.Bridges.Games.TwoCells.mul2 ObeliskV6.Bridges.Games.TwoCells.J A) *
      ObeliskV6.Bridges.Games.TwoCells.tr2 (ObeliskV6.Bridges.Games.TwoCells.mul2 ObeliskV6.Bridges.Games.TwoCells.J B)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.TwoCells.tr_Q_kron

/--
info: 'ObeliskV6.Bridges.Games.TwoCells.tr_J_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.TwoCells.tr_J_symm

/--
info: ObeliskV6.Bridges.Games.TwoCells.tr_J_symm {α : Type} [Lean.Grind.CommRing α]
  (S : ObeliskV6.Bridges.Games.TwoCells.M2 α) (h : S false true = S true false) :
  ObeliskV6.Bridges.Games.TwoCells.tr2 (ObeliskV6.Bridges.Games.TwoCells.mul2 ObeliskV6.Bridges.Games.TwoCells.J S) = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.TwoCells.tr_J_symm

/--
info: 'ObeliskV6.Bridges.Games.TwoCells.local_blind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.TwoCells.local_blind

/--
info: ObeliskV6.Bridges.Games.TwoCells.local_blind {α : Type} [Lean.Grind.CommRing α]
  (ρ : ObeliskV6.Bridges.Games.TwoCells.M4 α) (ε : α) (A B : ObeliskV6.Bridges.Games.TwoCells.M2 α)
  (hA : A false true = A true false) (_hB : B false true = B true false) :
  ObeliskV6.Bridges.Games.TwoCells.tr4
      (ObeliskV6.Bridges.Games.TwoCells.mul4
        (fun (p q : Bool × Bool) => ρ p q + ε * ObeliskV6.Bridges.Games.TwoCells.Q p q)
        (ObeliskV6.Bridges.Games.TwoCells.kron A B)) =
    ObeliskV6.Bridges.Games.TwoCells.tr4
      (ObeliskV6.Bridges.Games.TwoCells.mul4 ρ (ObeliskV6.Bridges.Games.TwoCells.kron A B))
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.TwoCells.local_blind

/--
info: def ObeliskV6.Bridges.Games.TwoCells.piY : ObeliskV6.Bridges.Games.TwoCells.M2 ObeliskV6.Forms.Gauss.GQ :=
fun (i k : Bool) =>
  if i = k then { re := 1 / 2, im := 0 } else if i = true then { re := 0, im := 1 / 2 } else { re := 0, im := -1 / 2 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.TwoCells.piY

/--
info: 'ObeliskV6.Bridges.Games.TwoCells.complex_sees_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.TwoCells.complex_sees_Q

/--
info: ObeliskV6.Bridges.Games.TwoCells.complex_sees_Q :
  ObeliskV6.Bridges.Games.TwoCells.tr2
        (ObeliskV6.Bridges.Games.TwoCells.mul2 ObeliskV6.Bridges.Games.TwoCells.J
          ObeliskV6.Bridges.Games.TwoCells.piY) =
      { re := 0, im := -1 } ∧
    ObeliskV6.Bridges.Games.TwoCells.tr4
        (ObeliskV6.Bridges.Games.TwoCells.mul4 ObeliskV6.Bridges.Games.TwoCells.Q
          (ObeliskV6.Bridges.Games.TwoCells.kron ObeliskV6.Bridges.Games.TwoCells.piY
            ObeliskV6.Bridges.Games.TwoCells.piY)) =
      -1
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.TwoCells.complex_sees_Q

/--
info: 'ObeliskV6.Bridges.Games.TwoCells.product_device' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.TwoCells.product_device

/--
info: ObeliskV6.Bridges.Games.TwoCells.product_device (a0 a1 b0 b1 : Rat) :
  a0 * a0 * (b0 * b0) * (a1 * a1 * (b1 * b1)) - a0 * a0 * (b1 * b1) * (a1 * a1 * (b0 * b0)) = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.TwoCells.product_device

/--
info: def ObeliskV6.Bridges.Games.TwoCells.law : (Bool × Bool → Rat) → Bool → Bool → Rat :=
fun (ψ : Bool × Bool → Rat) (a b : Bool) =>
  ψ (a, b) * ψ (a, b) /
    (ψ (false, false) * ψ (false, false) + ψ (false, true) * ψ (false, true) + ψ (true, false) * ψ (true, false) +
      ψ (true, true) * ψ (true, true))
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.TwoCells.law

/--
info: def ObeliskV6.Bridges.Games.TwoCells.phiPlus : Bool × Bool → Rat :=
fun (p : Bool × Bool) => if p.fst = p.snd then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.TwoCells.phiPlus

/--
info: def ObeliskV6.Bridges.Games.TwoCells.psiPlus : Bool × Bool → Rat :=
fun (p : Bool × Bool) => if p.fst = p.snd then 0 else 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.TwoCells.psiPlus

/--
info: 'ObeliskV6.Bridges.Games.TwoCells.bell_coordination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.TwoCells.bell_coordination

/--
info: ObeliskV6.Bridges.Games.TwoCells.bell_coordination :
  ObeliskV6.Bridges.Games.TwoCells.law ObeliskV6.Bridges.Games.TwoCells.phiPlus false false = 1 / 2 ∧
    ObeliskV6.Bridges.Games.TwoCells.law ObeliskV6.Bridges.Games.TwoCells.phiPlus true true = 1 / 2 ∧
      ObeliskV6.Bridges.Games.TwoCells.law ObeliskV6.Bridges.Games.TwoCells.phiPlus false true = 0 ∧
        ObeliskV6.Bridges.Games.TwoCells.law ObeliskV6.Bridges.Games.TwoCells.phiPlus true false = 0 ∧
          ObeliskV6.Bridges.Games.TwoCells.law ObeliskV6.Bridges.Games.TwoCells.phiPlus false false *
                ObeliskV6.Bridges.Games.TwoCells.law ObeliskV6.Bridges.Games.TwoCells.phiPlus true true -
              ObeliskV6.Bridges.Games.TwoCells.law ObeliskV6.Bridges.Games.TwoCells.phiPlus false true *
                ObeliskV6.Bridges.Games.TwoCells.law ObeliskV6.Bridges.Games.TwoCells.phiPlus true false =
            1 / 4
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.TwoCells.bell_coordination

/--
info: 'ObeliskV6.Bridges.Games.TwoCells.bell_hawk_dove' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.TwoCells.bell_hawk_dove

/--
info: ObeliskV6.Bridges.Games.TwoCells.bell_hawk_dove :
  ObeliskV6.Bridges.Games.TwoCells.law ObeliskV6.Bridges.Games.TwoCells.psiPlus false true = 1 / 2 ∧
    ObeliskV6.Bridges.Games.TwoCells.law ObeliskV6.Bridges.Games.TwoCells.psiPlus true false = 1 / 2 ∧
      ObeliskV6.Bridges.Games.TwoCells.law ObeliskV6.Bridges.Games.TwoCells.psiPlus false false = 0 ∧
        ObeliskV6.Bridges.Games.TwoCells.law ObeliskV6.Bridges.Games.TwoCells.psiPlus true true = 0 ∧
          ObeliskV6.Bridges.Games.TwoCells.law ObeliskV6.Bridges.Games.TwoCells.psiPlus false false *
                ObeliskV6.Bridges.Games.TwoCells.law ObeliskV6.Bridges.Games.TwoCells.psiPlus true true -
              ObeliskV6.Bridges.Games.TwoCells.law ObeliskV6.Bridges.Games.TwoCells.psiPlus false true *
                ObeliskV6.Bridges.Games.TwoCells.law ObeliskV6.Bridges.Games.TwoCells.psiPlus true false =
            -(1 / 4)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.TwoCells.bell_hawk_dove

/--
info: def ObeliskV6.Bridges.Games.TwoCells.CE : (Bool → Bool → Rat) → (Bool → Bool → Rat) → Prop :=
fun (u P : Bool → Bool → Rat) =>
  ∀ (a a' : Bool), P a false * u a false + P a true * u a true ≥ P a false * u a' false + P a true * u a' true
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.TwoCells.CE

/--
info: def ObeliskV6.Bridges.Games.TwoCells.coord : Bool → Bool → Rat :=
fun (a b : Bool) => if a = b then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.TwoCells.coord

/--
info: def ObeliskV6.Bridges.Games.TwoCells.hawkDove : Bool → Bool → Rat :=
fun (a b : Bool) =>
  match a, b with
  | false, false => -1
  | false, true => 2
  | true, false => 0
  | true, true => 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.TwoCells.hawkDove

/--
info: 'ObeliskV6.Bridges.Games.TwoCells.coordination_ce' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.TwoCells.coordination_ce

/--
info: ObeliskV6.Bridges.Games.TwoCells.coordination_ce :
  ObeliskV6.Bridges.Games.TwoCells.CE ObeliskV6.Bridges.Games.TwoCells.coord
    (ObeliskV6.Bridges.Games.TwoCells.law ObeliskV6.Bridges.Games.TwoCells.phiPlus)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.TwoCells.coordination_ce

/--
info: 'ObeliskV6.Bridges.Games.TwoCells.hawk_dove_ce' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.TwoCells.hawk_dove_ce

/--
info: ObeliskV6.Bridges.Games.TwoCells.hawk_dove_ce :
  ObeliskV6.Bridges.Games.TwoCells.CE ObeliskV6.Bridges.Games.TwoCells.hawkDove
    (ObeliskV6.Bridges.Games.TwoCells.law ObeliskV6.Bridges.Games.TwoCells.psiPlus)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.TwoCells.hawk_dove_ce

/--
info: 'ObeliskV6.Bridges.Games.TwoCells.classical_reaches' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.TwoCells.classical_reaches

/--
info: ObeliskV6.Bridges.Games.TwoCells.classical_reaches (a b : Bool) :
  (ObeliskV6.Bridges.Games.TwoCells.law ObeliskV6.Bridges.Games.TwoCells.phiPlus a b =
      (1 / 2 * if (a, b) = (false, false) then 1 else 0) + 1 / 2 * if (a, b) = (true, true) then 1 else 0) ∧
    ObeliskV6.Bridges.Games.TwoCells.law ObeliskV6.Bridges.Games.TwoCells.psiPlus a b =
      (1 / 2 * if (a, b) = (false, true) then 1 else 0) + 1 / 2 * if (a, b) = (true, false) then 1 else 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.TwoCells.classical_reaches

/--
info: 'ObeliskV6.Bridges.Games.TwoCells.chsh_classical' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.TwoCells.chsh_classical

/--
info: ObeliskV6.Bridges.Games.TwoCells.chsh_classical (a0 a1 b0 b1 : Bool) :
  have v := fun (b : Bool) => if b = true then 1 else -1;
  (v a0 * (v b0 + v b1) + v a1 * (v b0 - v b1)) * (v a0 * (v b0 + v b1) + v a1 * (v b0 - v b1)) = 4
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.TwoCells.chsh_classical

/--
info: 'ObeliskV6.Bridges.Games.TwoCells.chsh_real_bell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.TwoCells.chsh_real_bell

/--
info: ObeliskV6.Bridges.Games.TwoCells.chsh_real_bell :
  have ρ := fun (p q : Bool × Bool) =>
    ObeliskV6.Bridges.Games.TwoCells.phiPlus p * ObeliskV6.Bridges.Games.TwoCells.phiPlus q / 2;
  have ZZ :=
    ObeliskV6.Bridges.Games.TwoCells.tr4
      (ObeliskV6.Bridges.Games.TwoCells.mul4 ρ
        (ObeliskV6.Bridges.Games.TwoCells.kron ObeliskV6.Bridges.Games.TwoCells.Z ObeliskV6.Bridges.Games.TwoCells.Z));
  have XX :=
    ObeliskV6.Bridges.Games.TwoCells.tr4
      (ObeliskV6.Bridges.Games.TwoCells.mul4 ρ
        (ObeliskV6.Bridges.Games.TwoCells.kron ObeliskV6.Bridges.Games.TwoCells.X ObeliskV6.Bridges.Games.TwoCells.X));
  have ZX :=
    ObeliskV6.Bridges.Games.TwoCells.tr4
      (ObeliskV6.Bridges.Games.TwoCells.mul4 ρ
        (ObeliskV6.Bridges.Games.TwoCells.kron ObeliskV6.Bridges.Games.TwoCells.Z ObeliskV6.Bridges.Games.TwoCells.X));
  have XZ :=
    ObeliskV6.Bridges.Games.TwoCells.tr4
      (ObeliskV6.Bridges.Games.TwoCells.mul4 ρ
        (ObeliskV6.Bridges.Games.TwoCells.kron ObeliskV6.Bridges.Games.TwoCells.X ObeliskV6.Bridges.Games.TwoCells.Z));
  ZZ = 1 ∧
    XX = 1 ∧
      ZX = 0 ∧
        XZ = 0 ∧
          ZZ + ZX + (ZZ - ZX) + (XZ + XX) - (XZ - XX) = 4 ∧
            (ObeliskV6.Bridges.Games.TwoCells.mul2
                (fun (i k : Bool) => ObeliskV6.Bridges.Games.TwoCells.Z i k + ObeliskV6.Bridges.Games.TwoCells.X i k)
                fun (i k : Bool) => ObeliskV6.Bridges.Games.TwoCells.Z i k + ObeliskV6.Bridges.Games.TwoCells.X i k) =
              fun (i k : Bool) => 2 * ObeliskV6.Bridges.Games.TwoCells.I2 i k
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.TwoCells.chsh_real_bell

/--
info: def ObeliskV6.Bridges.Games.TwoCells.U : {α : Type} →
  [Lean.Grind.CommRing α] → α → α → ObeliskV6.Bridges.Games.TwoCells.M4 α :=
fun {α : Type} [Lean.Grind.CommRing α] (c s : α) (p q : Bool × Bool) =>
  c *
      ObeliskV6.Bridges.Games.TwoCells.kron ObeliskV6.Bridges.Games.TwoCells.I2 ObeliskV6.Bridges.Games.TwoCells.I2 p
        q +
    s * ObeliskV6.Bridges.Games.TwoCells.kron ObeliskV6.Bridges.Games.TwoCells.J ObeliskV6.Bridges.Games.TwoCells.X p q
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.TwoCells.U

/--
info: 'ObeliskV6.Bridges.Games.TwoCells.coupling_reads_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.TwoCells.coupling_reads_Q

/--
info: ObeliskV6.Bridges.Games.TwoCells.coupling_reads_Q {α : Type} [Lean.Grind.CommRing α] (c s : α) :
  ObeliskV6.Bridges.Games.TwoCells.mul4
      (ObeliskV6.Bridges.Games.TwoCells.mul4 (ObeliskV6.Bridges.Games.TwoCells.U c s)
        ObeliskV6.Bridges.Games.TwoCells.Q)
      (ObeliskV6.Bridges.Games.TwoCells.tp4 (ObeliskV6.Bridges.Games.TwoCells.U c s)) =
    fun (p q : Bool × Bool) =>
    (c * c - s * s) * ObeliskV6.Bridges.Games.TwoCells.Q p q -
      2 * c * s *
        ObeliskV6.Bridges.Games.TwoCells.kron ObeliskV6.Bridges.Games.TwoCells.I2 ObeliskV6.Bridges.Games.TwoCells.Z p q
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.TwoCells.coupling_reads_Q

/--
info: 'ObeliskV6.Bridges.Games.TwoCells.coupled_bias' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.TwoCells.coupled_bias

/--
info: ObeliskV6.Bridges.Games.TwoCells.coupled_bias {α : Type} [Lean.Grind.CommRing α] (c s σ : α) :
  ObeliskV6.Bridges.Games.TwoCells.tr4
      (ObeliskV6.Bridges.Games.TwoCells.mul4
        (fun (p q : Bool × Bool) =>
          (c * c - s * s) * (σ * ObeliskV6.Bridges.Games.TwoCells.Q p q) -
            2 * c * s *
              (σ *
                ObeliskV6.Bridges.Games.TwoCells.kron ObeliskV6.Bridges.Games.TwoCells.I2
                  ObeliskV6.Bridges.Games.TwoCells.Z p q))
        (ObeliskV6.Bridges.Games.TwoCells.kron ObeliskV6.Bridges.Games.TwoCells.I2
          ObeliskV6.Bridges.Games.TwoCells.Z)) =
    -(2 * c * s * σ) * 4
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.TwoCells.coupled_bias
