import ObeliskV6.Analysis.Junction.SuperBimodule

/-! # Guard entries for `ObeliskV6.Analysis.Junction.SuperBimodule`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Junction.SuperBimodule — `ObeliskV6/Analysis/Junction/SuperBimodule.lean` -/

/--
info: @[reducible] def Obelisk.Junction.Seam.Cl1 : Type :=
ℂ × ℂ
-/
#guard_msgs in
#print Obelisk.Junction.Seam.Cl1

/--
info: def Obelisk.Junction.Seam.mul : Obelisk.Junction.Seam.Cl1 → Obelisk.Junction.Seam.Cl1 → Obelisk.Junction.Seam.Cl1 :=
fun (x y : Obelisk.Junction.Seam.Cl1) => (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)
-/
#guard_msgs in
#print Obelisk.Junction.Seam.mul

/--
info: def Obelisk.Junction.Seam.α : Obelisk.Junction.Seam.Cl1 → Obelisk.Junction.Seam.Cl1 :=
fun (x : Obelisk.Junction.Seam.Cl1) => (x.1, -x.2)
-/
#guard_msgs in
#print Obelisk.Junction.Seam.α

/--
info: def Obelisk.Junction.Seam.gr : ℂ → Obelisk.Junction.Seam.Cl1 → Obelisk.Junction.Seam.Cl1 :=
fun (c : ℂ) (x : Obelisk.Junction.Seam.Cl1) => (x.1, c * x.2)
-/
#guard_msgs in
#print Obelisk.Junction.Seam.gr

/--
info: def Obelisk.Junction.Seam.grConj : ℂ → Obelisk.Junction.Seam.Cl1 → Obelisk.Junction.Seam.Cl1 :=
fun (c : ℂ) (x : Obelisk.Junction.Seam.Cl1) => ((starRingEnd ℂ : ℂ → ℂ) x.1, c * (starRingEnd ℂ : ℂ → ℂ) x.2)
-/
#guard_msgs in
#print Obelisk.Junction.Seam.grConj

/--
info: def Obelisk.Junction.Seam.IsMul : (Obelisk.Junction.Seam.Cl1 → Obelisk.Junction.Seam.Cl1) → Prop :=
fun (f : Obelisk.Junction.Seam.Cl1 → Obelisk.Junction.Seam.Cl1) =>
  ∀ (x y : Obelisk.Junction.Seam.Cl1), f (Obelisk.Junction.Seam.mul x y) = Obelisk.Junction.Seam.mul (f x) (f y)
-/
#guard_msgs in
#print Obelisk.Junction.Seam.IsMul

/--
info: def Obelisk.Junction.Seam.ev : Obelisk.Junction.Seam.Cl1 → Obelisk.Junction.Seam.Cl1 :=
fun (x : Obelisk.Junction.Seam.Cl1) => (x.1, 0)
-/
#guard_msgs in
#print Obelisk.Junction.Seam.ev

/--
info: def Obelisk.Junction.Seam.od : Obelisk.Junction.Seam.Cl1 → Obelisk.Junction.Seam.Cl1 :=
fun (x : Obelisk.Junction.Seam.Cl1) => (0, x.2)
-/
#guard_msgs in
#print Obelisk.Junction.Seam.od

/--
info: def Obelisk.Junction.Seam.IsSuperAnti : (Obelisk.Junction.Seam.Cl1 → Obelisk.Junction.Seam.Cl1) → Prop :=
fun (f : Obelisk.Junction.Seam.Cl1 → Obelisk.Junction.Seam.Cl1) =>
  ∀ (x y : Obelisk.Junction.Seam.Cl1),
    f (Obelisk.Junction.Seam.mul x y) =
      Obelisk.Junction.Seam.mul (f (Obelisk.Junction.Seam.ev y)) (f (Obelisk.Junction.Seam.ev x)) +
            Obelisk.Junction.Seam.mul (f (Obelisk.Junction.Seam.od y)) (f (Obelisk.Junction.Seam.ev x)) +
          Obelisk.Junction.Seam.mul (f (Obelisk.Junction.Seam.ev y)) (f (Obelisk.Junction.Seam.od x)) -
        Obelisk.Junction.Seam.mul (f (Obelisk.Junction.Seam.od y)) (f (Obelisk.Junction.Seam.od x))
-/
#guard_msgs in
#print Obelisk.Junction.Seam.IsSuperAnti

/--
info: 'Obelisk.Junction.Seam.gr_mul_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Seam.gr_mul_iff

/--
info: Obelisk.Junction.Seam.gr_mul_iff (c : ℂ) : Obelisk.Junction.Seam.IsMul (Obelisk.Junction.Seam.gr c) ↔ c ^ 2 = 1
-/
#guard_msgs in
#check Obelisk.Junction.Seam.gr_mul_iff

/--
info: 'Obelisk.Junction.Seam.grConj_mul_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Seam.grConj_mul_iff

/--
info: Obelisk.Junction.Seam.grConj_mul_iff (c : ℂ) : Obelisk.Junction.Seam.IsMul (Obelisk.Junction.Seam.grConj c) ↔ c ^ 2 = 1
-/
#guard_msgs in
#check Obelisk.Junction.Seam.grConj_mul_iff

/--
info: 'Obelisk.Junction.Seam.no_square_root_of_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Seam.no_square_root_of_parity

/--
info: Obelisk.Junction.Seam.no_square_root_of_parity (c : ℂ) (h : Obelisk.Junction.Seam.IsMul (Obelisk.Junction.Seam.gr c)) :
  Obelisk.Junction.Seam.gr c ∘ Obelisk.Junction.Seam.gr c ≠ Obelisk.Junction.Seam.α
-/
#guard_msgs in
#check Obelisk.Junction.Seam.no_square_root_of_parity

/--
info: 'Obelisk.Junction.Seam.grConj_sq_ne_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Seam.grConj_sq_ne_parity

/--
info: Obelisk.Junction.Seam.grConj_sq_ne_parity (c : ℂ) :
  Obelisk.Junction.Seam.grConj c ∘ Obelisk.Junction.Seam.grConj c ≠ Obelisk.Junction.Seam.α
-/
#guard_msgs in
#check Obelisk.Junction.Seam.grConj_sq_ne_parity

/--
info: 'Obelisk.Junction.Seam.gr_superAnti_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Seam.gr_superAnti_iff

/--
info: Obelisk.Junction.Seam.gr_superAnti_iff (c : ℂ) :
  Obelisk.Junction.Seam.IsSuperAnti (Obelisk.Junction.Seam.gr c) ↔ c ^ 2 = -1
-/
#guard_msgs in
#check Obelisk.Junction.Seam.gr_superAnti_iff

/--
info: 'Obelisk.Junction.Seam.superAnti_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Seam.superAnti_sq

/--
info: Obelisk.Junction.Seam.superAnti_sq (c : ℂ) (h : Obelisk.Junction.Seam.IsSuperAnti (Obelisk.Junction.Seam.gr c)) :
  Obelisk.Junction.Seam.gr c ∘ Obelisk.Junction.Seam.gr c = Obelisk.Junction.Seam.α
-/
#guard_msgs in
#check Obelisk.Junction.Seam.superAnti_sq

/--
info: 'Obelisk.Junction.Seam.grConj_superAnti_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Seam.grConj_superAnti_sq

/--
info: Obelisk.Junction.Seam.grConj_superAnti_sq (c : ℂ) (h : c ^ 2 = -1) :
  Obelisk.Junction.Seam.grConj c ∘ Obelisk.Junction.Seam.grConj c = id
-/
#guard_msgs in
#check Obelisk.Junction.Seam.grConj_superAnti_sq

/--
info: def Obelisk.Junction.Seam.j : Obelisk.Junction.Seam.Cl1 → Obelisk.Junction.Seam.Cl1 :=
fun (x : Obelisk.Junction.Seam.Cl1) => Obelisk.Junction.Seam.mul (Obelisk.Junction.Seam.α x) (0, 1)
-/
#guard_msgs in
#print Obelisk.Junction.Seam.j

/--
info: 'Obelisk.Junction.Seam.odd_iso_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Seam.odd_iso_sq

/--
info: Obelisk.Junction.Seam.odd_iso_sq (x : Obelisk.Junction.Seam.Cl1) :
  Obelisk.Junction.Seam.j (Obelisk.Junction.Seam.j x) = -x
-/
#guard_msgs in
#check Obelisk.Junction.Seam.odd_iso_sq

/--
info: 'Obelisk.Junction.Seam.q8_squares' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Seam.q8_squares

/--
info: Obelisk.Junction.Seam.q8_squares (g : QuaternionGroup 2) : g = 1 ∨ g = QuaternionGroup.a 2 ∨ g ^ 2 = QuaternionGroup.a 2
-/
#guard_msgs in
#check Obelisk.Junction.Seam.q8_squares

/--
info: 'Obelisk.Junction.Seam.stabilizer_central' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Seam.stabilizer_central

/--
info: Obelisk.Junction.Seam.stabilizer_central (H : Subgroup (QuaternionGroup 2)) (s : ↥H →* ℤˣ)
  (hp : QuaternionGroup.a 2 ∈ H) (hs : (s : ↥H → ℤˣ) ⟨QuaternionGroup.a 2, hp⟩ = -1) (g : QuaternionGroup 2) :
  g ∈ H → g = 1 ∨ g = QuaternionGroup.a 2
-/
#guard_msgs in
#check Obelisk.Junction.Seam.stabilizer_central

/--
info: 'Obelisk.Junction.Seam.four_marks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Seam.four_marks

/--
info: Obelisk.Junction.Seam.four_marks.{u_1} {X : Type u_1} [MulAction (QuaternionGroup 2) X] (x : X)
  (s : ↥(MulAction.stabilizer (QuaternionGroup 2) x) →* ℤˣ)
  (hp : QuaternionGroup.a 2 ∈ MulAction.stabilizer (QuaternionGroup 2) x)
  (hs : (s : ↥(MulAction.stabilizer (QuaternionGroup 2) x) → ℤˣ) ⟨QuaternionGroup.a 2, hp⟩ = -1)
  [Fintype (↑(MulAction.orbit (QuaternionGroup 2) x) : Type u_1)]
  [Fintype ↥(MulAction.stabilizer (QuaternionGroup 2) x)] :
  4 ≤ Fintype.card (↑(MulAction.orbit (QuaternionGroup 2) x) : Type u_1)
-/
#guard_msgs in
#check Obelisk.Junction.Seam.four_marks

/--
info: @[reducible] def Obelisk.Junction.Seam.G : Type :=
ZMod 4 × ZMod 4 × ZMod 2
-/
#guard_msgs in
#print Obelisk.Junction.Seam.G

/--
info: def Obelisk.Junction.Seam.τ : ZMod 4 × ZMod 4 → ZMod 4 × ZMod 4 :=
fun (a : ZMod 4 × ZMod 4) => (-a.2, -a.1)
-/
#guard_msgs in
#print Obelisk.Junction.Seam.τ

/--
info: def Obelisk.Junction.Seam.gmul : Obelisk.Junction.Seam.G → Obelisk.Junction.Seam.G → Obelisk.Junction.Seam.G :=
fun (g h : Obelisk.Junction.Seam.G) =>
  have b := if g.2.2 = 1 then Obelisk.Junction.Seam.τ (h.1, h.2.1) else (h.1, h.2.1);
  have c := if g.2.2 = 1 ∧ h.2.2 = 1 then (2, 2) else (0, 0);
  (g.1 + b.1 + c.1, g.2.1 + b.2 + c.2, g.2.2 + h.2.2)
-/
#guard_msgs in
#print Obelisk.Junction.Seam.gmul

/--
info: def Obelisk.Junction.Seam.gone : Obelisk.Junction.Seam.G :=
(0, 0, 0)
-/
#guard_msgs in
#print Obelisk.Junction.Seam.gone

/--
info: def Obelisk.Junction.Seam.ge : Obelisk.Junction.Seam.G :=
(1, 0, 0)
-/
#guard_msgs in
#print Obelisk.Junction.Seam.ge

/--
info: def Obelisk.Junction.Seam.gm : Obelisk.Junction.Seam.G :=
(0, 1, 0)
-/
#guard_msgs in
#print Obelisk.Junction.Seam.gm

/--
info: def Obelisk.Junction.Seam.gu : Obelisk.Junction.Seam.G :=
(1, 1, 0)
-/
#guard_msgs in
#print Obelisk.Junction.Seam.gu

/--
info: def Obelisk.Junction.Seam.gt : Obelisk.Junction.Seam.G :=
(0, 0, 1)
-/
#guard_msgs in
#print Obelisk.Junction.Seam.gt

/--
info: def Obelisk.Junction.Seam.gp : Obelisk.Junction.Seam.G :=
(2, 2, 0)
-/
#guard_msgs in
#print Obelisk.Junction.Seam.gp

/--
info: 'Obelisk.Junction.Seam.G_assoc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Seam.G_assoc

/--
info: Obelisk.Junction.Seam.G_assoc (a b c : Obelisk.Junction.Seam.G) :
  Obelisk.Junction.Seam.gmul (Obelisk.Junction.Seam.gmul a b) c =
    Obelisk.Junction.Seam.gmul a (Obelisk.Junction.Seam.gmul b c)
-/
#guard_msgs in
#check Obelisk.Junction.Seam.G_assoc

/--
info: 'Obelisk.Junction.Seam.G_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Seam.G_one

/--
info: Obelisk.Junction.Seam.G_one (a : Obelisk.Junction.Seam.G) :
  Obelisk.Junction.Seam.gmul Obelisk.Junction.Seam.gone a = a ∧
    Obelisk.Junction.Seam.gmul a Obelisk.Junction.Seam.gone = a
-/
#guard_msgs in
#check Obelisk.Junction.Seam.G_one

/--
info: def Obelisk.Junction.Seam.ginv : Obelisk.Junction.Seam.G → Obelisk.Junction.Seam.G :=
fun (g : Obelisk.Junction.Seam.G) => if g.2.2 = 0 then (-g.1, -g.2.1, 0) else (g.2.1 + 2, g.1 + 2, 1)
-/
#guard_msgs in
#print Obelisk.Junction.Seam.ginv

/--
info: 'Obelisk.Junction.Seam.G_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Seam.G_inv

/--
info: Obelisk.Junction.Seam.G_inv (a : Obelisk.Junction.Seam.G) :
  Obelisk.Junction.Seam.gmul a (Obelisk.Junction.Seam.ginv a) = Obelisk.Junction.Seam.gone ∧
    Obelisk.Junction.Seam.gmul (Obelisk.Junction.Seam.ginv a) a = Obelisk.Junction.Seam.gone
-/
#guard_msgs in
#check Obelisk.Junction.Seam.G_inv

/--
info: 'Obelisk.Junction.Seam.quaternion_relations' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Seam.quaternion_relations

/--
info: Obelisk.Junction.Seam.quaternion_relations :
  Obelisk.Junction.Seam.gmul Obelisk.Junction.Seam.gu Obelisk.Junction.Seam.gu = Obelisk.Junction.Seam.gp ∧
    Obelisk.Junction.Seam.gmul Obelisk.Junction.Seam.gt Obelisk.Junction.Seam.gt = Obelisk.Junction.Seam.gp ∧
      Obelisk.Junction.Seam.gmul Obelisk.Junction.Seam.gt Obelisk.Junction.Seam.gu =
          Obelisk.Junction.Seam.gmul (Obelisk.Junction.Seam.gmul Obelisk.Junction.Seam.gp Obelisk.Junction.Seam.gu)
            Obelisk.Junction.Seam.gt ∧
        Obelisk.Junction.Seam.gmul Obelisk.Junction.Seam.ge Obelisk.Junction.Seam.gm = Obelisk.Junction.Seam.gu ∧
          Obelisk.Junction.Seam.gmul (Obelisk.Junction.Seam.gmul Obelisk.Junction.Seam.gt Obelisk.Junction.Seam.ge)
              (Obelisk.Junction.Seam.ginv Obelisk.Junction.Seam.gt) =
            (0, 3, 0)
-/
#guard_msgs in
#check Obelisk.Junction.Seam.quaternion_relations

/--
info: @[reducible] def Obelisk.Junction.Seam.Mark : Type :=
ZMod 2 × ZMod 2
-/
#guard_msgs in
#print Obelisk.Junction.Seam.Mark

/--
info: def Obelisk.Junction.Seam.r2 : ZMod 4 → ZMod 2 :=
fun (a : ZMod 4) => (ZMod.castHom Obelisk.Junction.Seam.r2._proof_1 (ZMod 2) : ZMod 4 → ZMod 2) a
-/
#guard_msgs in
#print Obelisk.Junction.Seam.r2

/--
info: def Obelisk.Junction.Seam.rep : Obelisk.Junction.Seam.Mark → Obelisk.Junction.Seam.G :=
fun (x : Obelisk.Junction.Seam.Mark) => if x.2 = 0 then (0, (↑x.1.val : ZMod 4), 0) else ((↑x.1.val : ZMod 4), 0, 1)
-/
#guard_msgs in
#print Obelisk.Junction.Seam.rep

/--
info: def Obelisk.Junction.Seam.markOf : Obelisk.Junction.Seam.G → Obelisk.Junction.Seam.Mark :=
fun (g : Obelisk.Junction.Seam.G) =>
  if g.2.2 = 0 then (Obelisk.Junction.Seam.r2 g.2.1, 0) else (Obelisk.Junction.Seam.r2 g.1, 1)
-/
#guard_msgs in
#print Obelisk.Junction.Seam.markOf

/--
info: def Obelisk.Junction.Seam.act : Obelisk.Junction.Seam.G → Obelisk.Junction.Seam.Mark → Obelisk.Junction.Seam.Mark :=
fun (g : Obelisk.Junction.Seam.G) (x : Obelisk.Junction.Seam.Mark) =>
  Obelisk.Junction.Seam.markOf (Obelisk.Junction.Seam.gmul g (Obelisk.Junction.Seam.rep x))
-/
#guard_msgs in
#print Obelisk.Junction.Seam.act

/--
info: def Obelisk.Junction.Seam.inL : Obelisk.Junction.Seam.G → Prop :=
fun (l : Obelisk.Junction.Seam.G) => l.2.2 = 0 ∧ (l.2.1 = 0 ∨ l.2.1 = 2)
-/
#guard_msgs in
#print Obelisk.Junction.Seam.inL

/--
info: def Obelisk.Junction.Seam.χ : Obelisk.Junction.Seam.G → ℤ :=
fun (l : Obelisk.Junction.Seam.G) => if l.2.1 = 0 then 1 else -1
-/
#guard_msgs in
#print Obelisk.Junction.Seam.χ

/--
info: def Obelisk.Junction.Seam.hh : Obelisk.Junction.Seam.G → Obelisk.Junction.Seam.Mark → Obelisk.Junction.Seam.G :=
fun (g : Obelisk.Junction.Seam.G) (x : Obelisk.Junction.Seam.Mark) =>
  Obelisk.Junction.Seam.gmul (Obelisk.Junction.Seam.ginv (Obelisk.Junction.Seam.rep (Obelisk.Junction.Seam.act g x)))
    (Obelisk.Junction.Seam.gmul g (Obelisk.Junction.Seam.rep x))
-/
#guard_msgs in
#print Obelisk.Junction.Seam.hh

/--
info: def Obelisk.Junction.Seam.ε : Obelisk.Junction.Seam.G → Obelisk.Junction.Seam.Mark → ℤ :=
fun (g : Obelisk.Junction.Seam.G) (x : Obelisk.Junction.Seam.Mark) =>
  Obelisk.Junction.Seam.χ (Obelisk.Junction.Seam.hh g x)
-/
#guard_msgs in
#print Obelisk.Junction.Seam.ε

/--
info: 'Obelisk.Junction.Seam.rep_markOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Seam.rep_markOf

/--
info: Obelisk.Junction.Seam.rep_markOf (x : Obelisk.Junction.Seam.Mark) :
  Obelisk.Junction.Seam.markOf (Obelisk.Junction.Seam.rep x) = x
-/
#guard_msgs in
#check Obelisk.Junction.Seam.rep_markOf

/--
info: 'Obelisk.Junction.Seam.act_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Seam.act_mul

/--
info: Obelisk.Junction.Seam.act_mul (g h : Obelisk.Junction.Seam.G) (x : Obelisk.Junction.Seam.Mark) :
  Obelisk.Junction.Seam.act (Obelisk.Junction.Seam.gmul g h) x =
    Obelisk.Junction.Seam.act g (Obelisk.Junction.Seam.act h x)
-/
#guard_msgs in
#check Obelisk.Junction.Seam.act_mul

/--
info: 'Obelisk.Junction.Seam.inL_hh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Seam.inL_hh

/--
info: Obelisk.Junction.Seam.inL_hh (g : Obelisk.Junction.Seam.G) (x : Obelisk.Junction.Seam.Mark) :
  Obelisk.Junction.Seam.inL (Obelisk.Junction.Seam.hh g x)
-/
#guard_msgs in
#check Obelisk.Junction.Seam.inL_hh

/--
info: 'Obelisk.Junction.Seam.sign_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Seam.sign_cocycle

/--
info: Obelisk.Junction.Seam.sign_cocycle (g h : Obelisk.Junction.Seam.G) (x : Obelisk.Junction.Seam.Mark) :
  Obelisk.Junction.Seam.ε (Obelisk.Junction.Seam.gmul g h) x =
    Obelisk.Junction.Seam.ε g (Obelisk.Junction.Seam.act h x) * Obelisk.Junction.Seam.ε h x
-/
#guard_msgs in
#check Obelisk.Junction.Seam.sign_cocycle

/--
info: @[reducible] def Obelisk.Junction.Seam.SV : Type :=
ℤ × Obelisk.Junction.Seam.Mark × ZMod 2
-/
#guard_msgs in
#print Obelisk.Junction.Seam.SV

/--
info: def Obelisk.Junction.Seam.R : Obelisk.Junction.Seam.G →
  Obelisk.Junction.Seam.Mark × ZMod 2 → Obelisk.Junction.Seam.SV :=
fun (g : Obelisk.Junction.Seam.G) (v : Obelisk.Junction.Seam.Mark × ZMod 2) =>
  (if v.2 = 0 then 1 else Obelisk.Junction.Seam.ε g v.1, Obelisk.Junction.Seam.act g v.1, v.2)
-/
#guard_msgs in
#print Obelisk.Junction.Seam.R

/--
info: def Obelisk.Junction.Seam.Rs : Obelisk.Junction.Seam.G → Obelisk.Junction.Seam.SV → Obelisk.Junction.Seam.SV :=
fun (g : Obelisk.Junction.Seam.G) (w : Obelisk.Junction.Seam.SV) =>
  ((Obelisk.Junction.Seam.R g w.2).1 * w.1, (Obelisk.Junction.Seam.R g w.2).2)
-/
#guard_msgs in
#print Obelisk.Junction.Seam.Rs

/--
info: 'Obelisk.Junction.Seam.R_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Seam.R_mul

/--
info: Obelisk.Junction.Seam.R_mul (g h : Obelisk.Junction.Seam.G) (v : Obelisk.Junction.Seam.Mark × ZMod 2) :
  Obelisk.Junction.Seam.R (Obelisk.Junction.Seam.gmul g h) v = Obelisk.Junction.Seam.Rs g (Obelisk.Junction.Seam.R h v)
-/
#guard_msgs in
#check Obelisk.Junction.Seam.R_mul

/--
info: 'Obelisk.Junction.Seam.R_p' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Seam.R_p

/--
info: Obelisk.Junction.Seam.R_p (v : Obelisk.Junction.Seam.Mark × ZMod 2) :
  Obelisk.Junction.Seam.R Obelisk.Junction.Seam.gp v = (if v.2 = 0 then 1 else -1, v)
-/
#guard_msgs in
#check Obelisk.Junction.Seam.R_p

/--
info: 'Obelisk.Junction.Seam.R_faithful' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Seam.R_faithful

/--
info: Obelisk.Junction.Seam.R_faithful (g : Obelisk.Junction.Seam.G) :
  (∀ (v : Obelisk.Junction.Seam.Mark × ZMod 2), Obelisk.Junction.Seam.R g v = (1, v)) → g = Obelisk.Junction.Seam.gone
-/
#guard_msgs in
#check Obelisk.Junction.Seam.R_faithful

/--
info: def Obelisk.Junction.Seam.γ : Obelisk.Junction.Seam.Mark → Obelisk.Junction.Seam.SV → Option Obelisk.Junction.Seam.SV :=
fun (x : Obelisk.Junction.Seam.Mark) (w : Obelisk.Junction.Seam.SV) =>
  if w.2.1 = x then some (w.1, w.2.1, w.2.2 + 1) else none
-/
#guard_msgs in
#print Obelisk.Junction.Seam.γ

/--
info: 'Obelisk.Junction.Seam.R_gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Junction.Seam.R_gamma

/--
info: Obelisk.Junction.Seam.R_gamma (g : Obelisk.Junction.Seam.G) (x : Obelisk.Junction.Seam.Mark)
  (v : Obelisk.Junction.Seam.Mark × ZMod 2) :
  Option.map (Obelisk.Junction.Seam.Rs g) (Obelisk.Junction.Seam.γ x (1, v)) =
    Option.map (fun (w : Obelisk.Junction.Seam.SV) => (Obelisk.Junction.Seam.ε g x * w.1, w.2))
      (Obelisk.Junction.Seam.γ (Obelisk.Junction.Seam.act g x) (Obelisk.Junction.Seam.R g v))
-/
#guard_msgs in
#check Obelisk.Junction.Seam.R_gamma
