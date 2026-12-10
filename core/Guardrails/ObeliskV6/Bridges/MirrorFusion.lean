import ObeliskV6.Bridges.MirrorFusion

/-! # Guard entries for `ObeliskV6.Bridges.MirrorFusion`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.MirrorFusion — `ObeliskV6/Bridges/MirrorFusion.lean` -/

/--
info: def ObeliskV6.Bridges.MirrorFusion.T : Obelisk.MeridianSymmetry.Sym →
  (Obelisk.MeridianSymmetry.Plane → Int) → Obelisk.MeridianSymmetry.Plane → Int :=
fun (g : Obelisk.MeridianSymmetry.Sym) (f : Obelisk.MeridianSymmetry.Plane → Int)
    (p : Obelisk.MeridianSymmetry.Plane) =>
  f (Obelisk.MeridianSymmetry.act g p)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorFusion.T

/--
info: def ObeliskV6.Bridges.MirrorFusion.HalfTurnEven : (Obelisk.MeridianSymmetry.Plane → Int) → Prop :=
fun (f : Obelisk.MeridianSymmetry.Plane → Int) =>
  ∀ (p : Obelisk.MeridianSymmetry.Plane), f (Obelisk.MeridianSymmetry.act Obelisk.MeridianSymmetry.sy p) = f p
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorFusion.HalfTurnEven

/--
info: def ObeliskV6.Bridges.MirrorFusion.L : (Obelisk.MeridianSymmetry.Plane → Int) → Obelisk.MeridianSymmetry.Plane → Int :=
fun (f : Obelisk.MeridianSymmetry.Plane → Int) (p : Obelisk.MeridianSymmetry.Plane) =>
  f (Obelisk.MeridianSymmetry.act Obelisk.MeridianSymmetry.s1 p) +
    f (Obelisk.MeridianSymmetry.act (Obelisk.MeridianSymmetry.s1.mul Obelisk.MeridianSymmetry.sy) p)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorFusion.L

/--
info: 'ObeliskV6.Bridges.MirrorFusion.L_apply' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorFusion.L_apply

/--
info: ObeliskV6.Bridges.MirrorFusion.L_apply (f : Obelisk.MeridianSymmetry.Plane → Int) (x y : Int) :
  ObeliskV6.Bridges.MirrorFusion.L f { x := x, y := y } = f { x := y, y := x } + f { x := -y, y := x }
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorFusion.L_apply

/--
info: 'ObeliskV6.Bridges.MirrorFusion.even_apply' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorFusion.even_apply

/--
info: ObeliskV6.Bridges.MirrorFusion.even_apply {f : Obelisk.MeridianSymmetry.Plane → Int}
  (hf : ObeliskV6.Bridges.MirrorFusion.HalfTurnEven f) (a b : Int) : f { x := a, y := -b } = f { x := a, y := b }
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorFusion.even_apply

/--
info: 'ObeliskV6.Bridges.MirrorFusion.mirror_square' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorFusion.mirror_square

/--
info: ObeliskV6.Bridges.MirrorFusion.mirror_square (f : Obelisk.MeridianSymmetry.Plane → Int)
  (hf : ObeliskV6.Bridges.MirrorFusion.HalfTurnEven f) (p : Obelisk.MeridianSymmetry.Plane) :
  ObeliskV6.Bridges.MirrorFusion.L (ObeliskV6.Bridges.MirrorFusion.L f) p =
    2 * (f p + ObeliskV6.Bridges.MirrorFusion.T Obelisk.MeridianSymmetry.sx f p)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorFusion.mirror_square

/--
info: 'ObeliskV6.Bridges.MirrorFusion.mirror_absorbs' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorFusion.mirror_absorbs

/--
info: ObeliskV6.Bridges.MirrorFusion.mirror_absorbs (f : Obelisk.MeridianSymmetry.Plane → Int)
  (hf : ObeliskV6.Bridges.MirrorFusion.HalfTurnEven f) (p : Obelisk.MeridianSymmetry.Plane) :
  ObeliskV6.Bridges.MirrorFusion.T Obelisk.MeridianSymmetry.sx (ObeliskV6.Bridges.MirrorFusion.L f) p =
      ObeliskV6.Bridges.MirrorFusion.L f p ∧
    ObeliskV6.Bridges.MirrorFusion.L (ObeliskV6.Bridges.MirrorFusion.T Obelisk.MeridianSymmetry.sx f) p =
      ObeliskV6.Bridges.MirrorFusion.L f p
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorFusion.mirror_absorbs

/--
info: def ObeliskV6.Bridges.MirrorFusion.rho : Nat →
  (Obelisk.MeridianSymmetry.Plane → Int) → Obelisk.MeridianSymmetry.Plane → Int :=
fun (x : Nat) =>
  match (motive := Nat → (Obelisk.MeridianSymmetry.Plane → Int) → Obelisk.MeridianSymmetry.Plane → Int) x with
  | 0 => fun (f : Obelisk.MeridianSymmetry.Plane → Int) => f
  | 1 => ObeliskV6.Bridges.MirrorFusion.T Obelisk.MeridianSymmetry.sx
  | 2 => ObeliskV6.Bridges.MirrorFusion.T Obelisk.MeridianSymmetry.sy
  | 3 => ObeliskV6.Bridges.MirrorFusion.T Obelisk.MeridianSymmetry.c
  | x => ObeliskV6.Bridges.MirrorFusion.L
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorFusion.rho

/--
info: def ObeliskV6.Bridges.MirrorFusion.fuse : Nat →
  Nat → (Obelisk.MeridianSymmetry.Plane → Int) → Obelisk.MeridianSymmetry.Plane → Int :=
fun (i j : Nat) (f : Obelisk.MeridianSymmetry.Plane → Int) (p : Obelisk.MeridianSymmetry.Plane) =>
  (↑(ObeliskV6.Fusion.tyKlein.N i j 0) : Int) * ObeliskV6.Bridges.MirrorFusion.rho 0 f p +
          (↑(ObeliskV6.Fusion.tyKlein.N i j 1) : Int) * ObeliskV6.Bridges.MirrorFusion.rho 1 f p +
        (↑(ObeliskV6.Fusion.tyKlein.N i j 2) : Int) * ObeliskV6.Bridges.MirrorFusion.rho 2 f p +
      (↑(ObeliskV6.Fusion.tyKlein.N i j 3) : Int) * ObeliskV6.Bridges.MirrorFusion.rho 3 f p +
    (↑(ObeliskV6.Fusion.tyKlein.N i j 4) : Int) * ObeliskV6.Bridges.MirrorFusion.rho 4 f p
-/
#guard_msgs in
#print ObeliskV6.Bridges.MirrorFusion.fuse

/--
info: 'ObeliskV6.Bridges.MirrorFusion.rho_even' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorFusion.rho_even

/--
info: ObeliskV6.Bridges.MirrorFusion.rho_even (i : Nat) (f : Obelisk.MeridianSymmetry.Plane → Int)
  (hf : ObeliskV6.Bridges.MirrorFusion.HalfTurnEven f) :
  ObeliskV6.Bridges.MirrorFusion.HalfTurnEven (ObeliskV6.Bridges.MirrorFusion.rho i f)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorFusion.rho_even

/--
info: 'ObeliskV6.Bridges.MirrorFusion.rep_D4' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorFusion.rep_D4

/--
info: ObeliskV6.Bridges.MirrorFusion.rep_D4 (f : Obelisk.MeridianSymmetry.Plane → Int)
  (hf : ObeliskV6.Bridges.MirrorFusion.HalfTurnEven f) (p : Obelisk.MeridianSymmetry.Plane) (i : Nat) :
  i < 5 →
    ∀ (j : Nat),
      j < 5 →
        ObeliskV6.Bridges.MirrorFusion.rho i (ObeliskV6.Bridges.MirrorFusion.rho j f) p =
          ObeliskV6.Bridges.MirrorFusion.fuse i j f p
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorFusion.rep_D4

/--
info: 'ObeliskV6.Bridges.MirrorFusion.mirror_not_invertible' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorFusion.mirror_not_invertible

/--
info: ObeliskV6.Bridges.MirrorFusion.mirror_not_invertible :
  ¬ObeliskV6.Fusion.tyKlein.Invertible 4 ∧ ObeliskV6.Fusion.tyKlein.outcomes 4 4 = 4
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorFusion.mirror_not_invertible

/--
info: 'ObeliskV6.Bridges.MirrorFusion.one_branch_below_A' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MirrorFusion.one_branch_below_A

/--
info: ObeliskV6.Bridges.MirrorFusion.one_branch_below_A (x y : Int) (hy : y ≠ 0) :
  (Obelisk.MeridianSymmetry.act Obelisk.MeridianSymmetry.s1 { x := x, y := y }).x > 0 ∧
      ¬(Obelisk.MeridianSymmetry.act (Obelisk.MeridianSymmetry.s1.mul Obelisk.MeridianSymmetry.sy)
              { x := x, y := y }).x >
          0 ∨
    ¬(Obelisk.MeridianSymmetry.act Obelisk.MeridianSymmetry.s1 { x := x, y := y }).x > 0 ∧
      (Obelisk.MeridianSymmetry.act (Obelisk.MeridianSymmetry.s1.mul Obelisk.MeridianSymmetry.sy)
            { x := x, y := y }).x >
        0
-/
#guard_msgs in
#check ObeliskV6.Bridges.MirrorFusion.one_branch_below_A
