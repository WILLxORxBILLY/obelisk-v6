import ObeliskV6.Bridges.Games.ComplexPorts

/-! # Guard entries for `ObeliskV6.Bridges.Games.ComplexPorts`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.Games.ComplexPorts — `core/ObeliskV6/Bridges/Games/ComplexPorts.lean` -/

/--
info: @[reducible] def ObeliskV6.Bridges.Games.ComplexPorts.PC : Type :=
ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ComplexPorts.PC

/--
info: 'ObeliskV6.Bridges.Games.ComplexPorts.sphere_two_shared_same' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ComplexPorts.sphere_two_shared_same

/--
info: ObeliskV6.Bridges.Games.ComplexPorts.sphere_two_shared_same
  (A B : Obelisk.Games.Agent (Option ObeliskV6.Forms.Gauss.GQ)) (v w : Option ObeliskV6.Forms.Gauss.GQ) (hvw : v ≠ w)
  (hv : A.Has v ∧ B.Has v) (hw : A.Has w ∧ B.Has w) : A.Same B
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ComplexPorts.sphere_two_shared_same

/--
info: structure ObeliskV6.Bridges.Games.ComplexPorts.M2C : Type
number of parameters: 0
fields:
  ObeliskV6.Bridges.Games.ComplexPorts.M2C.a : ObeliskV6.Forms.Gauss.GQ
  ObeliskV6.Bridges.Games.ComplexPorts.M2C.b : ObeliskV6.Forms.Gauss.GQ
  ObeliskV6.Bridges.Games.ComplexPorts.M2C.c : ObeliskV6.Forms.Gauss.GQ
  ObeliskV6.Bridges.Games.ComplexPorts.M2C.d : ObeliskV6.Forms.Gauss.GQ
constructor:
  ObeliskV6.Bridges.Games.ComplexPorts.M2C.mk (a b c d : ObeliskV6.Forms.Gauss.GQ) :
    ObeliskV6.Bridges.Games.ComplexPorts.M2C
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ComplexPorts.M2C

/--
info: def ObeliskV6.Bridges.Games.ComplexPorts.appC : ObeliskV6.Bridges.Games.ComplexPorts.M2C →
  ObeliskV6.Bridges.Games.ComplexPorts.PC → ObeliskV6.Bridges.Games.ComplexPorts.PC :=
fun (g : ObeliskV6.Bridges.Games.ComplexPorts.M2C) (p : ObeliskV6.Bridges.Games.ComplexPorts.PC) =>
  (g.a * p.fst + g.b * p.snd, g.c * p.fst + g.d * p.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ComplexPorts.appC

/--
info: def ObeliskV6.Bridges.Games.ComplexPorts.detC : ObeliskV6.Bridges.Games.ComplexPorts.M2C → ObeliskV6.Forms.Gauss.GQ :=
fun (g : ObeliskV6.Bridges.Games.ComplexPorts.M2C) => g.a * g.d - g.b * g.c
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ComplexPorts.detC

/--
info: 'ObeliskV6.Bridges.Games.ComplexPorts.bracketC_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ComplexPorts.bracketC_apply

/--
info: ObeliskV6.Bridges.Games.ComplexPorts.bracketC_apply (g : ObeliskV6.Bridges.Games.ComplexPorts.M2C)
  (p q : ObeliskV6.Bridges.Games.ComplexPorts.PC) :
  ObeliskV6.Forms.ComplexChange.br (ObeliskV6.Bridges.Games.ComplexPorts.appC g p)
      (ObeliskV6.Bridges.Games.ComplexPorts.appC g q) =
    ObeliskV6.Bridges.Games.ComplexPorts.detC g * ObeliskV6.Forms.ComplexChange.br p q
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ComplexPorts.bracketC_apply

/--
info: def ObeliskV6.Bridges.Games.ComplexPorts.crossNumC : ObeliskV6.Bridges.Games.ComplexPorts.PC →
  ObeliskV6.Bridges.Games.ComplexPorts.PC →
    ObeliskV6.Bridges.Games.ComplexPorts.PC → ObeliskV6.Bridges.Games.ComplexPorts.PC → ObeliskV6.Forms.Gauss.GQ :=
fun (a b c d : ObeliskV6.Bridges.Games.ComplexPorts.PC) =>
  ObeliskV6.Forms.ComplexChange.br a c * ObeliskV6.Forms.ComplexChange.br b d
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ComplexPorts.crossNumC

/--
info: def ObeliskV6.Bridges.Games.ComplexPorts.crossDenC : ObeliskV6.Bridges.Games.ComplexPorts.PC →
  ObeliskV6.Bridges.Games.ComplexPorts.PC →
    ObeliskV6.Bridges.Games.ComplexPorts.PC → ObeliskV6.Bridges.Games.ComplexPorts.PC → ObeliskV6.Forms.Gauss.GQ :=
fun (a b c d : ObeliskV6.Bridges.Games.ComplexPorts.PC) =>
  ObeliskV6.Forms.ComplexChange.br a d * ObeliskV6.Forms.ComplexChange.br b c
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ComplexPorts.crossDenC

/--
info: 'ObeliskV6.Bridges.Games.ComplexPorts.crossNumC_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ComplexPorts.crossNumC_apply

/--
info: ObeliskV6.Bridges.Games.ComplexPorts.crossNumC_apply (g : ObeliskV6.Bridges.Games.ComplexPorts.M2C)
  (a b c d : ObeliskV6.Bridges.Games.ComplexPorts.PC) :
  ObeliskV6.Bridges.Games.ComplexPorts.crossNumC (ObeliskV6.Bridges.Games.ComplexPorts.appC g a)
        (ObeliskV6.Bridges.Games.ComplexPorts.appC g b) (ObeliskV6.Bridges.Games.ComplexPorts.appC g c)
        (ObeliskV6.Bridges.Games.ComplexPorts.appC g d) =
      ObeliskV6.Bridges.Games.ComplexPorts.detC g * ObeliskV6.Bridges.Games.ComplexPorts.detC g *
        ObeliskV6.Bridges.Games.ComplexPorts.crossNumC a b c d ∧
    ObeliskV6.Bridges.Games.ComplexPorts.crossDenC (ObeliskV6.Bridges.Games.ComplexPorts.appC g a)
        (ObeliskV6.Bridges.Games.ComplexPorts.appC g b) (ObeliskV6.Bridges.Games.ComplexPorts.appC g c)
        (ObeliskV6.Bridges.Games.ComplexPorts.appC g d) =
      ObeliskV6.Bridges.Games.ComplexPorts.detC g * ObeliskV6.Bridges.Games.ComplexPorts.detC g *
        ObeliskV6.Bridges.Games.ComplexPorts.crossDenC a b c d
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ComplexPorts.crossNumC_apply

/--
info: 'ObeliskV6.Bridges.Games.ComplexPorts.crossC_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ComplexPorts.crossC_swap

/--
info: ObeliskV6.Bridges.Games.ComplexPorts.crossC_swap (a b c d : ObeliskV6.Bridges.Games.ComplexPorts.PC) :
  ObeliskV6.Bridges.Games.ComplexPorts.crossNumC c d a b = ObeliskV6.Bridges.Games.ComplexPorts.crossNumC a b c d ∧
    ObeliskV6.Bridges.Games.ComplexPorts.crossDenC c d a b = ObeliskV6.Bridges.Games.ComplexPorts.crossDenC a b c d
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ComplexPorts.crossC_swap

/--
info: 'ObeliskV6.Bridges.Games.ComplexPorts.crossC_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ComplexPorts.crossC_flip

/--
info: ObeliskV6.Bridges.Games.ComplexPorts.crossC_flip (a b c d : ObeliskV6.Bridges.Games.ComplexPorts.PC) :
  ObeliskV6.Bridges.Games.ComplexPorts.crossNumC b a c d = ObeliskV6.Bridges.Games.ComplexPorts.crossDenC a b c d ∧
    ObeliskV6.Bridges.Games.ComplexPorts.crossDenC b a c d = ObeliskV6.Bridges.Games.ComplexPorts.crossNumC a b c d
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ComplexPorts.crossC_flip

/--
info: def ObeliskV6.Bridges.Games.ComplexPorts.tauNum : ObeliskV6.Bridges.Games.ComplexPorts.PC →
  ObeliskV6.Bridges.Games.ComplexPorts.PC →
    ObeliskV6.Bridges.Games.ComplexPorts.PC → ObeliskV6.Bridges.Games.ComplexPorts.PC → ObeliskV6.Forms.Gauss.GQ :=
fun (a b c d : ObeliskV6.Bridges.Games.ComplexPorts.PC) =>
  (ObeliskV6.Bridges.Games.ComplexPorts.crossNumC a b c d + ObeliskV6.Bridges.Games.ComplexPorts.crossDenC a b c d) *
    (ObeliskV6.Bridges.Games.ComplexPorts.crossNumC a b c d + ObeliskV6.Bridges.Games.ComplexPorts.crossDenC a b c d)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ComplexPorts.tauNum

/--
info: def ObeliskV6.Bridges.Games.ComplexPorts.tauDen : ObeliskV6.Bridges.Games.ComplexPorts.PC →
  ObeliskV6.Bridges.Games.ComplexPorts.PC →
    ObeliskV6.Bridges.Games.ComplexPorts.PC → ObeliskV6.Bridges.Games.ComplexPorts.PC → ObeliskV6.Forms.Gauss.GQ :=
fun (a b c d : ObeliskV6.Bridges.Games.ComplexPorts.PC) =>
  (ObeliskV6.Bridges.Games.ComplexPorts.crossNumC a b c d - ObeliskV6.Bridges.Games.ComplexPorts.crossDenC a b c d) *
    (ObeliskV6.Bridges.Games.ComplexPorts.crossNumC a b c d - ObeliskV6.Bridges.Games.ComplexPorts.crossDenC a b c d)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ComplexPorts.tauDen

/--
info: 'ObeliskV6.Bridges.Games.ComplexPorts.tau_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ComplexPorts.tau_flip

/--
info: ObeliskV6.Bridges.Games.ComplexPorts.tau_flip (a b c d : ObeliskV6.Bridges.Games.ComplexPorts.PC) :
  ObeliskV6.Bridges.Games.ComplexPorts.tauNum b a c d = ObeliskV6.Bridges.Games.ComplexPorts.tauNum a b c d ∧
    ObeliskV6.Bridges.Games.ComplexPorts.tauDen b a c d = ObeliskV6.Bridges.Games.ComplexPorts.tauDen a b c d
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ComplexPorts.tau_flip

/--
info: 'ObeliskV6.Bridges.Games.ComplexPorts.tau_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ComplexPorts.tau_swap

/--
info: ObeliskV6.Bridges.Games.ComplexPorts.tau_swap (a b c d : ObeliskV6.Bridges.Games.ComplexPorts.PC) :
  ObeliskV6.Bridges.Games.ComplexPorts.tauNum c d a b = ObeliskV6.Bridges.Games.ComplexPorts.tauNum a b c d ∧
    ObeliskV6.Bridges.Games.ComplexPorts.tauDen c d a b = ObeliskV6.Bridges.Games.ComplexPorts.tauDen a b c d
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ComplexPorts.tau_swap

/--
info: def ObeliskV6.Bridges.Games.ComplexPorts.complexTable : (ObeliskV6.Forms.Gauss.GQ → ObeliskV6.Forms.Gauss.GQ → Rat) →
  (Nat → ObeliskV6.Bridges.Games.ComplexPorts.PC) →
    (Nat → ObeliskV6.Bridges.Games.ComplexPorts.PC) → Obelisk.Games.Table Nat Rat :=
fun (f : ObeliskV6.Forms.Gauss.GQ → ObeliskV6.Forms.Gauss.GQ → Rat)
    (a b : Nat → ObeliskV6.Bridges.Games.ComplexPorts.PC) (i j : Nat) =>
  f (ObeliskV6.Bridges.Games.ComplexPorts.tauNum (a i) (b i) (a j) (b j))
    (ObeliskV6.Bridges.Games.ComplexPorts.tauDen (a i) (b i) (a j) (b j))
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ComplexPorts.complexTable

/--
info: 'ObeliskV6.Bridges.Games.ComplexPorts.complexTable_commonInterest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ComplexPorts.complexTable_commonInterest

/--
info: ObeliskV6.Bridges.Games.ComplexPorts.complexTable_commonInterest
  (f : ObeliskV6.Forms.Gauss.GQ → ObeliskV6.Forms.Gauss.GQ → Rat)
  (a b : Nat → ObeliskV6.Bridges.Games.ComplexPorts.PC) :
  Obelisk.Games.CommonInterest (ObeliskV6.Bridges.Games.ComplexPorts.complexTable f a b)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ComplexPorts.complexTable_commonInterest

/--
info: def ObeliskV6.Bridges.Games.ComplexPorts.ratio : ObeliskV6.Bridges.Games.ComplexPorts.PC →
  ObeliskV6.Bridges.Games.ComplexPorts.PC →
    ObeliskV6.Bridges.Games.ComplexPorts.PC → ObeliskV6.Bridges.Games.ComplexPorts.PC → ObeliskV6.Forms.Gauss.GQ :=
fun (a b c d : ObeliskV6.Bridges.Games.ComplexPorts.PC) =>
  ObeliskV6.Bridges.Games.ComplexPorts.crossNumC a b c d * (ObeliskV6.Bridges.Games.ComplexPorts.crossDenC a b c d).conj
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ComplexPorts.ratio

/--
info: def ObeliskV6.Bridges.Games.ComplexPorts.Concyclic : ObeliskV6.Bridges.Games.ComplexPorts.PC →
  ObeliskV6.Bridges.Games.ComplexPorts.PC →
    ObeliskV6.Bridges.Games.ComplexPorts.PC → ObeliskV6.Bridges.Games.ComplexPorts.PC → Prop :=
fun (a b c d : ObeliskV6.Bridges.Games.ComplexPorts.PC) => (ObeliskV6.Bridges.Games.ComplexPorts.ratio a b c d).im = 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ComplexPorts.Concyclic

/--
info: def ObeliskV6.Bridges.Games.ComplexPorts.CLinked : ObeliskV6.Bridges.Games.ComplexPorts.PC →
  ObeliskV6.Bridges.Games.ComplexPorts.PC →
    ObeliskV6.Bridges.Games.ComplexPorts.PC → ObeliskV6.Bridges.Games.ComplexPorts.PC → Prop :=
fun (a b c d : ObeliskV6.Bridges.Games.ComplexPorts.PC) =>
  (ObeliskV6.Bridges.Games.ComplexPorts.ratio a b c d).im = 0 ∧
    (ObeliskV6.Bridges.Games.ComplexPorts.ratio a b c d).re < 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ComplexPorts.CLinked

/--
info: def ObeliskV6.Bridges.Games.ComplexPorts.rp : Rat → Rat → ObeliskV6.Bridges.Games.ComplexPorts.PC :=
fun (x y : Rat) => ({ re := x, im := 0 }, { re := y, im := 0 })
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ComplexPorts.rp

/--
info: def ObeliskV6.Bridges.Games.ComplexPorts.resultantR : Rat × Rat → Rat × Rat → Rat × Rat → Rat × Rat → Rat :=
fun (p q r s : Rat × Rat) =>
  (r.fst * p.snd - r.snd * p.fst) * (s.fst * p.snd - s.snd * p.fst) *
    ((r.fst * q.snd - r.snd * q.fst) * (s.fst * q.snd - s.snd * q.fst))
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.ComplexPorts.resultantR

/--
info: 'ObeliskV6.Bridges.Games.ComplexPorts.real_points_linked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ComplexPorts.real_points_linked

/--
info: ObeliskV6.Bridges.Games.ComplexPorts.real_points_linked (p q r s : Rat × Rat) :
  (ObeliskV6.Bridges.Games.ComplexPorts.ratio (ObeliskV6.Bridges.Games.ComplexPorts.rp p.fst p.snd)
          (ObeliskV6.Bridges.Games.ComplexPorts.rp q.fst q.snd) (ObeliskV6.Bridges.Games.ComplexPorts.rp r.fst r.snd)
          (ObeliskV6.Bridges.Games.ComplexPorts.rp s.fst s.snd)).im =
      0 ∧
    (ObeliskV6.Bridges.Games.ComplexPorts.ratio (ObeliskV6.Bridges.Games.ComplexPorts.rp p.fst p.snd)
          (ObeliskV6.Bridges.Games.ComplexPorts.rp q.fst q.snd) (ObeliskV6.Bridges.Games.ComplexPorts.rp r.fst r.snd)
          (ObeliskV6.Bridges.Games.ComplexPorts.rp s.fst s.snd)).re =
      ObeliskV6.Bridges.Games.ComplexPorts.resultantR p q r s
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ComplexPorts.real_points_linked

/--
info: 'ObeliskV6.Bridges.Games.ComplexPorts.concyclic_not_linked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ComplexPorts.concyclic_not_linked

/--
info: ObeliskV6.Bridges.Games.ComplexPorts.concyclic_not_linked :
  ObeliskV6.Bridges.Games.ComplexPorts.Concyclic ObeliskV6.Forms.ComplexChange.pZero ObeliskV6.Forms.ComplexChange.pInf
      (ObeliskV6.Bridges.Games.ComplexPorts.rp 1 1) (ObeliskV6.Bridges.Games.ComplexPorts.rp 2 1) ∧
    ¬ObeliskV6.Bridges.Games.ComplexPorts.CLinked ObeliskV6.Forms.ComplexChange.pZero ObeliskV6.Forms.ComplexChange.pInf
        (ObeliskV6.Bridges.Games.ComplexPorts.rp 1 1) (ObeliskV6.Bridges.Games.ComplexPorts.rp 2 1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ComplexPorts.concyclic_not_linked

/--
info: 'ObeliskV6.Bridges.Games.ComplexPorts.not_concyclic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ComplexPorts.not_concyclic

/--
info: ObeliskV6.Bridges.Games.ComplexPorts.not_concyclic :
  ¬ObeliskV6.Bridges.Games.ComplexPorts.Concyclic ObeliskV6.Forms.ComplexChange.pZero ObeliskV6.Forms.ComplexChange.pInf
      ObeliskV6.Forms.ComplexChange.pOne ObeliskV6.Forms.ComplexChange.pI
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ComplexPorts.not_concyclic

/--
info: 'ObeliskV6.Bridges.Games.ComplexPorts.octahedron_linked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ComplexPorts.octahedron_linked

/--
info: ObeliskV6.Bridges.Games.ComplexPorts.octahedron_linked :
  ObeliskV6.Bridges.Games.ComplexPorts.CLinked ObeliskV6.Forms.ComplexChange.pZero ObeliskV6.Forms.ComplexChange.pInf
      ObeliskV6.Forms.ComplexChange.pOne ObeliskV6.Forms.ComplexChange.pMinus ∧
    ObeliskV6.Bridges.Games.ComplexPorts.CLinked ObeliskV6.Forms.ComplexChange.pZero ObeliskV6.Forms.ComplexChange.pInf
        ObeliskV6.Forms.ComplexChange.pI ObeliskV6.Forms.ComplexChange.pMinusI ∧
      ObeliskV6.Bridges.Games.ComplexPorts.CLinked ObeliskV6.Forms.ComplexChange.pOne
        ObeliskV6.Forms.ComplexChange.pMinus ObeliskV6.Forms.ComplexChange.pI ObeliskV6.Forms.ComplexChange.pMinusI
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ComplexPorts.octahedron_linked

/--
info: 'ObeliskV6.Bridges.Games.ComplexPorts.triple_star_C' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ComplexPorts.triple_star_C

/--
info: ObeliskV6.Bridges.Games.ComplexPorts.triple_star_C (a b c d : Obelisk.ExteriorField.Port ObeliskV6.Forms.Gauss.GQ) :
  Obelisk.Games.triple (Obelisk.Games.el { p := a, q := b }) (Obelisk.Games.el { p := a, q := c })
      (Obelisk.Games.el { p := a, q := d }) =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ComplexPorts.triple_star_C

/--
info: 'ObeliskV6.Bridges.Games.ComplexPorts.triple_triangle_C' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ComplexPorts.triple_triangle_C

/--
info: ObeliskV6.Bridges.Games.ComplexPorts.triple_triangle_C (a b c : Obelisk.ExteriorField.Port ObeliskV6.Forms.Gauss.GQ) :
  Obelisk.Games.triple (Obelisk.Games.el { p := a, q := b }) (Obelisk.Games.el { p := b, q := c })
      (Obelisk.Games.el { p := c, q := a }) =
    -8 * (Obelisk.ExteriorField.bracket a b * Obelisk.ExteriorField.bracket b c * Obelisk.ExteriorField.bracket c a)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ComplexPorts.triple_triangle_C

/--
info: 'ObeliskV6.Bridges.Games.ComplexPorts.triangle_ne_zero_C' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.ComplexPorts.triangle_ne_zero_C

/--
info: ObeliskV6.Bridges.Games.ComplexPorts.triangle_ne_zero_C (a b c : Obelisk.ExteriorField.Port ObeliskV6.Forms.Gauss.GQ)
  (hab : Obelisk.ExteriorField.bracket a b ≠ 0) (hbc : Obelisk.ExteriorField.bracket b c ≠ 0)
  (hca : Obelisk.ExteriorField.bracket c a ≠ 0) :
  Obelisk.Games.triple (Obelisk.Games.el { p := a, q := b }) (Obelisk.Games.el { p := b, q := c })
      (Obelisk.Games.el { p := c, q := a }) ≠
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.ComplexPorts.triangle_ne_zero_C
