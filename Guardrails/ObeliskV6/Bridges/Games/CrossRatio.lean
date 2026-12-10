import ObeliskV6.Bridges.Games.CrossRatio

/-! # Guard entries for `ObeliskV6.Bridges.Games.CrossRatio`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.Games.CrossRatio — `ObeliskV6/Bridges/Games/CrossRatio.lean` -/

/--
info: @[reducible] def ObeliskV6.Bridges.Games.CrossRatio.Pt : Type :=
Rat × Rat
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.CrossRatio.Pt

/--
info: 'ObeliskV6.Bridges.Games.CrossRatio.bracket_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CrossRatio.bracket_apply

/--
info: ObeliskV6.Bridges.Games.CrossRatio.bracket_apply (g : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat)
  (p q : ObeliskV6.Bridges.Games.CrossRatio.Pt) :
  ObeliskV6.Forms.HarmonicQuadruple.bracket (ObeliskV6.Forms.HarmonicQuadruple.apply g p)
      (ObeliskV6.Forms.HarmonicQuadruple.apply g q) =
    ObeliskV6.Forms.HarmonicQuadruple.det g * ObeliskV6.Forms.HarmonicQuadruple.bracket p q
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CrossRatio.bracket_apply

/--
info: def ObeliskV6.Bridges.Games.CrossRatio.crossNum : ObeliskV6.Bridges.Games.CrossRatio.Pt →
  ObeliskV6.Bridges.Games.CrossRatio.Pt →
    ObeliskV6.Bridges.Games.CrossRatio.Pt → ObeliskV6.Bridges.Games.CrossRatio.Pt → Rat :=
fun (a b c d : ObeliskV6.Bridges.Games.CrossRatio.Pt) =>
  ObeliskV6.Forms.HarmonicQuadruple.bracket a c * ObeliskV6.Forms.HarmonicQuadruple.bracket b d
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.CrossRatio.crossNum

/--
info: def ObeliskV6.Bridges.Games.CrossRatio.crossDen : ObeliskV6.Bridges.Games.CrossRatio.Pt →
  ObeliskV6.Bridges.Games.CrossRatio.Pt →
    ObeliskV6.Bridges.Games.CrossRatio.Pt → ObeliskV6.Bridges.Games.CrossRatio.Pt → Rat :=
fun (a b c d : ObeliskV6.Bridges.Games.CrossRatio.Pt) =>
  ObeliskV6.Forms.HarmonicQuadruple.bracket a d * ObeliskV6.Forms.HarmonicQuadruple.bracket b c
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.CrossRatio.crossDen

/--
info: def ObeliskV6.Bridges.Games.CrossRatio.crossRatio : ObeliskV6.Bridges.Games.CrossRatio.Pt →
  ObeliskV6.Bridges.Games.CrossRatio.Pt →
    ObeliskV6.Bridges.Games.CrossRatio.Pt → ObeliskV6.Bridges.Games.CrossRatio.Pt → Rat :=
fun (a b c d : ObeliskV6.Bridges.Games.CrossRatio.Pt) =>
  ObeliskV6.Bridges.Games.CrossRatio.crossNum a b c d / ObeliskV6.Bridges.Games.CrossRatio.crossDen a b c d
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.CrossRatio.crossRatio

/--
info: 'ObeliskV6.Bridges.Games.CrossRatio.crossNum_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CrossRatio.crossNum_apply

/--
info: ObeliskV6.Bridges.Games.CrossRatio.crossNum_apply (g : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat)
  (a b c d : ObeliskV6.Bridges.Games.CrossRatio.Pt) :
  ObeliskV6.Bridges.Games.CrossRatio.crossNum (ObeliskV6.Forms.HarmonicQuadruple.apply g a)
      (ObeliskV6.Forms.HarmonicQuadruple.apply g b) (ObeliskV6.Forms.HarmonicQuadruple.apply g c)
      (ObeliskV6.Forms.HarmonicQuadruple.apply g d) =
    ObeliskV6.Forms.HarmonicQuadruple.det g * ObeliskV6.Forms.HarmonicQuadruple.det g *
      ObeliskV6.Bridges.Games.CrossRatio.crossNum a b c d
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CrossRatio.crossNum_apply

/--
info: 'ObeliskV6.Bridges.Games.CrossRatio.crossDen_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CrossRatio.crossDen_apply

/--
info: ObeliskV6.Bridges.Games.CrossRatio.crossDen_apply (g : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat)
  (a b c d : ObeliskV6.Bridges.Games.CrossRatio.Pt) :
  ObeliskV6.Bridges.Games.CrossRatio.crossDen (ObeliskV6.Forms.HarmonicQuadruple.apply g a)
      (ObeliskV6.Forms.HarmonicQuadruple.apply g b) (ObeliskV6.Forms.HarmonicQuadruple.apply g c)
      (ObeliskV6.Forms.HarmonicQuadruple.apply g d) =
    ObeliskV6.Forms.HarmonicQuadruple.det g * ObeliskV6.Forms.HarmonicQuadruple.det g *
      ObeliskV6.Bridges.Games.CrossRatio.crossDen a b c d
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CrossRatio.crossDen_apply

/--
info: 'ObeliskV6.Bridges.Games.CrossRatio.div_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CrossRatio.div_scale

/--
info: ObeliskV6.Bridges.Games.CrossRatio.div_scale (k x y : Rat) (hk : k ≠ 0) (hy : y ≠ 0) : k * x / (k * y) = x / y
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CrossRatio.div_scale

/--
info: 'ObeliskV6.Bridges.Games.CrossRatio.crossRatio_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CrossRatio.crossRatio_apply

/--
info: ObeliskV6.Bridges.Games.CrossRatio.crossRatio_apply (g : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat)
  (hg : ObeliskV6.Forms.HarmonicQuadruple.det g ≠ 0) (a b c d : ObeliskV6.Bridges.Games.CrossRatio.Pt)
  (hden : ObeliskV6.Bridges.Games.CrossRatio.crossDen a b c d ≠ 0) :
  ObeliskV6.Bridges.Games.CrossRatio.crossRatio (ObeliskV6.Forms.HarmonicQuadruple.apply g a)
      (ObeliskV6.Forms.HarmonicQuadruple.apply g b) (ObeliskV6.Forms.HarmonicQuadruple.apply g c)
      (ObeliskV6.Forms.HarmonicQuadruple.apply g d) =
    ObeliskV6.Bridges.Games.CrossRatio.crossRatio a b c d
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CrossRatio.crossRatio_apply

/--
info: 'ObeliskV6.Bridges.Games.CrossRatio.payoff_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CrossRatio.payoff_invariant

/--
info: ObeliskV6.Bridges.Games.CrossRatio.payoff_invariant (f : Rat → Rat) (g : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat)
  (hg : ObeliskV6.Forms.HarmonicQuadruple.det g ≠ 0) (a b c d : ObeliskV6.Bridges.Games.CrossRatio.Pt)
  (hden : ObeliskV6.Bridges.Games.CrossRatio.crossDen a b c d ≠ 0) :
  f
      (ObeliskV6.Bridges.Games.CrossRatio.crossRatio (ObeliskV6.Forms.HarmonicQuadruple.apply g a)
        (ObeliskV6.Forms.HarmonicQuadruple.apply g b) (ObeliskV6.Forms.HarmonicQuadruple.apply g c)
        (ObeliskV6.Forms.HarmonicQuadruple.apply g d)) =
    f (ObeliskV6.Bridges.Games.CrossRatio.crossRatio a b c d)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CrossRatio.payoff_invariant

/--
info: 'ObeliskV6.Bridges.Games.CrossRatio.crossNum_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CrossRatio.crossNum_swap

/--
info: ObeliskV6.Bridges.Games.CrossRatio.crossNum_swap (a b c d : ObeliskV6.Bridges.Games.CrossRatio.Pt) :
  ObeliskV6.Bridges.Games.CrossRatio.crossNum c d a b = ObeliskV6.Bridges.Games.CrossRatio.crossNum a b c d
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CrossRatio.crossNum_swap

/--
info: 'ObeliskV6.Bridges.Games.CrossRatio.crossDen_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CrossRatio.crossDen_swap

/--
info: ObeliskV6.Bridges.Games.CrossRatio.crossDen_swap (a b c d : ObeliskV6.Bridges.Games.CrossRatio.Pt) :
  ObeliskV6.Bridges.Games.CrossRatio.crossDen c d a b = ObeliskV6.Bridges.Games.CrossRatio.crossDen a b c d
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CrossRatio.crossDen_swap

/--
info: 'ObeliskV6.Bridges.Games.CrossRatio.crossRatio_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CrossRatio.crossRatio_swap

/--
info: ObeliskV6.Bridges.Games.CrossRatio.crossRatio_swap (a b c d : ObeliskV6.Bridges.Games.CrossRatio.Pt) :
  ObeliskV6.Bridges.Games.CrossRatio.crossRatio c d a b = ObeliskV6.Bridges.Games.CrossRatio.crossRatio a b c d
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CrossRatio.crossRatio_swap

/--
info: 'ObeliskV6.Bridges.Games.CrossRatio.crossNum_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CrossRatio.crossNum_flip

/--
info: ObeliskV6.Bridges.Games.CrossRatio.crossNum_flip (a b c d : ObeliskV6.Bridges.Games.CrossRatio.Pt) :
  ObeliskV6.Bridges.Games.CrossRatio.crossNum b a c d = ObeliskV6.Bridges.Games.CrossRatio.crossDen a b c d ∧
    ObeliskV6.Bridges.Games.CrossRatio.crossDen b a c d = ObeliskV6.Bridges.Games.CrossRatio.crossNum a b c d
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CrossRatio.crossNum_flip

/--
info: 'ObeliskV6.Bridges.Games.CrossRatio.shared_port_degenerate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CrossRatio.shared_port_degenerate

/--
info: ObeliskV6.Bridges.Games.CrossRatio.shared_port_degenerate (a b c d : ObeliskV6.Bridges.Games.CrossRatio.Pt)
  (h :
    ObeliskV6.Forms.HarmonicQuadruple.bracket a c = 0 ∨
      ObeliskV6.Forms.HarmonicQuadruple.bracket b d = 0 ∨
        ObeliskV6.Forms.HarmonicQuadruple.bracket a d = 0 ∨ ObeliskV6.Forms.HarmonicQuadruple.bracket b c = 0) :
  ObeliskV6.Bridges.Games.CrossRatio.crossNum a b c d = 0 ∨ ObeliskV6.Bridges.Games.CrossRatio.crossDen a b c d = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CrossRatio.shared_port_degenerate

/--
info: def ObeliskV6.Bridges.Games.CrossRatio.crossTable : (Rat → Rat) →
  (Nat → ObeliskV6.Bridges.Games.CrossRatio.Pt) →
    (Nat → ObeliskV6.Bridges.Games.CrossRatio.Pt) → Obelisk.Games.Table Nat Rat :=
fun (f : Rat → Rat) (a b : Nat → ObeliskV6.Bridges.Games.CrossRatio.Pt) (i j : Nat) =>
  f (ObeliskV6.Bridges.Games.CrossRatio.crossRatio (a i) (b i) (a j) (b j))
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.CrossRatio.crossTable

/--
info: 'ObeliskV6.Bridges.Games.CrossRatio.crossTable_commonInterest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CrossRatio.crossTable_commonInterest

/--
info: ObeliskV6.Bridges.Games.CrossRatio.crossTable_commonInterest (f : Rat → Rat)
  (a b : Nat → ObeliskV6.Bridges.Games.CrossRatio.Pt) :
  Obelisk.Games.CommonInterest (ObeliskV6.Bridges.Games.CrossRatio.crossTable f a b)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CrossRatio.crossTable_commonInterest

/--
info: 'ObeliskV6.Bridges.Games.CrossRatio.crossTable_zeroSum_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CrossRatio.crossTable_zeroSum_iff

/--
info: ObeliskV6.Bridges.Games.CrossRatio.crossTable_zeroSum_iff (f : Rat → Rat)
  (a b : Nat → ObeliskV6.Bridges.Games.CrossRatio.Pt) :
  Obelisk.Games.ZeroSum (ObeliskV6.Bridges.Games.CrossRatio.crossTable f a b) ↔
    ∀ (i j : Nat), ObeliskV6.Bridges.Games.CrossRatio.crossTable f a b i j = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CrossRatio.crossTable_zeroSum_iff

/--
info: def ObeliskV6.Bridges.Games.CrossRatio.portElement : ObeliskV6.Bridges.Games.CrossRatio.Pt →
  ObeliskV6.Bridges.Games.CrossRatio.Pt → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (c d : ObeliskV6.Bridges.Games.CrossRatio.Pt) =>
  { a := -(c.fst * d.snd + d.fst * c.snd), b := 2 * c.fst * d.fst, c := -(2 * c.snd * d.snd),
    d := c.snd * d.fst + d.snd * c.fst }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.CrossRatio.portElement

/--
info: 'ObeliskV6.Bridges.Games.CrossRatio.portElement_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CrossRatio.portElement_apply

/--
info: ObeliskV6.Bridges.Games.CrossRatio.portElement_apply (c d v : ObeliskV6.Bridges.Games.CrossRatio.Pt) :
  ObeliskV6.Forms.HarmonicQuadruple.apply (ObeliskV6.Bridges.Games.CrossRatio.portElement c d) v =
    (c.fst * ObeliskV6.Forms.HarmonicQuadruple.bracket d v + d.fst * ObeliskV6.Forms.HarmonicQuadruple.bracket c v,
      c.snd * ObeliskV6.Forms.HarmonicQuadruple.bracket d v + d.snd * ObeliskV6.Forms.HarmonicQuadruple.bracket c v)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CrossRatio.portElement_apply

/--
info: 'ObeliskV6.Bridges.Games.CrossRatio.portElement_fixes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CrossRatio.portElement_fixes

/--
info: ObeliskV6.Bridges.Games.CrossRatio.portElement_fixes (c d : ObeliskV6.Bridges.Games.CrossRatio.Pt) :
  ObeliskV6.Forms.HarmonicQuadruple.Same
      (ObeliskV6.Forms.HarmonicQuadruple.apply (ObeliskV6.Bridges.Games.CrossRatio.portElement c d) c) c ∧
    ObeliskV6.Forms.HarmonicQuadruple.Same
      (ObeliskV6.Forms.HarmonicQuadruple.apply (ObeliskV6.Bridges.Games.CrossRatio.portElement c d) d) d
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CrossRatio.portElement_fixes

/--
info: 'ObeliskV6.Bridges.Games.CrossRatio.portElement_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CrossRatio.portElement_sq

/--
info: ObeliskV6.Bridges.Games.CrossRatio.portElement_sq (c d : ObeliskV6.Bridges.Games.CrossRatio.Pt) :
  (ObeliskV6.Bridges.Games.CrossRatio.portElement c d).mul (ObeliskV6.Bridges.Games.CrossRatio.portElement c d) =
    { a := ObeliskV6.Forms.HarmonicQuadruple.bracket c d * ObeliskV6.Forms.HarmonicQuadruple.bracket c d, b := 0,
      c := 0, d := ObeliskV6.Forms.HarmonicQuadruple.bracket c d * ObeliskV6.Forms.HarmonicQuadruple.bracket c d }
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CrossRatio.portElement_sq

/--
info: 'ObeliskV6.Bridges.Games.CrossRatio.portElement_zero_infty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CrossRatio.portElement_zero_infty

/--
info: ObeliskV6.Bridges.Games.CrossRatio.portElement_zero_infty :
  ObeliskV6.Bridges.Games.CrossRatio.portElement ObeliskV6.Forms.HarmonicQuadruple.zero
      ObeliskV6.Forms.HarmonicQuadruple.infty =
    { a := -1, b := 0, c := 0, d := 1 }
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CrossRatio.portElement_zero_infty

/--
info: 'ObeliskV6.Bridges.Games.CrossRatio.portElement_one_negOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CrossRatio.portElement_one_negOne

/--
info: ObeliskV6.Bridges.Games.CrossRatio.portElement_one_negOne :
  ObeliskV6.Bridges.Games.CrossRatio.portElement ObeliskV6.Forms.HarmonicQuadruple.one
      (ObeliskV6.Forms.HarmonicQuadruple.pt (-1)) =
    { a := 0, b := -2, c := -2, d := 0 }
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CrossRatio.portElement_one_negOne

/--
info: 'ObeliskV6.Bridges.Games.CrossRatio.harmonic_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CrossRatio.harmonic_iff

/--
info: ObeliskV6.Bridges.Games.CrossRatio.harmonic_iff (a b c d : ObeliskV6.Bridges.Games.CrossRatio.Pt) :
  ObeliskV6.Forms.HarmonicQuadruple.bracket
      (ObeliskV6.Forms.HarmonicQuadruple.apply (ObeliskV6.Bridges.Games.CrossRatio.portElement c d) a) b =
    ObeliskV6.Bridges.Games.CrossRatio.crossNum a b c d + ObeliskV6.Bridges.Games.CrossRatio.crossDen a b c d
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CrossRatio.harmonic_iff

/--
info: 'ObeliskV6.Bridges.Games.CrossRatio.harmonic_sends_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CrossRatio.harmonic_sends_iff

/--
info: ObeliskV6.Bridges.Games.CrossRatio.harmonic_sends_iff (a b c d : ObeliskV6.Bridges.Games.CrossRatio.Pt) :
  ObeliskV6.Forms.HarmonicQuadruple.Same
      (ObeliskV6.Forms.HarmonicQuadruple.apply (ObeliskV6.Bridges.Games.CrossRatio.portElement c d) a) b ↔
    ObeliskV6.Bridges.Games.CrossRatio.crossNum a b c d = -ObeliskV6.Bridges.Games.CrossRatio.crossDen a b c d
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CrossRatio.harmonic_sends_iff

/--
info: 'ObeliskV6.Bridges.Games.CrossRatio.harmonic_mutual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CrossRatio.harmonic_mutual

/--
info: ObeliskV6.Bridges.Games.CrossRatio.harmonic_mutual (a b c d : ObeliskV6.Bridges.Games.CrossRatio.Pt) :
  ObeliskV6.Forms.HarmonicQuadruple.Same
      (ObeliskV6.Forms.HarmonicQuadruple.apply (ObeliskV6.Bridges.Games.CrossRatio.portElement c d) a) b ↔
    ObeliskV6.Forms.HarmonicQuadruple.Same
      (ObeliskV6.Forms.HarmonicQuadruple.apply (ObeliskV6.Bridges.Games.CrossRatio.portElement a b) c) d
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CrossRatio.harmonic_mutual

/--
info: 'ObeliskV6.Bridges.Games.CrossRatio.dualities_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CrossRatio.dualities_harmonic

/--
info: ObeliskV6.Bridges.Games.CrossRatio.dualities_harmonic :
  ObeliskV6.Forms.HarmonicQuadruple.Same
      (ObeliskV6.Forms.HarmonicQuadruple.apply
        (ObeliskV6.Bridges.Games.CrossRatio.portElement ObeliskV6.Forms.HarmonicQuadruple.zero
          ObeliskV6.Forms.HarmonicQuadruple.infty)
        ObeliskV6.Forms.HarmonicQuadruple.one)
      (ObeliskV6.Forms.HarmonicQuadruple.pt (-1)) ∧
    ObeliskV6.Forms.HarmonicQuadruple.Same
      (ObeliskV6.Forms.HarmonicQuadruple.apply
        (ObeliskV6.Bridges.Games.CrossRatio.portElement ObeliskV6.Forms.HarmonicQuadruple.one
          (ObeliskV6.Forms.HarmonicQuadruple.pt (-1)))
        ObeliskV6.Forms.HarmonicQuadruple.zero)
      ObeliskV6.Forms.HarmonicQuadruple.infty
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CrossRatio.dualities_harmonic

/--
info: def ObeliskV6.Bridges.Games.CrossRatio.portTraceless : ObeliskV6.Bridges.Games.CrossRatio.Pt →
  ObeliskV6.Bridges.Games.CrossRatio.Pt → ObeliskV6.Forms.Traceless.Traceless :=
fun (c d : ObeliskV6.Bridges.Games.CrossRatio.Pt) =>
  { a := -(c.fst * d.snd + d.fst * c.snd), b := 2 * c.fst * d.fst, c := -(2 * c.snd * d.snd) }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.CrossRatio.portTraceless

/--
info: 'ObeliskV6.Bridges.Games.CrossRatio.portTraceless_matrix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CrossRatio.portTraceless_matrix

/--
info: ObeliskV6.Bridges.Games.CrossRatio.portTraceless_matrix (c d : ObeliskV6.Bridges.Games.CrossRatio.Pt) :
  (ObeliskV6.Bridges.Games.CrossRatio.portTraceless c d).matrix = ObeliskV6.Bridges.Games.CrossRatio.portElement c d
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CrossRatio.portTraceless_matrix

/--
info: 'ObeliskV6.Bridges.Games.CrossRatio.portTraceless_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CrossRatio.portTraceless_sq

/--
info: ObeliskV6.Bridges.Games.CrossRatio.portTraceless_sq (c d : ObeliskV6.Bridges.Games.CrossRatio.Pt) :
  (ObeliskV6.Bridges.Games.CrossRatio.portTraceless c d).sq =
    ObeliskV6.Forms.HarmonicQuadruple.bracket c d * ObeliskV6.Forms.HarmonicQuadruple.bracket c d
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CrossRatio.portTraceless_sq

/--
info: 'ObeliskV6.Bridges.Games.CrossRatio.portTraceless_fix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CrossRatio.portTraceless_fix

/--
info: ObeliskV6.Bridges.Games.CrossRatio.portTraceless_fix (c d v : ObeliskV6.Bridges.Games.CrossRatio.Pt) :
  (ObeliskV6.Bridges.Games.CrossRatio.portTraceless c d).fixPoly v.fst v.snd =
    -(2 * (ObeliskV6.Forms.HarmonicQuadruple.bracket c v * ObeliskV6.Forms.HarmonicQuadruple.bracket d v))
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CrossRatio.portTraceless_fix

/--
info: 'ObeliskV6.Bridges.Games.CrossRatio.mul_self_pos''' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CrossRatio.mul_self_pos''

/--
info: ObeliskV6.Bridges.Games.CrossRatio.mul_self_pos'' (x : Rat) (hx : x ≠ 0) : 0 < x * x
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CrossRatio.mul_self_pos''

/--
info: 'ObeliskV6.Bridges.Games.CrossRatio.portTraceless_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CrossRatio.portTraceless_exterior

/--
info: ObeliskV6.Bridges.Games.CrossRatio.portTraceless_exterior (c d : ObeliskV6.Bridges.Games.CrossRatio.Pt)
  (h : ObeliskV6.Forms.HarmonicQuadruple.bracket c d ≠ 0) :
  ObeliskV6.Forms.SharedPort.Exterior (ObeliskV6.Bridges.Games.CrossRatio.portTraceless c d)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CrossRatio.portTraceless_exterior

/--
info: 'ObeliskV6.Bridges.Games.CrossRatio.portTraceless_port' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CrossRatio.portTraceless_port

/--
info: ObeliskV6.Bridges.Games.CrossRatio.portTraceless_port (c d : ObeliskV6.Bridges.Games.CrossRatio.Pt)
  (hc : c.fst ≠ 0 ∨ c.snd ≠ 0) (hd : d.fst ≠ 0 ∨ d.snd ≠ 0) :
  ObeliskV6.Forms.SharedPort.Port (ObeliskV6.Bridges.Games.CrossRatio.portTraceless c d) c.fst c.snd ∧
    ObeliskV6.Forms.SharedPort.Port (ObeliskV6.Bridges.Games.CrossRatio.portTraceless c d) d.fst d.snd
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CrossRatio.portTraceless_port

/--
info: 'ObeliskV6.Bridges.Games.CrossRatio.agents_share_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CrossRatio.agents_share_one

/--
info: ObeliskV6.Bridges.Games.CrossRatio.agents_share_one (c d e : ObeliskV6.Bridges.Games.CrossRatio.Pt)
  (hc : c.fst ≠ 0 ∨ c.snd ≠ 0) (hd : d.fst ≠ 0 ∨ d.snd ≠ 0) (hcd : ObeliskV6.Forms.HarmonicQuadruple.bracket c d ≠ 0)
  (hde : ObeliskV6.Forms.HarmonicQuadruple.bracket d e ≠ 0) :
  ObeliskV6.Forms.SharedPort.SharesOne (ObeliskV6.Bridges.Games.CrossRatio.portTraceless c d)
      (ObeliskV6.Bridges.Games.CrossRatio.portTraceless c e) ∧
    (ObeliskV6.Bridges.Games.CrossRatio.portTraceless c d).comm (ObeliskV6.Bridges.Games.CrossRatio.portTraceless c e) ≠
        ObeliskV6.Forms.Traceless.Traceless.zero ∧
      ((ObeliskV6.Bridges.Games.CrossRatio.portTraceless c d).comm
            (ObeliskV6.Bridges.Games.CrossRatio.portTraceless c e)).sq =
        0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CrossRatio.agents_share_one
