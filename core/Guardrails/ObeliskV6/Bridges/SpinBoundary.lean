import ObeliskV6.Bridges.SpinBoundary

/-! # Guard entries for `ObeliskV6.Bridges.SpinBoundary`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.SpinBoundary — `core/ObeliskV6/Bridges/SpinBoundary.lean` -/

/--
info: 'ObeliskV6.Bridges.SpinBoundary.word_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinBoundary.word_square

/--
info: ObeliskV6.Bridges.SpinBoundary.word_square :
  (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
      (ObeliskV6.Bridges.SignedWords.W a).matrix.mul (ObeliskV6.Bridges.SignedWords.W a).matrix ==
        if (ObeliskV6.Bridges.OneFormSandwich.qf a == 1) = true then ObeliskV6.Forms.HarmonicQuadruple.M2.one.neg
        else ObeliskV6.Forms.HarmonicQuadruple.M2.one) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinBoundary.word_square

/--
info: def ObeliskV6.Bridges.SpinBoundary.tX : ObeliskV6.Forms.Traceless.Traceless :=
{ a := 0, b := 1, c := 1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinBoundary.tX

/--
info: def ObeliskV6.Bridges.SpinBoundary.tZ : ObeliskV6.Forms.Traceless.Traceless :=
{ a := 1, b := 0, c := 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinBoundary.tZ

/--
info: def ObeliskV6.Bridges.SpinBoundary.tXZ : ObeliskV6.Forms.Traceless.Traceless :=
{ a := 0, b := -1, c := 1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinBoundary.tXZ

/--
info: 'ObeliskV6.Bridges.SpinBoundary.words_are_traceless' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinBoundary.words_are_traceless

/--
info: ObeliskV6.Bridges.SpinBoundary.words_are_traceless :
  (ObeliskV6.Bridges.SignedWords.W ObeliskV6.Bridges.LadderBoundaries.gX).matrix = { a := 0, b := 1, c := 1, d := 0 } ∧
    (ObeliskV6.Bridges.SignedWords.W ObeliskV6.Bridges.LadderBoundaries.gZ).matrix =
        { a := 1, b := 0, c := 0, d := -1 } ∧
      (ObeliskV6.Bridges.SignedWords.W ObeliskV6.Bridges.LadderBoundaries.gXZ).matrix =
        { a := 0, b := -1, c := 1, d := 0 }
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinBoundary.words_are_traceless

/--
info: 'ObeliskV6.Bridges.SpinBoundary.traceless_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinBoundary.traceless_sign

/--
info: ObeliskV6.Bridges.SpinBoundary.traceless_sign :
  ObeliskV6.Bridges.SpinBoundary.tX.sq =
      1 - 2 * (↑(ObeliskV6.Bridges.OneFormSandwich.qf ObeliskV6.Bridges.LadderBoundaries.gX) : Rat) ∧
    ObeliskV6.Bridges.SpinBoundary.tZ.sq =
        1 - 2 * (↑(ObeliskV6.Bridges.OneFormSandwich.qf ObeliskV6.Bridges.LadderBoundaries.gZ) : Rat) ∧
      ObeliskV6.Bridges.SpinBoundary.tXZ.sq =
          1 - 2 * (↑(ObeliskV6.Bridges.OneFormSandwich.qf ObeliskV6.Bridges.LadderBoundaries.gXZ) : Rat) ∧
        0 < ObeliskV6.Bridges.SpinBoundary.tX.sq ∧
          0 < ObeliskV6.Bridges.SpinBoundary.tZ.sq ∧ ObeliskV6.Bridges.SpinBoundary.tXZ.sq < 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinBoundary.traceless_sign

/--
info: 'ObeliskV6.Bridges.SpinBoundary.surface_ratio' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinBoundary.surface_ratio

/--
info: ObeliskV6.Bridges.SpinBoundary.surface_ratio :
  ObeliskV6.Fusion.TermCount.terms 2 ObeliskV6.Fusion.TermCount.S3 = 1 ∧
    ObeliskV6.Fusion.TermCount.terms 2 ObeliskV6.Fusion.TermCount.L31 = 1 ∧
      ObeliskV6.Fusion.TermCount.terms 2 ObeliskV6.Fusion.TermCount.RP3 = 2 ∧
        ObeliskV6.Fusion.TermCount.terms 2 ObeliskV6.Fusion.TermCount.S1S2 = 2 ∧
          ObeliskV6.Fusion.TermCount.terms 2 ObeliskV6.Fusion.TermCount.T3 = 8 ∧
            ([ObeliskV6.Fusion.TermCount.S3, ObeliskV6.Fusion.TermCount.L31, ObeliskV6.Fusion.TermCount.RP3,
                    ObeliskV6.Fusion.TermCount.S1S2, ObeliskV6.Fusion.TermCount.T3].all
                fun (M : Nat × List Nat) => ObeliskV6.Fusion.TermCount.terms 2 M != 2 * 2) =
              true
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinBoundary.surface_ratio

/--
info: def ObeliskV6.Bridges.SpinBoundary.mob : ObeliskV6.Forms.Gauss.GQ →
  ObeliskV6.Forms.Gauss.GQ →
    ObeliskV6.Forms.Gauss.GQ →
      ObeliskV6.Forms.Gauss.GQ →
        ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ → ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ :=
fun (a b c d : ObeliskV6.Forms.Gauss.GQ) (p : ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ) =>
  (a * p.fst + b * p.snd, c * p.fst + d * p.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinBoundary.mob

/--
info: def ObeliskV6.Bridges.SpinBoundary.same : ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ →
  ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ → Prop :=
fun (p q : ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ) => p.fst * q.snd - p.snd * q.fst = 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinBoundary.same

/--
info: def ObeliskV6.Bridges.SpinBoundary.zInf : ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ :=
(1, 0)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinBoundary.zInf

/--
info: def ObeliskV6.Bridges.SpinBoundary.zZero : ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ :=
(0, 1)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinBoundary.zZero

/--
info: def ObeliskV6.Bridges.SpinBoundary.xOne : ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ :=
(1, 1)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinBoundary.xOne

/--
info: def ObeliskV6.Bridges.SpinBoundary.xMinus : ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ :=
(-1, 1)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinBoundary.xMinus

/--
info: def ObeliskV6.Bridges.SpinBoundary.yI : ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ :=
(ObeliskV6.Forms.Gauss.GQ.I, 1)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinBoundary.yI

/--
info: def ObeliskV6.Bridges.SpinBoundary.yMinusI : ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ :=
(-ObeliskV6.Forms.Gauss.GQ.I, 1)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinBoundary.yMinusI

/--
info: def ObeliskV6.Bridges.SpinBoundary.dual : ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ →
  ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ :=
fun (p : ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ) => ObeliskV6.Bridges.SpinBoundary.mob 1 1 1 (-1) p
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinBoundary.dual

/--
info: def ObeliskV6.Bridges.SpinBoundary.trial : ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ →
  ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ :=
fun (p : ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ) =>
  ObeliskV6.Bridges.SpinBoundary.mob 1 1 ObeliskV6.Forms.Gauss.GQ.I (-ObeliskV6.Forms.Gauss.GQ.I) p
-/
#guard_msgs in
#print ObeliskV6.Bridges.SpinBoundary.trial

/--
info: 'ObeliskV6.Bridges.SpinBoundary.duality_on_ports' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinBoundary.duality_on_ports

/--
info: ObeliskV6.Bridges.SpinBoundary.duality_on_ports :
  ObeliskV6.Bridges.SpinBoundary.same (ObeliskV6.Bridges.SpinBoundary.dual ObeliskV6.Bridges.SpinBoundary.zInf)
      ObeliskV6.Bridges.SpinBoundary.xOne ∧
    ObeliskV6.Bridges.SpinBoundary.same (ObeliskV6.Bridges.SpinBoundary.dual ObeliskV6.Bridges.SpinBoundary.zZero)
        ObeliskV6.Bridges.SpinBoundary.xMinus ∧
      ObeliskV6.Bridges.SpinBoundary.same (ObeliskV6.Bridges.SpinBoundary.dual ObeliskV6.Bridges.SpinBoundary.xOne)
          ObeliskV6.Bridges.SpinBoundary.zInf ∧
        ObeliskV6.Bridges.SpinBoundary.same (ObeliskV6.Bridges.SpinBoundary.dual ObeliskV6.Bridges.SpinBoundary.xMinus)
            ObeliskV6.Bridges.SpinBoundary.zZero ∧
          ObeliskV6.Bridges.SpinBoundary.same (ObeliskV6.Bridges.SpinBoundary.dual ObeliskV6.Bridges.SpinBoundary.yI)
              ObeliskV6.Bridges.SpinBoundary.yMinusI ∧
            ObeliskV6.Bridges.SpinBoundary.same
              (ObeliskV6.Bridges.SpinBoundary.dual ObeliskV6.Bridges.SpinBoundary.yMinusI)
              ObeliskV6.Bridges.SpinBoundary.yI
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinBoundary.duality_on_ports

/--
info: 'ObeliskV6.Bridges.SpinBoundary.triality_on_ports' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinBoundary.triality_on_ports

/--
info: ObeliskV6.Bridges.SpinBoundary.triality_on_ports :
  ObeliskV6.Bridges.SpinBoundary.same (ObeliskV6.Bridges.SpinBoundary.trial ObeliskV6.Bridges.SpinBoundary.xOne)
      ObeliskV6.Bridges.SpinBoundary.zInf ∧
    ObeliskV6.Bridges.SpinBoundary.same (ObeliskV6.Bridges.SpinBoundary.trial ObeliskV6.Bridges.SpinBoundary.xMinus)
        ObeliskV6.Bridges.SpinBoundary.zZero ∧
      ObeliskV6.Bridges.SpinBoundary.same (ObeliskV6.Bridges.SpinBoundary.trial ObeliskV6.Bridges.SpinBoundary.zInf)
          ObeliskV6.Bridges.SpinBoundary.yMinusI ∧
        ObeliskV6.Bridges.SpinBoundary.same (ObeliskV6.Bridges.SpinBoundary.trial ObeliskV6.Bridges.SpinBoundary.zZero)
            ObeliskV6.Bridges.SpinBoundary.yI ∧
          ObeliskV6.Bridges.SpinBoundary.same (ObeliskV6.Bridges.SpinBoundary.trial ObeliskV6.Bridges.SpinBoundary.yI)
              ObeliskV6.Bridges.SpinBoundary.xMinus ∧
            ObeliskV6.Bridges.SpinBoundary.same
              (ObeliskV6.Bridges.SpinBoundary.trial ObeliskV6.Bridges.SpinBoundary.yMinusI)
              ObeliskV6.Bridges.SpinBoundary.xOne
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinBoundary.triality_on_ports

/--
info: 'ObeliskV6.Bridges.SpinBoundary.duality_real' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinBoundary.duality_real

/--
info: ObeliskV6.Bridges.SpinBoundary.duality_real : ObeliskV6.Forms.Gauss.GQ.im 1 = 0 ∧ (-1).im = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinBoundary.duality_real

/--
info: 'ObeliskV6.Bridges.SpinBoundary.triality_not_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SpinBoundary.triality_not_real

/--
info: ObeliskV6.Bridges.SpinBoundary.triality_not_real :
  ObeliskV6.Bridges.SpinBoundary.same (ObeliskV6.Bridges.SpinBoundary.trial ObeliskV6.Bridges.SpinBoundary.zZero)
      ObeliskV6.Bridges.SpinBoundary.yI ∧
    ∀ (u w : Rat),
      ObeliskV6.Bridges.SpinBoundary.same ({ re := u, im := 0 }, { re := w, im := 0 })
          ObeliskV6.Bridges.SpinBoundary.yI →
        u = 0 ∧ w = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.SpinBoundary.triality_not_real
