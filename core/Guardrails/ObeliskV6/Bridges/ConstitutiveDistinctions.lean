import ObeliskV6.Bridges.ConstitutiveDistinctions

/-! # Guard entries for `ObeliskV6.Bridges.ConstitutiveDistinctions`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.ConstitutiveDistinctions — `core/ObeliskV6/Bridges/ConstitutiveDistinctions.lean` -/

/--
info: def ObeliskV6.Bridges.ConstitutiveDistinctions.smulM : Rat →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (k : Rat) (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) =>
  { a := k * M.a, b := k * M.b, c := k * M.c, d := k * M.d }
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConstitutiveDistinctions.smulM

/--
info: def ObeliskV6.Bridges.ConstitutiveDistinctions.addM : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (M N : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) =>
  { a := M.a + N.a, b := M.b + N.b, c := M.c + N.c, d := M.d + N.d }
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConstitutiveDistinctions.addM

/--
info: def ObeliskV6.Bridges.ConstitutiveDistinctions.adjM : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) => { a := M.d, b := -M.b, c := -M.c, d := M.a }
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConstitutiveDistinctions.adjM

/--
info: def ObeliskV6.Bridges.ConstitutiveDistinctions.invM : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) =>
  ObeliskV6.Bridges.ConstitutiveDistinctions.smulM (ObeliskV6.Forms.HarmonicQuadruple.det M)⁻¹
    (ObeliskV6.Bridges.ConstitutiveDistinctions.adjM M)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConstitutiveDistinctions.invM

/--
info: def ObeliskV6.Bridges.ConstitutiveDistinctions.traceM : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → Rat :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) => M.a + M.d
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConstitutiveDistinctions.traceM

/--
info: def ObeliskV6.Bridges.ConstitutiveDistinctions.vecAdd : Rat × Rat → Rat × Rat → Rat × Rat :=
fun (u v : Rat × Rat) => (u.fst + v.fst, u.snd + v.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConstitutiveDistinctions.vecAdd

/--
info: def ObeliskV6.Bridges.ConstitutiveDistinctions.vecSmul : Rat → Rat × Rat → Rat × Rat :=
fun (k : Rat) (u : Rat × Rat) => (k * u.fst, k * u.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConstitutiveDistinctions.vecSmul

/--
info: def ObeliskV6.Bridges.ConstitutiveDistinctions.matApply : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat →
  Rat × Rat → Rat × Rat :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) (p : Rat × Rat) =>
  (M.a * p.fst + M.b * p.snd, M.c * p.fst + M.d * p.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConstitutiveDistinctions.matApply

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.mul_adjM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.mul_adjM

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.mul_adjM (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) :
  M.mul (ObeliskV6.Bridges.ConstitutiveDistinctions.adjM M) =
    ObeliskV6.Bridges.ConstitutiveDistinctions.smulM (ObeliskV6.Forms.HarmonicQuadruple.det M)
      ObeliskV6.Forms.HarmonicQuadruple.M2.one
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.mul_adjM

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.adjM_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.adjM_mul

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.adjM_mul (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) :
  (ObeliskV6.Bridges.ConstitutiveDistinctions.adjM M).mul M =
    ObeliskV6.Bridges.ConstitutiveDistinctions.smulM (ObeliskV6.Forms.HarmonicQuadruple.det M)
      ObeliskV6.Forms.HarmonicQuadruple.M2.one
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.adjM_mul

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.mul_smulM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.mul_smulM

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.mul_smulM (k : Rat) (M N : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) :
  M.mul (ObeliskV6.Bridges.ConstitutiveDistinctions.smulM k N) =
    ObeliskV6.Bridges.ConstitutiveDistinctions.smulM k (M.mul N)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.mul_smulM

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.smulM_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.smulM_mul

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.smulM_mul (k : Rat) (M N : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) :
  (ObeliskV6.Bridges.ConstitutiveDistinctions.smulM k M).mul N =
    ObeliskV6.Bridges.ConstitutiveDistinctions.smulM k (M.mul N)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.smulM_mul

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.smulM_smulM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.smulM_smulM

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.smulM_smulM (k l : Rat) (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) :
  ObeliskV6.Bridges.ConstitutiveDistinctions.smulM k (ObeliskV6.Bridges.ConstitutiveDistinctions.smulM l M) =
    ObeliskV6.Bridges.ConstitutiveDistinctions.smulM (k * l) M
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.smulM_smulM

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.smulM_one_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.smulM_one_mul

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.smulM_one_mul (k : Rat) (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) :
  (ObeliskV6.Bridges.ConstitutiveDistinctions.smulM k ObeliskV6.Forms.HarmonicQuadruple.M2.one).mul M =
    ObeliskV6.Bridges.ConstitutiveDistinctions.smulM k M
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.smulM_one_mul

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.mul_smulM_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.mul_smulM_one

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.mul_smulM_one (k : Rat) (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) :
  M.mul (ObeliskV6.Bridges.ConstitutiveDistinctions.smulM k ObeliskV6.Forms.HarmonicQuadruple.M2.one) =
    ObeliskV6.Bridges.ConstitutiveDistinctions.smulM k M
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.mul_smulM_one

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.mul_invM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.mul_invM

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.mul_invM {M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat}
  (hM : ObeliskV6.Forms.HarmonicQuadruple.det M ≠ 0) :
  M.mul (ObeliskV6.Bridges.ConstitutiveDistinctions.invM M) = ObeliskV6.Forms.HarmonicQuadruple.M2.one
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.mul_invM

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.invM_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.invM_mul

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.invM_mul {M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat}
  (hM : ObeliskV6.Forms.HarmonicQuadruple.det M ≠ 0) :
  (ObeliskV6.Bridges.ConstitutiveDistinctions.invM M).mul M = ObeliskV6.Forms.HarmonicQuadruple.M2.one
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.invM_mul

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.det_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.det_mul

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.det_mul (M N : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) :
  ObeliskV6.Forms.HarmonicQuadruple.det (M.mul N) =
    ObeliskV6.Forms.HarmonicQuadruple.det M * ObeliskV6.Forms.HarmonicQuadruple.det N
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.det_mul

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.mul_assocM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.mul_assocM

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.mul_assocM (A B C : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) :
  (A.mul B).mul C = A.mul (B.mul C)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.mul_assocM

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.det_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.det_conj

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.det_conj {P M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat}
  (hP : ObeliskV6.Forms.HarmonicQuadruple.det P ≠ 0) :
  ObeliskV6.Forms.HarmonicQuadruple.det (((ObeliskV6.Bridges.ConstitutiveDistinctions.invM P).mul M).mul P) =
    ObeliskV6.Forms.HarmonicQuadruple.det M
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.det_conj

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.matApply_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.matApply_mul

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.matApply_mul (M N : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat)
  (p : Rat × Rat) :
  ObeliskV6.Bridges.ConstitutiveDistinctions.matApply (M.mul N) p =
    ObeliskV6.Bridges.ConstitutiveDistinctions.matApply M (ObeliskV6.Bridges.ConstitutiveDistinctions.matApply N p)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.matApply_mul

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.matApply_invM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.matApply_invM

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.matApply_invM {P : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat}
  (hP : ObeliskV6.Forms.HarmonicQuadruple.det P ≠ 0) (p : Rat × Rat) :
  ObeliskV6.Bridges.ConstitutiveDistinctions.matApply (ObeliskV6.Bridges.ConstitutiveDistinctions.invM P)
      (ObeliskV6.Bridges.ConstitutiveDistinctions.matApply P p) =
    p
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.matApply_invM

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.sends_iff_bracket' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.sends_iff_bracket

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.sends_iff_bracket (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat)
  (p q : Rat × Rat) :
  ObeliskV6.Forms.HarmonicQuadruple.Sends M p q ↔
    ObeliskV6.Forms.HarmonicQuadruple.bracket (ObeliskV6.Bridges.ConstitutiveDistinctions.matApply M p) q = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.sends_iff_bracket

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.bracket_matApply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.bracket_matApply

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.bracket_matApply (P : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat)
  (u v : Rat × Rat) :
  ObeliskV6.Forms.HarmonicQuadruple.bracket (ObeliskV6.Bridges.ConstitutiveDistinctions.matApply P u)
      (ObeliskV6.Bridges.ConstitutiveDistinctions.matApply P v) =
    ObeliskV6.Forms.HarmonicQuadruple.det P * ObeliskV6.Forms.HarmonicQuadruple.bracket u v
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.bracket_matApply

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.sends_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.sends_conj

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.sends_conj {P M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat}
  (hP : ObeliskV6.Forms.HarmonicQuadruple.det P ≠ 0) (u v : Rat × Rat) :
  ObeliskV6.Forms.HarmonicQuadruple.Sends (((ObeliskV6.Bridges.ConstitutiveDistinctions.invM P).mul M).mul P) u v ↔
    ObeliskV6.Forms.HarmonicQuadruple.Sends M (ObeliskV6.Bridges.ConstitutiveDistinctions.matApply P u)
      (ObeliskV6.Bridges.ConstitutiveDistinctions.matApply P v)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.sends_conj

/--
info: structure ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame : Type
number of parameters: 0
fields:
  ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.vIs : Rat × Rat
  ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.vIsNot : Rat × Rat
  ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.vBoth : Rat × Rat
  ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.vNeither : Rat × Rat
  ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.S₁ : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat
  ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.S₂ : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat
  ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.indep : ObeliskV6.Forms.HarmonicQuadruple.bracket self.vIs
        self.vIsNot ≠
      0
  ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.both_ne_is : ObeliskV6.Forms.HarmonicQuadruple.bracket
        self.vBoth self.vIs ≠
      0
  ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.both_ne_isNot : ObeliskV6.Forms.HarmonicQuadruple.bracket
        self.vBoth self.vIsNot ≠
      0
  ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.neither_ne_both : ObeliskV6.Forms.HarmonicQuadruple.bracket
        self.vNeither self.vBoth ≠
      0
  ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.det_S₁ : ObeliskV6.Forms.HarmonicQuadruple.det self.S₁ ≠ 0
  ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.det_S₂ : ObeliskV6.Forms.HarmonicQuadruple.det self.S₂ ≠ 0
  ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.S₁_swaps_is : ObeliskV6.Forms.HarmonicQuadruple.Sends
      self.S₁ self.vIs self.vIsNot
  ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.S₁_swaps_isNot : ObeliskV6.Forms.HarmonicQuadruple.Sends
      self.S₁ self.vIsNot self.vIs
  ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.S₁_fixes_both : ObeliskV6.Forms.HarmonicQuadruple.Sends
      self.S₁ self.vBoth self.vBoth
  ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.S₁_fixes_neither : ObeliskV6.Forms.HarmonicQuadruple.Sends
      self.S₁ self.vNeither self.vNeither
  ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.S₂_fixes_is : ObeliskV6.Forms.HarmonicQuadruple.Sends
      self.S₂ self.vIs self.vIs
  ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.S₂_fixes_isNot : ObeliskV6.Forms.HarmonicQuadruple.Sends
      self.S₂ self.vIsNot self.vIsNot
  ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.S₂_swaps_both : ObeliskV6.Forms.HarmonicQuadruple.Sends
      self.S₂ self.vBoth self.vNeither
  ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.S₂_swaps_neither : ObeliskV6.Forms.HarmonicQuadruple.Sends
      self.S₂ self.vNeither self.vBoth
constructor:
  ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.mk (vIs vIsNot vBoth vNeither : Rat × Rat)
    (S₁ S₂ : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat)
    (indep : ObeliskV6.Forms.HarmonicQuadruple.bracket vIs vIsNot ≠ 0)
    (both_ne_is : ObeliskV6.Forms.HarmonicQuadruple.bracket vBoth vIs ≠ 0)
    (both_ne_isNot : ObeliskV6.Forms.HarmonicQuadruple.bracket vBoth vIsNot ≠ 0)
    (neither_ne_both : ObeliskV6.Forms.HarmonicQuadruple.bracket vNeither vBoth ≠ 0)
    (det_S₁ : ObeliskV6.Forms.HarmonicQuadruple.det S₁ ≠ 0) (det_S₂ : ObeliskV6.Forms.HarmonicQuadruple.det S₂ ≠ 0)
    (S₁_swaps_is : ObeliskV6.Forms.HarmonicQuadruple.Sends S₁ vIs vIsNot)
    (S₁_swaps_isNot : ObeliskV6.Forms.HarmonicQuadruple.Sends S₁ vIsNot vIs)
    (S₁_fixes_both : ObeliskV6.Forms.HarmonicQuadruple.Sends S₁ vBoth vBoth)
    (S₁_fixes_neither : ObeliskV6.Forms.HarmonicQuadruple.Sends S₁ vNeither vNeither)
    (S₂_fixes_is : ObeliskV6.Forms.HarmonicQuadruple.Sends S₂ vIs vIs)
    (S₂_fixes_isNot : ObeliskV6.Forms.HarmonicQuadruple.Sends S₂ vIsNot vIsNot)
    (S₂_swaps_both : ObeliskV6.Forms.HarmonicQuadruple.Sends S₂ vBoth vNeither)
    (S₂_swaps_neither : ObeliskV6.Forms.HarmonicQuadruple.Sends S₂ vNeither vBoth) :
    ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame

/--
info: def ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.alpha : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame →
  Rat :=
fun (F : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame) =>
  ObeliskV6.Forms.HarmonicQuadruple.bracket F.vBoth F.vIsNot / ObeliskV6.Forms.HarmonicQuadruple.bracket F.vIs F.vIsNot
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.alpha

/--
info: def ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.betaCoeff : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame →
  Rat :=
fun (F : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame) =>
  ObeliskV6.Forms.HarmonicQuadruple.bracket F.vIs F.vBoth / ObeliskV6.Forms.HarmonicQuadruple.bracket F.vIs F.vIsNot
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.betaCoeff

/--
info: def ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.u₁ : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame →
  Rat × Rat :=
fun (F : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame) =>
  ObeliskV6.Bridges.ConstitutiveDistinctions.vecSmul F.alpha F.vIs
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.u₁

/--
info: def ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.u₂ : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame →
  Rat × Rat :=
fun (F : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame) =>
  ObeliskV6.Bridges.ConstitutiveDistinctions.vecSmul F.betaCoeff F.vIsNot
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.u₂

/--
info: def ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.frameMat : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (F : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame) =>
  { a := F.u₂.fst, b := F.u₁.fst, c := F.u₂.snd, d := F.u₁.snd }
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.frameMat

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.alpha_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.alpha_ne_zero

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.alpha_ne_zero
  (F : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame) : F.alpha ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.alpha_ne_zero

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.betaCoeff_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.betaCoeff_ne_zero

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.betaCoeff_ne_zero
  (F : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame) : F.betaCoeff ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.betaCoeff_ne_zero

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.frame_sum_eq_both' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.frame_sum_eq_both

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.frame_sum_eq_both
  (F : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame) :
  ObeliskV6.Bridges.ConstitutiveDistinctions.vecAdd F.u₁ F.u₂ = F.vBoth
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.frame_sum_eq_both

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.det_frameMat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.det_frameMat

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.det_frameMat
  (F : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame) :
  ObeliskV6.Forms.HarmonicQuadruple.det F.frameMat ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.det_frameMat

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.frameMat_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.frameMat_zero

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.frameMat_zero
  (F : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame) :
  ObeliskV6.Bridges.ConstitutiveDistinctions.matApply F.frameMat ObeliskV6.Forms.HarmonicQuadruple.zero = F.u₁
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.frameMat_zero

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.frameMat_infty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.frameMat_infty

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.frameMat_infty
  (F : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame) :
  ObeliskV6.Bridges.ConstitutiveDistinctions.matApply F.frameMat ObeliskV6.Forms.HarmonicQuadruple.infty = F.u₂
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.frameMat_infty

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.frameMat_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.frameMat_one

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.frameMat_one
  (F : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame) :
  ObeliskV6.Bridges.ConstitutiveDistinctions.matApply F.frameMat ObeliskV6.Forms.HarmonicQuadruple.one = F.vBoth
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.frameMat_one

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.sends_smul_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.sends_smul_left

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.sends_smul_left
  (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) (k : Rat) (p q : Rat × Rat)
  (h : ObeliskV6.Forms.HarmonicQuadruple.Sends M p q) :
  ObeliskV6.Forms.HarmonicQuadruple.Sends M (ObeliskV6.Bridges.ConstitutiveDistinctions.vecSmul k p) q
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.sends_smul_left

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.sends_smul_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.sends_smul_right

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.sends_smul_right
  (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) (k : Rat) (p q : Rat × Rat)
  (h : ObeliskV6.Forms.HarmonicQuadruple.Sends M p q) :
  ObeliskV6.Forms.HarmonicQuadruple.Sends M p (ObeliskV6.Bridges.ConstitutiveDistinctions.vecSmul k q)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.sends_smul_right

/--
info: def ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.nCoord : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame →
  Rat × Rat :=
fun (F : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame) =>
  ObeliskV6.Bridges.ConstitutiveDistinctions.matApply (ObeliskV6.Bridges.ConstitutiveDistinctions.invM F.frameMat)
    F.vNeither
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.nCoord

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.frameMat_nCoord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.frameMat_nCoord

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.frameMat_nCoord
  (F : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame) :
  ObeliskV6.Bridges.ConstitutiveDistinctions.matApply F.frameMat F.nCoord = F.vNeither
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.frameMat_nCoord

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.conj_S₂_fixes_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.conj_S₂_fixes_zero

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.conj_S₂_fixes_zero
  (F : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame) :
  ObeliskV6.Forms.HarmonicQuadruple.Sends
    (((ObeliskV6.Bridges.ConstitutiveDistinctions.invM F.frameMat).mul F.S₂).mul F.frameMat)
    ObeliskV6.Forms.HarmonicQuadruple.zero ObeliskV6.Forms.HarmonicQuadruple.zero
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.conj_S₂_fixes_zero

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.conj_S₂_fixes_infty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.conj_S₂_fixes_infty

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.conj_S₂_fixes_infty
  (F : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame) :
  ObeliskV6.Forms.HarmonicQuadruple.Sends
    (((ObeliskV6.Bridges.ConstitutiveDistinctions.invM F.frameMat).mul F.S₂).mul F.frameMat)
    ObeliskV6.Forms.HarmonicQuadruple.infty ObeliskV6.Forms.HarmonicQuadruple.infty
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.conj_S₂_fixes_infty

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.conj_S₂_swaps_one_nCoord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.conj_S₂_swaps_one_nCoord

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.conj_S₂_swaps_one_nCoord
  (F : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame) :
  ObeliskV6.Forms.HarmonicQuadruple.Sends
      (((ObeliskV6.Bridges.ConstitutiveDistinctions.invM F.frameMat).mul F.S₂).mul F.frameMat)
      ObeliskV6.Forms.HarmonicQuadruple.one F.nCoord ∧
    ObeliskV6.Forms.HarmonicQuadruple.Sends
      (((ObeliskV6.Bridges.ConstitutiveDistinctions.invM F.frameMat).mul F.S₂).mul F.frameMat) F.nCoord
      ObeliskV6.Forms.HarmonicQuadruple.one
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.conj_S₂_swaps_one_nCoord

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.neither_harmonic_forced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.neither_harmonic_forced

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.neither_harmonic_forced
  (F : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame) :
  ObeliskV6.Forms.HarmonicQuadruple.bracket F.vIs F.vBoth *
        ObeliskV6.Forms.HarmonicQuadruple.bracket F.vIsNot F.vNeither +
      ObeliskV6.Forms.HarmonicQuadruple.bracket F.vIs F.vNeither *
        ObeliskV6.Forms.HarmonicQuadruple.bracket F.vIsNot F.vBoth =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.neither_harmonic_forced

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.conj_S₁_eq_smul_X' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.conj_S₁_eq_smul_X

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.conj_S₁_eq_smul_X
  (F : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame) :
  ∃ (k₁ : Rat),
    k₁ ≠ 0 ∧
      ((ObeliskV6.Bridges.ConstitutiveDistinctions.invM F.frameMat).mul F.S₁).mul F.frameMat =
        ObeliskV6.Bridges.ConstitutiveDistinctions.smulM k₁
          (ObeliskV6.Forms.HarmonicQuadruple.toRat ObeliskV6.Forms.HarmonicQuadruple.X)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.conj_S₁_eq_smul_X

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.conj_S₂_eq_smul_Z' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.conj_S₂_eq_smul_Z

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.conj_S₂_eq_smul_Z
  (F : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame) :
  ∃ (k₂ : Rat),
    k₂ ≠ 0 ∧
      ((ObeliskV6.Bridges.ConstitutiveDistinctions.invM F.frameMat).mul F.S₂).mul F.frameMat =
        ObeliskV6.Bridges.ConstitutiveDistinctions.smulM k₂
          (ObeliskV6.Forms.HarmonicQuadruple.toRat ObeliskV6.Forms.HarmonicQuadruple.Z)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.conj_S₂_eq_smul_Z

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.arbitrary_lifts_anticommute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.arbitrary_lifts_anticommute

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.arbitrary_lifts_anticommute
  (F : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame) : F.S₁.mul F.S₂ = (F.S₂.mul F.S₁).neg
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.arbitrary_lifts_anticommute

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.arbitrary_lifts_traceless' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.arbitrary_lifts_traceless

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.arbitrary_lifts_traceless
  (F : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame) :
  ObeliskV6.Bridges.ConstitutiveDistinctions.traceM F.S₁ = 0 ∧
    ObeliskV6.Bridges.ConstitutiveDistinctions.traceM F.S₂ = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.arbitrary_lifts_traceless

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.arbitrary_lifts_sq_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.arbitrary_lifts_sq_scalar

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.arbitrary_lifts_sq_scalar
  (F : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame) :
  F.S₁.mul F.S₁ =
      ObeliskV6.Bridges.ConstitutiveDistinctions.smulM (-ObeliskV6.Forms.HarmonicQuadruple.det F.S₁)
        ObeliskV6.Forms.HarmonicQuadruple.M2.one ∧
    F.S₂.mul F.S₂ =
      ObeliskV6.Bridges.ConstitutiveDistinctions.smulM (-ObeliskV6.Forms.HarmonicQuadruple.det F.S₂)
        ObeliskV6.Forms.HarmonicQuadruple.M2.one
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.arbitrary_lifts_sq_scalar

/--
info: def ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.invS₁ : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (F : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame) =>
  (F.frameMat.mul (ObeliskV6.Forms.HarmonicQuadruple.toRat ObeliskV6.Forms.HarmonicQuadruple.X)).mul
    (ObeliskV6.Bridges.ConstitutiveDistinctions.invM F.frameMat)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.invS₁

/--
info: def ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.invS₂ : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (F : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame) =>
  (F.frameMat.mul (ObeliskV6.Forms.HarmonicQuadruple.toRat ObeliskV6.Forms.HarmonicQuadruple.Z)).mul
    (ObeliskV6.Bridges.ConstitutiveDistinctions.invM F.frameMat)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.invS₂

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.invS₁_eq_smul_S₁' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.invS₁_eq_smul_S₁

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.invS₁_eq_smul_S₁
  (F : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame) :
  ∃ (c₁ : Rat), c₁ ≠ 0 ∧ F.invS₁ = ObeliskV6.Bridges.ConstitutiveDistinctions.smulM c₁ F.S₁
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.invS₁_eq_smul_S₁

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.invS₂_eq_smul_S₂' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.invS₂_eq_smul_S₂

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.invS₂_eq_smul_S₂
  (F : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame) :
  ∃ (c₂ : Rat), c₂ ≠ 0 ∧ F.invS₂ = ObeliskV6.Bridges.ConstitutiveDistinctions.smulM c₂ F.S₂
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.invS₂_eq_smul_S₂

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.invS₁_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.invS₁_sq

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.invS₁_sq
  (F : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame) :
  F.invS₁.mul F.invS₁ = ObeliskV6.Forms.HarmonicQuadruple.M2.one
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.invS₁_sq

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.invS₂_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.invS₂_sq

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.invS₂_sq
  (F : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame) :
  F.invS₂.mul F.invS₂ = ObeliskV6.Forms.HarmonicQuadruple.M2.one
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.invS₂_sq

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.invS_anticommute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.invS_anticommute

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.invS_anticommute
  (F : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame) : F.invS₁.mul F.invS₂ = (F.invS₂.mul F.invS₁).neg
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.invS_anticommute

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.invS_prod_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.invS_prod_sq

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.invS_prod_sq
  (F : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame) :
  (F.invS₁.mul F.invS₂).mul (F.invS₁.mul F.invS₂) = ObeliskV6.Forms.HarmonicQuadruple.M2.one.neg
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.invS_prod_sq

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.invariant_form_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.invariant_form_unique

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.invariant_form_unique
  (F : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame) (G : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat)
  (hsym : G.b = G.c) (h₁ : (F.invS₁.tr.mul G).mul F.invS₁ = G) (h₂ : (F.invS₂.tr.mul G).mul F.invS₂ = G) :
  ∃ (lam : Rat),
    G =
      ObeliskV6.Bridges.ConstitutiveDistinctions.smulM lam
        ((ObeliskV6.Bridges.ConstitutiveDistinctions.invM F.frameMat).tr.mul
          (ObeliskV6.Bridges.ConstitutiveDistinctions.invM F.frameMat))
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.invariant_form_unique

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.constitutive_round_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.constitutive_round_sq

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.constitutive_round_sq
  (F : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame) (x z : Rat) :
  have comb :=
    ObeliskV6.Bridges.ConstitutiveDistinctions.addM (ObeliskV6.Bridges.ConstitutiveDistinctions.smulM x F.invS₁)
      (ObeliskV6.Bridges.ConstitutiveDistinctions.smulM z F.invS₂);
  comb.mul comb =
    ObeliskV6.Bridges.ConstitutiveDistinctions.smulM (x * x + z * z) ObeliskV6.Forms.HarmonicQuadruple.M2.one
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.constitutive_round_sq

/--
info: def ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.constitutiveRemainder : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame →
  Rat → Rat → Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (F : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame) (h x z : Rat) =>
  ObeliskV6.Bridges.ConstitutiveDistinctions.smulM (1 / 2)
    (ObeliskV6.Bridges.ConstitutiveDistinctions.addM
      (ObeliskV6.Bridges.ConstitutiveDistinctions.smulM (1 - h) ObeliskV6.Forms.HarmonicQuadruple.M2.one)
      (ObeliskV6.Bridges.ConstitutiveDistinctions.addM (ObeliskV6.Bridges.ConstitutiveDistinctions.smulM x F.invS₁)
        (ObeliskV6.Bridges.ConstitutiveDistinctions.smulM z F.invS₂)))
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.constitutiveRemainder

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.constitutive_four_det' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.constitutive_four_det

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.constitutive_four_det
  (F : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame) (h x z : Rat) :
  4 * ObeliskV6.Forms.HarmonicQuadruple.det (F.constitutiveRemainder h x z) = (1 - h) * (1 - h) - (x * x + z * z)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.constitutive_four_det

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.constitutive_primitives_emerge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.constitutive_primitives_emerge

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.constitutive_primitives_emerge
  (F : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame) {Θ : Type} (p : Obelisk.Pt Rat Θ) (x z : Rat)
  (hv : ObeliskV6.Bridges.FormBoundary.Reads p x z) :
  4 * ObeliskV6.Forms.HarmonicQuadruple.det (F.constitutiveRemainder p.h x z) = (1 - p.h) * (1 - p.h) - p.r * p.r ∧
    (p.r = 0 → (p = Obelisk.apex p.θ ↔ p.h = 1)) ∧
      (Obelisk.InInterior p ↔ 0 ≤ p.h ∧ (ObeliskV6.Bridges.FormBoundary.remainderAt p x z).PosDef) ∧
        (Obelisk.OnLateralInterface p ↔
            0 ≤ p.h ∧
              p.h ≤ 1 ∧
                (ObeliskV6.Bridges.FormBoundary.remainderAt p x z).det = 0 ∧
                  ¬(ObeliskV6.Bridges.FormBoundary.remainderAt p x z).IsZero) ∧
          (Obelisk.IsExteriorSite p ↔ 0 ≤ p.h ∧ p.h < 1 ∧ (ObeliskV6.Bridges.FormBoundary.remainderAt p x z).det ≤ 0) ∧
            (Obelisk.InCone p ↔ 0 ≤ p.h ∧ p.h ≤ 1 ∧ (ObeliskV6.Bridges.FormBoundary.remainderAt p x z).PSD) ∧
              (Obelisk.IsCell p ↔
                0 ≤ p.h ∧
                  p.h < 1 ∧
                    (ObeliskV6.Bridges.FormBoundary.remainderAt p x z).det ≤ 0 ∧
                      ObeliskV6.Bridges.FormBoundary.StateOK x z)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame.constitutive_primitives_emerge

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.otherness_eq_chiB' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.otherness_eq_chiB

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.otherness_eq_chiB (a b : ObeliskV6.Cocycles.Z2xZ2.G) :
  ObeliskV6.Bridges.RefinementTable.chiB a b = true ↔
    a ≠ ObeliskV6.Cocycles.Z2xZ2.zero ∧ b ≠ ObeliskV6.Cocycles.Z2xZ2.zero ∧ a ≠ b
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.otherness_eq_chiB

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.chiB_recovers_neutral' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.chiB_recovers_neutral

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.chiB_recovers_neutral (a : ObeliskV6.Cocycles.Z2xZ2.G) :
  a = ObeliskV6.Cocycles.Z2xZ2.zero ↔
    ∀ (b : ObeliskV6.Cocycles.Z2xZ2.G), ObeliskV6.Bridges.RefinementTable.chiB a b = false
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.chiB_recovers_neutral

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.chiB_recovers_fusion' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.chiB_recovers_fusion

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.chiB_recovers_fusion (a b c : ObeliskV6.Cocycles.Z2xZ2.G) :
  c = ObeliskV6.Cocycles.Z2xZ2.add a b ↔
    ∀ (d : ObeliskV6.Cocycles.Z2xZ2.G),
      ObeliskV6.Bridges.RefinementTable.chiB c d =
        (ObeliskV6.Bridges.RefinementTable.chiB a d ^^ ObeliskV6.Bridges.RefinementTable.chiB b d)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.chiB_recovers_fusion

/--
info: def ObeliskV6.Bridges.ConstitutiveDistinctions.NoPreferred : (ObeliskV6.Cocycles.Z2xZ2.G → Bool) → Prop :=
fun (q : ObeliskV6.Cocycles.Z2xZ2.G → Bool) =>
  ∀ (a : ObeliskV6.Cocycles.Z2xZ2.G),
    a ≠ ObeliskV6.Cocycles.Z2xZ2.zero →
      ∃ (g : ObeliskV6.Cocycles.Z2xZ2.G × ObeliskV6.Cocycles.Z2xZ2.G),
        g ∈ ObeliskV6.Bridges.RefinementTable.auts ∧
          ObeliskV6.Bridges.RefinementTable.autApply g a ≠ a ∧
            ∀ (b : ObeliskV6.Cocycles.Z2xZ2.G), q (ObeliskV6.Bridges.RefinementTable.autApply g b) = q b
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConstitutiveDistinctions.NoPreferred

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.noPreferred_forces_q8' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.noPreferred_forces_q8

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.noPreferred_forces_q8 (q : ObeliskV6.Cocycles.Z2xZ2.G → Bool) :
  ObeliskV6.Bridges.RefinementTable.isRefinement q = true ∧ ObeliskV6.Bridges.ConstitutiveDistinctions.NoPreferred q ↔
    q = ObeliskV6.Bridges.RefinementTable.qCone
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.noPreferred_forces_q8

/--
info: @[reducible] def ObeliskV6.Bridges.ConstitutiveDistinctions.Q8Signed : Type :=
Bool × ObeliskV6.Cocycles.Z2xZ2.G
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConstitutiveDistinctions.Q8Signed

/--
info: def ObeliskV6.Bridges.ConstitutiveDistinctions.q8Mul : ObeliskV6.Bridges.ConstitutiveDistinctions.Q8Signed →
  ObeliskV6.Bridges.ConstitutiveDistinctions.Q8Signed → ObeliskV6.Bridges.ConstitutiveDistinctions.Q8Signed :=
ObeliskV6.Bridges.RefinementTable.emul (ObeliskV6.Bridges.RefinementTable.beta (true, true))
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConstitutiveDistinctions.q8Mul

/--
info: def ObeliskV6.Bridges.ConstitutiveDistinctions.q8X : ObeliskV6.Bridges.ConstitutiveDistinctions.Q8Signed :=
(false, ObeliskV6.Bridges.RefinementTable.gX)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConstitutiveDistinctions.q8X

/--
info: def ObeliskV6.Bridges.ConstitutiveDistinctions.q8Z : ObeliskV6.Bridges.ConstitutiveDistinctions.Q8Signed :=
(false, ObeliskV6.Bridges.RefinementTable.gZ)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConstitutiveDistinctions.q8Z

/--
info: def ObeliskV6.Bridges.ConstitutiveDistinctions.q8Neg : ObeliskV6.Bridges.ConstitutiveDistinctions.Q8Signed →
  ObeliskV6.Bridges.ConstitutiveDistinctions.Q8Signed :=
fun (u : ObeliskV6.Bridges.ConstitutiveDistinctions.Q8Signed) => (!u.fst, u.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConstitutiveDistinctions.q8Neg

/--
info: def ObeliskV6.Bridges.ConstitutiveDistinctions.PreservesQ8 : (ObeliskV6.Bridges.ConstitutiveDistinctions.Q8Signed →
    ObeliskV6.Bridges.ConstitutiveDistinctions.Q8Signed) →
  Prop :=
fun (F : ObeliskV6.Bridges.ConstitutiveDistinctions.Q8Signed → ObeliskV6.Bridges.ConstitutiveDistinctions.Q8Signed) =>
  ∀ (u v : ObeliskV6.Bridges.ConstitutiveDistinctions.Q8Signed),
    F (ObeliskV6.Bridges.ConstitutiveDistinctions.q8Mul u v) =
      ObeliskV6.Bridges.ConstitutiveDistinctions.q8Mul (F u) (F v)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConstitutiveDistinctions.PreservesQ8

/--
info: def ObeliskV6.Bridges.ConstitutiveDistinctions.q8Turn : Bool →
  ObeliskV6.Bridges.ConstitutiveDistinctions.Q8Signed → ObeliskV6.Bridges.ConstitutiveDistinctions.Q8Signed :=
fun (b : Bool) (u : ObeliskV6.Bridges.ConstitutiveDistinctions.Q8Signed) =>
  (u.fst ^^ u.snd.fst && (b ^^ u.snd.snd), u.snd.fst, u.snd.snd ^^ u.snd.fst)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConstitutiveDistinctions.q8Turn

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.q8Turn_mul' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.q8Turn_mul

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.q8Turn_mul (b : Bool) :
  ObeliskV6.Bridges.ConstitutiveDistinctions.PreservesQ8 (ObeliskV6.Bridges.ConstitutiveDistinctions.q8Turn b)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.q8Turn_mul

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.signed_turn_classified' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.signed_turn_classified

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.signed_turn_classified
  (F : ObeliskV6.Bridges.ConstitutiveDistinctions.Q8Signed → ObeliskV6.Bridges.ConstitutiveDistinctions.Q8Signed)
  (h : ObeliskV6.Bridges.ConstitutiveDistinctions.PreservesQ8 F)
  (hx : F ObeliskV6.Bridges.ConstitutiveDistinctions.q8X = ObeliskV6.Bridges.ConstitutiveDistinctions.q8X)
  (moves : (F ObeliskV6.Bridges.ConstitutiveDistinctions.q8Z).snd ≠ ObeliskV6.Bridges.RefinementTable.gZ) :
  (F ObeliskV6.Bridges.ConstitutiveDistinctions.q8Z =
        ObeliskV6.Bridges.ConstitutiveDistinctions.q8Mul ObeliskV6.Bridges.ConstitutiveDistinctions.q8X
          ObeliskV6.Bridges.ConstitutiveDistinctions.q8Z ∨
      F ObeliskV6.Bridges.ConstitutiveDistinctions.q8Z =
        ObeliskV6.Bridges.ConstitutiveDistinctions.q8Neg
          (ObeliskV6.Bridges.ConstitutiveDistinctions.q8Mul ObeliskV6.Bridges.ConstitutiveDistinctions.q8X
            ObeliskV6.Bridges.ConstitutiveDistinctions.q8Z)) ∧
    F (F ObeliskV6.Bridges.ConstitutiveDistinctions.q8Z) =
        ObeliskV6.Bridges.ConstitutiveDistinctions.q8Neg ObeliskV6.Bridges.ConstitutiveDistinctions.q8Z ∧
      ∀ (u : ObeliskV6.Bridges.ConstitutiveDistinctions.Q8Signed), F (F (F (F u))) = u
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.signed_turn_classified

/--
info: def ObeliskV6.Bridges.ConstitutiveDistinctions.q8Mirror : ObeliskV6.Bridges.ConstitutiveDistinctions.Q8Signed →
  ObeliskV6.Bridges.ConstitutiveDistinctions.Q8Signed :=
fun (u : ObeliskV6.Bridges.ConstitutiveDistinctions.Q8Signed) =>
  ObeliskV6.Bridges.ConstitutiveDistinctions.q8Turn false (u.fst ^^ u.snd.snd, u.snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConstitutiveDistinctions.q8Mirror

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.unsigned_fix_counterexample' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.unsigned_fix_counterexample

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.unsigned_fix_counterexample :
  ObeliskV6.Bridges.ConstitutiveDistinctions.PreservesQ8 ObeliskV6.Bridges.ConstitutiveDistinctions.q8Mirror ∧
    ObeliskV6.Bridges.ConstitutiveDistinctions.q8Mirror ObeliskV6.Bridges.ConstitutiveDistinctions.q8X =
        ObeliskV6.Bridges.ConstitutiveDistinctions.q8Neg ObeliskV6.Bridges.ConstitutiveDistinctions.q8X ∧
      ObeliskV6.Bridges.ConstitutiveDistinctions.q8Mirror ObeliskV6.Bridges.ConstitutiveDistinctions.q8Z =
          ObeliskV6.Bridges.ConstitutiveDistinctions.q8Mul ObeliskV6.Bridges.ConstitutiveDistinctions.q8X
            ObeliskV6.Bridges.ConstitutiveDistinctions.q8Z ∧
        ∀ (u : ObeliskV6.Bridges.ConstitutiveDistinctions.Q8Signed),
          ObeliskV6.Bridges.ConstitutiveDistinctions.q8Mirror (ObeliskV6.Bridges.ConstitutiveDistinctions.q8Mirror u) =
            u
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.unsigned_fix_counterexample

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.constitutive_triality_and_magic_square' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.constitutive_triality_and_magic_square

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.constitutive_triality_and_magic_square :
  (∀ (a b c d : ObeliskV6.Bridges.EmergentTriality.G1),
      (ObeliskV6.Bridges.EmergentTriality.omega1 b c d ^^
                ObeliskV6.Bridges.EmergentTriality.omega1 (ObeliskV6.Bridges.EmergentTriality.add1 a b) c d ^^
              ObeliskV6.Bridges.EmergentTriality.omega1 a (ObeliskV6.Bridges.EmergentTriality.add1 b c) d ^^
            ObeliskV6.Bridges.EmergentTriality.omega1 a b (ObeliskV6.Bridges.EmergentTriality.add1 c d) ^^
          ObeliskV6.Bridges.EmergentTriality.omega1 a b c) =
        false) ∧
    (ObeliskV6.Bridges.EmergentTriality.sQuad1 ObeliskV6.Bridges.EmergentTriality.nappe1
              (false, ObeliskV6.Bridges.RefinementTable.gX) ^^
            ObeliskV6.Bridges.EmergentTriality.sQuad1 ObeliskV6.Bridges.EmergentTriality.nappe1
              (false, ObeliskV6.Bridges.RefinementTable.gZ) ^^
          ObeliskV6.Bridges.EmergentTriality.sQuad1 ObeliskV6.Bridges.EmergentTriality.nappe1
            (false, ObeliskV6.Bridges.RefinementTable.gXZ)) =
        true ∧
      (∀ (w : ObeliskV6.Bridges.EmergentTriality.W2),
          ObeliskV6.Bridges.EmergentTriality.addW2
              (ObeliskV6.Bridges.EmergentTriality.addW2
                (ObeliskV6.Bridges.EmergentTriality.J2 (ObeliskV6.Bridges.EmergentTriality.J2 w))
                (ObeliskV6.Bridges.EmergentTriality.J2 w))
              w =
            ObeliskV6.Bridges.EmergentTriality.zeroW2) ∧
        ∀ (w : ObeliskV6.Bridges.EmergentTriality.W2),
          ObeliskV6.Bridges.EmergentTriality.J2
              (ObeliskV6.Bridges.EmergentTriality.J2 (ObeliskV6.Bridges.EmergentTriality.J2 w)) =
            w
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.constitutive_triality_and_magic_square

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.commuting_countermodel_is_square_pyramid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.commuting_countermodel_is_square_pyramid

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.commuting_countermodel_is_square_pyramid :
  ∃ (x : Rat), ∃ (z : Rat), ∃ (t : Rat), x * x + z * z = t * t ∧ x < t ∧ z < t
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.commuting_countermodel_is_square_pyramid

/--
info: def ObeliskV6.Bridges.ConstitutiveDistinctions.tiltedFrame : ObeliskV6.Bridges.ConstitutiveDistinctions.DistinctionFrame :=
{ vIs := (1, 2), vIsNot := (3, 1), vBoth := (4, 3), vNeither := (-2, 1),
  S₁ := { a := -1 / 5, b := 8 / 5, c := 3 / 5, d := 1 / 5 }, S₂ := { a := 7 / 5, b := -6 / 5, c := 4 / 5, d := -7 / 5 },
  indep := ObeliskV6.Bridges.ConstitutiveDistinctions.tiltedFrame._proof_15,
  both_ne_is := ObeliskV6.Bridges.ConstitutiveDistinctions.tiltedFrame._proof_16,
  both_ne_isNot := ObeliskV6.Bridges.ConstitutiveDistinctions.tiltedFrame._proof_17,
  neither_ne_both := ObeliskV6.Bridges.ConstitutiveDistinctions.tiltedFrame._proof_18,
  det_S₁ := ObeliskV6.Bridges.ConstitutiveDistinctions.tiltedFrame._proof_19,
  det_S₂ := ObeliskV6.Bridges.ConstitutiveDistinctions.tiltedFrame._proof_20,
  S₁_swaps_is := ObeliskV6.Bridges.ConstitutiveDistinctions.tiltedFrame._proof_21,
  S₁_swaps_isNot := ObeliskV6.Bridges.ConstitutiveDistinctions.tiltedFrame._proof_22,
  S₁_fixes_both := ObeliskV6.Bridges.ConstitutiveDistinctions.tiltedFrame._proof_23,
  S₁_fixes_neither := ObeliskV6.Bridges.ConstitutiveDistinctions.tiltedFrame._proof_24,
  S₂_fixes_is := ObeliskV6.Bridges.ConstitutiveDistinctions.tiltedFrame._proof_25,
  S₂_fixes_isNot := ObeliskV6.Bridges.ConstitutiveDistinctions.tiltedFrame._proof_26,
  S₂_swaps_both := ObeliskV6.Bridges.ConstitutiveDistinctions.tiltedFrame._proof_27,
  S₂_swaps_neither := ObeliskV6.Bridges.ConstitutiveDistinctions.tiltedFrame._proof_28 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConstitutiveDistinctions.tiltedFrame

/--
info: 'ObeliskV6.Bridges.ConstitutiveDistinctions.constitutive_distinctions_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConstitutiveDistinctions.constitutive_distinctions_witness

/--
info: ObeliskV6.Bridges.ConstitutiveDistinctions.constitutive_distinctions_witness :
  ObeliskV6.Forms.HarmonicQuadruple.bracket ObeliskV6.Bridges.ConstitutiveDistinctions.tiltedFrame.vIs
            ObeliskV6.Bridges.ConstitutiveDistinctions.tiltedFrame.vBoth *
          ObeliskV6.Forms.HarmonicQuadruple.bracket ObeliskV6.Bridges.ConstitutiveDistinctions.tiltedFrame.vIsNot
            ObeliskV6.Bridges.ConstitutiveDistinctions.tiltedFrame.vNeither +
        ObeliskV6.Forms.HarmonicQuadruple.bracket ObeliskV6.Bridges.ConstitutiveDistinctions.tiltedFrame.vIs
            ObeliskV6.Bridges.ConstitutiveDistinctions.tiltedFrame.vNeither *
          ObeliskV6.Forms.HarmonicQuadruple.bracket ObeliskV6.Bridges.ConstitutiveDistinctions.tiltedFrame.vIsNot
            ObeliskV6.Bridges.ConstitutiveDistinctions.tiltedFrame.vBoth =
      0 ∧
    ObeliskV6.Bridges.ConstitutiveDistinctions.tiltedFrame.S₁.mul
          ObeliskV6.Bridges.ConstitutiveDistinctions.tiltedFrame.S₂ =
        (ObeliskV6.Bridges.ConstitutiveDistinctions.tiltedFrame.S₂.mul
            ObeliskV6.Bridges.ConstitutiveDistinctions.tiltedFrame.S₁).neg ∧
      4 *
            ObeliskV6.Forms.HarmonicQuadruple.det
              (ObeliskV6.Bridges.ConstitutiveDistinctions.tiltedFrame.constitutiveRemainder (1 / 2) (3 / 10) (4 / 10)) =
          0 ∧
        ObeliskV6.Bridges.RefinementTable.isRefinement ObeliskV6.Bridges.RefinementTable.qCone = true ∧
          ObeliskV6.Bridges.ConstitutiveDistinctions.NoPreferred ObeliskV6.Bridges.RefinementTable.qCone
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConstitutiveDistinctions.constitutive_distinctions_witness
