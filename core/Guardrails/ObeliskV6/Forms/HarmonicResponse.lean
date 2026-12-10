import ObeliskV6.Forms.HarmonicResponse

/-! # Guard entries for `ObeliskV6.Forms.HarmonicResponse`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.HarmonicResponse — `core/ObeliskV6/Forms/HarmonicResponse.lean` -/

/--
info: def ObeliskV6.Forms.HarmonicResponse.respond : Rat × Rat → Rat × Rat → Rat × Rat → Rat × Rat :=
fun (P Q R : Rat × Rat) => (ObeliskV6.Forms.PortCrossRatio.portElt P Q).app R.fst R.snd
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicResponse.respond

/--
info: 'ObeliskV6.Forms.HarmonicResponse.response_involution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicResponse.response_involution

/--
info: ObeliskV6.Forms.HarmonicResponse.response_involution (A : ObeliskV6.Forms.Traceless.Traceless) (u w : Rat) :
  A.app (A.app u w).fst (A.app u w).snd = (A.sq * u, A.sq * w)
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicResponse.response_involution

/--
info: 'ObeliskV6.Forms.HarmonicResponse.response_fixed_iff_port' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicResponse.response_fixed_iff_port

/--
info: ObeliskV6.Forms.HarmonicResponse.response_fixed_iff_port (A : ObeliskV6.Forms.Traceless.Traceless) (u w : Rat) :
  ObeliskV6.Forms.BinaryForm.Same u w (A.app u w).fst (A.app u w).snd ↔ A.fixPoly u w = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicResponse.response_fixed_iff_port

/--
info: 'ObeliskV6.Forms.HarmonicResponse.portElt_eigen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicResponse.portElt_eigen

/--
info: ObeliskV6.Forms.HarmonicResponse.portElt_eigen (P Q : Rat × Rat) :
  (ObeliskV6.Forms.PortCrossRatio.portElt P Q).app P.fst P.snd =
      (ObeliskV6.Forms.HarmonicQuadruple.bracket P Q / 2 * P.fst,
        ObeliskV6.Forms.HarmonicQuadruple.bracket P Q / 2 * P.snd) ∧
    (ObeliskV6.Forms.PortCrossRatio.portElt P Q).app Q.fst Q.snd =
      (-(ObeliskV6.Forms.HarmonicQuadruple.bracket P Q / 2) * Q.fst,
        -(ObeliskV6.Forms.HarmonicQuadruple.bracket P Q / 2) * Q.snd)
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicResponse.portElt_eigen

/--
info: 'ObeliskV6.Forms.HarmonicResponse.harmonic_response' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicResponse.harmonic_response

/--
info: ObeliskV6.Forms.HarmonicResponse.harmonic_response (P Q R : Rat × Rat) :
  ObeliskV6.Forms.HarmonicQuadruple.bracket P R *
        ObeliskV6.Forms.HarmonicQuadruple.bracket Q (ObeliskV6.Forms.HarmonicResponse.respond P Q R) +
      ObeliskV6.Forms.HarmonicQuadruple.bracket P (ObeliskV6.Forms.HarmonicResponse.respond P Q R) *
        ObeliskV6.Forms.HarmonicQuadruple.bracket Q R =
    0
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicResponse.harmonic_response

/--
info: 'ObeliskV6.Forms.HarmonicResponse.respond_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicResponse.respond_split

/--
info: ObeliskV6.Forms.HarmonicResponse.respond_split (P Q : Rat × Rat) (l m : Rat) :
  ObeliskV6.Forms.HarmonicResponse.respond P Q (l * Q.fst + m * P.fst, l * Q.snd + m * P.snd) =
    (ObeliskV6.Forms.HarmonicQuadruple.bracket P Q / 2 * (m * P.fst - l * Q.fst),
      ObeliskV6.Forms.HarmonicQuadruple.bracket P Q / 2 * (m * P.snd - l * Q.snd))
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicResponse.respond_split

/--
info: def ObeliskV6.Forms.HarmonicResponse.act : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → Rat × Rat → Rat × Rat :=
fun (g : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) (v : Rat × Rat) =>
  (g.a * v.fst + g.b * v.snd, g.c * v.fst + g.d * v.snd)
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicResponse.act

/--
info: def ObeliskV6.Forms.HarmonicResponse.NZ : Rat × Rat → Prop :=
fun (v : Rat × Rat) => v.fst ≠ 0 ∨ v.snd ≠ 0
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicResponse.NZ

/--
info: def ObeliskV6.Forms.HarmonicResponse.zeroP : Rat × Rat :=
(0, 1)
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicResponse.zeroP

/--
info: def ObeliskV6.Forms.HarmonicResponse.infP : Rat × Rat :=
(1, 0)
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicResponse.infP

/--
info: def ObeliskV6.Forms.HarmonicResponse.oneP : Rat × Rat :=
(1, 1)
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicResponse.oneP

/--
info: def ObeliskV6.Forms.HarmonicResponse.swapM : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
{ a := 0, b := 1, c := 1, d := 0 }
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicResponse.swapM

/--
info: structure ObeliskV6.Forms.HarmonicResponse.ResponseRule (F : Rat × Rat → Rat × Rat → Rat × Rat → Rat × Rat) : Prop
number of parameters: 1
fields:
  ObeliskV6.Forms.HarmonicResponse.ResponseRule.lines : ∀ (p q r p' q' r' : Rat × Rat),
      ObeliskV6.Forms.HarmonicResponse.NZ p →
        ObeliskV6.Forms.HarmonicResponse.NZ q →
          ObeliskV6.Forms.HarmonicResponse.NZ r →
            ObeliskV6.Forms.HarmonicResponse.NZ p' →
              ObeliskV6.Forms.HarmonicResponse.NZ q' →
                ObeliskV6.Forms.HarmonicResponse.NZ r' →
                  ObeliskV6.Forms.BinaryForm.Same p.fst p.snd p'.fst p'.snd →
                    ObeliskV6.Forms.BinaryForm.Same q.fst q.snd q'.fst q'.snd →
                      ObeliskV6.Forms.BinaryForm.Same r.fst r.snd r'.fst r'.snd →
                        ObeliskV6.Forms.BinaryForm.Same (F p q r).fst (F p q r).snd (F p' q' r').fst (F p' q' r').snd
  ObeliskV6.Forms.HarmonicResponse.ResponseRule.symm : ∀ (p q r : Rat × Rat),
      ObeliskV6.Forms.BinaryForm.Same (F p q r).fst (F p q r).snd (F q p r).fst (F q p r).snd
  ObeliskV6.Forms.HarmonicResponse.ResponseRule.equiv : ∀ (g : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat)
      (p q r : Rat × Rat),
      ObeliskV6.Forms.HarmonicQuadruple.det g ≠ 0 →
        ObeliskV6.Forms.BinaryForm.Same
          (F (ObeliskV6.Forms.HarmonicResponse.act g p) (ObeliskV6.Forms.HarmonicResponse.act g q)
              (ObeliskV6.Forms.HarmonicResponse.act g r)).fst
          (F (ObeliskV6.Forms.HarmonicResponse.act g p) (ObeliskV6.Forms.HarmonicResponse.act g q)
              (ObeliskV6.Forms.HarmonicResponse.act g r)).snd
          (ObeliskV6.Forms.HarmonicResponse.act g (F p q r)).fst (ObeliskV6.Forms.HarmonicResponse.act g (F p q r)).snd
  ObeliskV6.Forms.HarmonicResponse.ResponseRule.nz : ∀ (p q r : Rat × Rat),
      ObeliskV6.Forms.HarmonicResponse.NZ (F p q r)
  ObeliskV6.Forms.HarmonicResponse.ResponseRule.nontrivial : ¬ObeliskV6.Forms.BinaryForm.Same
        (F ObeliskV6.Forms.HarmonicResponse.zeroP ObeliskV6.Forms.HarmonicResponse.infP
            ObeliskV6.Forms.HarmonicResponse.oneP).fst
        (F ObeliskV6.Forms.HarmonicResponse.zeroP ObeliskV6.Forms.HarmonicResponse.infP
            ObeliskV6.Forms.HarmonicResponse.oneP).snd
        1 1
constructor:
  ObeliskV6.Forms.HarmonicResponse.ResponseRule.mk {F : Rat × Rat → Rat × Rat → Rat × Rat → Rat × Rat}
    (lines :
      ∀ (p q r p' q' r' : Rat × Rat),
        ObeliskV6.Forms.HarmonicResponse.NZ p →
          ObeliskV6.Forms.HarmonicResponse.NZ q →
            ObeliskV6.Forms.HarmonicResponse.NZ r →
              ObeliskV6.Forms.HarmonicResponse.NZ p' →
                ObeliskV6.Forms.HarmonicResponse.NZ q' →
                  ObeliskV6.Forms.HarmonicResponse.NZ r' →
                    ObeliskV6.Forms.BinaryForm.Same p.fst p.snd p'.fst p'.snd →
                      ObeliskV6.Forms.BinaryForm.Same q.fst q.snd q'.fst q'.snd →
                        ObeliskV6.Forms.BinaryForm.Same r.fst r.snd r'.fst r'.snd →
                          ObeliskV6.Forms.BinaryForm.Same (F p q r).fst (F p q r).snd (F p' q' r').fst (F p' q' r').snd)
    (symm :
      ∀ (p q r : Rat × Rat), ObeliskV6.Forms.BinaryForm.Same (F p q r).fst (F p q r).snd (F q p r).fst (F q p r).snd)
    (equiv :
      ∀ (g : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) (p q r : Rat × Rat),
        ObeliskV6.Forms.HarmonicQuadruple.det g ≠ 0 →
          ObeliskV6.Forms.BinaryForm.Same
            (F (ObeliskV6.Forms.HarmonicResponse.act g p) (ObeliskV6.Forms.HarmonicResponse.act g q)
                (ObeliskV6.Forms.HarmonicResponse.act g r)).fst
            (F (ObeliskV6.Forms.HarmonicResponse.act g p) (ObeliskV6.Forms.HarmonicResponse.act g q)
                (ObeliskV6.Forms.HarmonicResponse.act g r)).snd
            (ObeliskV6.Forms.HarmonicResponse.act g (F p q r)).fst
            (ObeliskV6.Forms.HarmonicResponse.act g (F p q r)).snd)
    (nz : ∀ (p q r : Rat × Rat), ObeliskV6.Forms.HarmonicResponse.NZ (F p q r))
    (nontrivial :
      ¬ObeliskV6.Forms.BinaryForm.Same
          (F ObeliskV6.Forms.HarmonicResponse.zeroP ObeliskV6.Forms.HarmonicResponse.infP
              ObeliskV6.Forms.HarmonicResponse.oneP).fst
          (F ObeliskV6.Forms.HarmonicResponse.zeroP ObeliskV6.Forms.HarmonicResponse.infP
              ObeliskV6.Forms.HarmonicResponse.oneP).snd
          1 1) :
    ObeliskV6.Forms.HarmonicResponse.ResponseRule F
-/
#guard_msgs in
#print ObeliskV6.Forms.HarmonicResponse.ResponseRule

/--
info: 'ObeliskV6.Forms.HarmonicResponse.same_trans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicResponse.same_trans

/--
info: ObeliskV6.Forms.HarmonicResponse.same_trans (a b c : Rat × Rat) (hb : ObeliskV6.Forms.HarmonicResponse.NZ b)
  (h1 : ObeliskV6.Forms.BinaryForm.Same a.fst a.snd b.fst b.snd)
  (h2 : ObeliskV6.Forms.BinaryForm.Same b.fst b.snd c.fst c.snd) :
  ObeliskV6.Forms.BinaryForm.Same a.fst a.snd c.fst c.snd
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicResponse.same_trans

/--
info: 'ObeliskV6.Forms.HarmonicResponse.frame_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicResponse.frame_value

/--
info: ObeliskV6.Forms.HarmonicResponse.frame_value (F : Rat × Rat → Rat × Rat → Rat × Rat → Rat × Rat)
  (hF : ObeliskV6.Forms.HarmonicResponse.ResponseRule F) :
  ObeliskV6.Forms.BinaryForm.Same
    (F ObeliskV6.Forms.HarmonicResponse.zeroP ObeliskV6.Forms.HarmonicResponse.infP
        ObeliskV6.Forms.HarmonicResponse.oneP).fst
    (F ObeliskV6.Forms.HarmonicResponse.zeroP ObeliskV6.Forms.HarmonicResponse.infP
        ObeliskV6.Forms.HarmonicResponse.oneP).snd
    1 (-1)
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicResponse.frame_value

/--
info: 'ObeliskV6.Forms.HarmonicResponse.response_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicResponse.response_unique

/--
info: ObeliskV6.Forms.HarmonicResponse.response_unique (F : Rat × Rat → Rat × Rat → Rat × Rat → Rat × Rat)
  (hF : ObeliskV6.Forms.HarmonicResponse.ResponseRule F) (p q r : Rat × Rat)
  (hp : ObeliskV6.Forms.HarmonicResponse.NZ p) (hq : ObeliskV6.Forms.HarmonicResponse.NZ q)
  (hpq : ObeliskV6.Forms.HarmonicQuadruple.bracket p q ≠ 0) (hpr : ObeliskV6.Forms.HarmonicQuadruple.bracket p r ≠ 0)
  (hrq : ObeliskV6.Forms.HarmonicQuadruple.bracket r q ≠ 0) :
  ObeliskV6.Forms.BinaryForm.Same (F p q r).fst (F p q r).snd (ObeliskV6.Forms.HarmonicResponse.respond p q r).fst
    (ObeliskV6.Forms.HarmonicResponse.respond p q r).snd
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicResponse.response_unique

/--
info: 'ObeliskV6.Forms.HarmonicResponse.swap_frame_det_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicResponse.swap_frame_det_neg

/--
info: ObeliskV6.Forms.HarmonicResponse.swap_frame_det_neg (g : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat)
  (h0 :
    ObeliskV6.Forms.BinaryForm.Same (ObeliskV6.Forms.HarmonicResponse.act g ObeliskV6.Forms.HarmonicResponse.zeroP).fst
      (ObeliskV6.Forms.HarmonicResponse.act g ObeliskV6.Forms.HarmonicResponse.zeroP).snd 1 0)
  (hi :
    ObeliskV6.Forms.BinaryForm.Same (ObeliskV6.Forms.HarmonicResponse.act g ObeliskV6.Forms.HarmonicResponse.infP).fst
      (ObeliskV6.Forms.HarmonicResponse.act g ObeliskV6.Forms.HarmonicResponse.infP).snd 0 1)
  (h1 :
    ObeliskV6.Forms.BinaryForm.Same (ObeliskV6.Forms.HarmonicResponse.act g ObeliskV6.Forms.HarmonicResponse.oneP).fst
      (ObeliskV6.Forms.HarmonicResponse.act g ObeliskV6.Forms.HarmonicResponse.oneP).snd 1 1)
  (hg : ObeliskV6.Forms.HarmonicQuadruple.det g ≠ 0) : ObeliskV6.Forms.HarmonicQuadruple.det g < 0
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicResponse.swap_frame_det_neg

/--
info: 'ObeliskV6.Forms.HarmonicResponse.frame_stabiliser_scalar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.HarmonicResponse.frame_stabiliser_scalar

/--
info: ObeliskV6.Forms.HarmonicResponse.frame_stabiliser_scalar (g : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat)
  (h0 :
    ObeliskV6.Forms.BinaryForm.Same (ObeliskV6.Forms.HarmonicResponse.act g ObeliskV6.Forms.HarmonicResponse.zeroP).fst
      (ObeliskV6.Forms.HarmonicResponse.act g ObeliskV6.Forms.HarmonicResponse.zeroP).snd 0 1)
  (hi :
    ObeliskV6.Forms.BinaryForm.Same (ObeliskV6.Forms.HarmonicResponse.act g ObeliskV6.Forms.HarmonicResponse.infP).fst
      (ObeliskV6.Forms.HarmonicResponse.act g ObeliskV6.Forms.HarmonicResponse.infP).snd 1 0)
  (h1 :
    ObeliskV6.Forms.BinaryForm.Same (ObeliskV6.Forms.HarmonicResponse.act g ObeliskV6.Forms.HarmonicResponse.oneP).fst
      (ObeliskV6.Forms.HarmonicResponse.act g ObeliskV6.Forms.HarmonicResponse.oneP).snd 1 1) :
  g.b = 0 ∧ g.c = 0 ∧ g.a = g.d
-/
#guard_msgs in
#check ObeliskV6.Forms.HarmonicResponse.frame_stabiliser_scalar
