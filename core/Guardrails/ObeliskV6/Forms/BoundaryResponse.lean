import ObeliskV6.Forms.BoundaryResponse

/-! # Guard entries for `ObeliskV6.Forms.BoundaryResponse`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.BoundaryResponse — `core/ObeliskV6/Forms/BoundaryResponse.lean` -/

/--
info: def ObeliskV6.Forms.BoundaryResponse.dil : Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (l : Rat) => { a := 1, b := 0, c := 0, d := l }
-/
#guard_msgs in
#print ObeliskV6.Forms.BoundaryResponse.dil

/--
info: def ObeliskV6.Forms.BoundaryResponse.Nb : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
{ a := 0, b := 1, c := 0, d := 0 }
-/
#guard_msgs in
#print ObeliskV6.Forms.BoundaryResponse.Nb

/--
info: 'ObeliskV6.Forms.BoundaryResponse.dilation_stabilises' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BoundaryResponse.dilation_stabilises

/--
info: ObeliskV6.Forms.BoundaryResponse.dilation_stabilises (l : Rat) (hl : l ≠ 0) :
  ((ObeliskV6.Forms.BoundaryResponse.dil l).mul ObeliskV6.Forms.BoundaryResponse.Nb).mul
        { a := 1, b := 0, c := 0, d := 1 / l } =
      { a := 0, b := 1 / l, c := 0, d := 0 } ∧
    ObeliskV6.Forms.BinaryForm.Same
        (ObeliskV6.Forms.HarmonicResponse.act (ObeliskV6.Forms.BoundaryResponse.dil l)
            ObeliskV6.Forms.HarmonicResponse.zeroP).fst
        (ObeliskV6.Forms.HarmonicResponse.act (ObeliskV6.Forms.BoundaryResponse.dil l)
            ObeliskV6.Forms.HarmonicResponse.zeroP).snd
        0 1 ∧
      ObeliskV6.Forms.HarmonicResponse.act ObeliskV6.Forms.BoundaryResponse.Nb ObeliskV6.Forms.HarmonicResponse.zeroP =
        ObeliskV6.Forms.HarmonicResponse.infP
-/
#guard_msgs in
#check ObeliskV6.Forms.BoundaryResponse.dilation_stabilises

/--
info: 'ObeliskV6.Forms.BoundaryResponse.dilation_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BoundaryResponse.dilation_fixed

/--
info: ObeliskV6.Forms.BoundaryResponse.dilation_fixed (l : Rat) (hl : l ≠ 1) (y : Rat × Rat)
  (h :
    ObeliskV6.Forms.BinaryForm.Same
      (ObeliskV6.Forms.HarmonicResponse.act (ObeliskV6.Forms.BoundaryResponse.dil l) y).fst
      (ObeliskV6.Forms.HarmonicResponse.act (ObeliskV6.Forms.BoundaryResponse.dil l) y).snd y.fst y.snd) :
  y.fst = 0 ∨ y.snd = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.BoundaryResponse.dilation_fixed

/--
info: 'ObeliskV6.Forms.BoundaryResponse.boundary_response' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BoundaryResponse.boundary_response

/--
info: ObeliskV6.Forms.BoundaryResponse.boundary_response (y : Rat × Rat) (hy : ObeliskV6.Forms.HarmonicResponse.NZ y)
  (h :
    ObeliskV6.Forms.BinaryForm.Same
      (ObeliskV6.Forms.HarmonicResponse.act (ObeliskV6.Forms.BoundaryResponse.dil 2) y).fst
      (ObeliskV6.Forms.HarmonicResponse.act (ObeliskV6.Forms.BoundaryResponse.dil 2) y).snd y.fst y.snd) :
  ObeliskV6.Forms.BinaryForm.Same y.fst y.snd 0 1 ∨ ObeliskV6.Forms.BinaryForm.Same y.fst y.snd 1 0
-/
#guard_msgs in
#check ObeliskV6.Forms.BoundaryResponse.boundary_response

/--
info: 'ObeliskV6.Forms.BoundaryResponse.wired_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BoundaryResponse.wired_outside

/--
info: ObeliskV6.Forms.BoundaryResponse.wired_outside (Q : ObeliskV6.Forms.BinaryForm.Form) (u w : Rat) (hv : u ≠ 0 ∨ w ≠ 0)
  (h : Q.val u w = 0) : Q.det ≤ 0
-/
#guard_msgs in
#check ObeliskV6.Forms.BoundaryResponse.wired_outside

/--
info: def ObeliskV6.Forms.BoundaryResponse.sqAt : Rat → Rat → ObeliskV6.Forms.BinaryForm.Form :=
fun (u w : Rat) => ObeliskV6.Forms.BinaryForm.square 1 (-w) u
-/
#guard_msgs in
#print ObeliskV6.Forms.BoundaryResponse.sqAt

/--
info: 'ObeliskV6.Forms.BoundaryResponse.wired_contains_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BoundaryResponse.wired_contains_square

/--
info: ObeliskV6.Forms.BoundaryResponse.wired_contains_square (u w : Rat) :
  (ObeliskV6.Forms.BoundaryResponse.sqAt u w).val u w = 0 ∧ (ObeliskV6.Forms.BoundaryResponse.sqAt u w).det = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.BoundaryResponse.wired_contains_square

/--
info: 'ObeliskV6.Forms.BoundaryResponse.form_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BoundaryResponse.form_ext

/--
info: ObeliskV6.Forms.BoundaryResponse.form_ext (Q R : ObeliskV6.Forms.BinaryForm.Form)
  (h : ∀ (u w : Rat), Q.val u w = R.val u w) : Q = R
-/
#guard_msgs in
#check ObeliskV6.Forms.BoundaryResponse.form_ext

/--
info: 'ObeliskV6.Forms.BoundaryResponse.wired_touches_once' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BoundaryResponse.wired_touches_once

/--
info: ObeliskV6.Forms.BoundaryResponse.wired_touches_once (Q : ObeliskV6.Forms.BinaryForm.Form) (u w : Rat)
  (hv : u ≠ 0 ∨ w ≠ 0) (hd : Q.det = 0) (hz : ¬Q.IsZero) (h : Q.val u w = 0) :
  ∃ (c : Rat), ∀ (u' w' : Rat), Q.val u' w' = c * (ObeliskV6.Forms.BoundaryResponse.sqAt u w).val u' w'
-/
#guard_msgs in
#check ObeliskV6.Forms.BoundaryResponse.wired_touches_once

/--
info: 'ObeliskV6.Forms.BoundaryResponse.boundary_in_its_plane' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BoundaryResponse.boundary_in_its_plane

/--
info: ObeliskV6.Forms.BoundaryResponse.boundary_in_its_plane (lam p q : Rat) :
  (ObeliskV6.Forms.BinaryForm.square lam p q).val (-q) p = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.BoundaryResponse.boundary_in_its_plane

/--
info: def ObeliskV6.Forms.BoundaryResponse.Tm : ObeliskV6.Forms.HarmonicQuadruple.M2 Int :=
{ a := 1, b := 1, c := 0, d := 1 }
-/
#guard_msgs in
#print ObeliskV6.Forms.BoundaryResponse.Tm

/--
info: def ObeliskV6.Forms.BoundaryResponse.Um : ObeliskV6.Forms.HarmonicQuadruple.M2 Int :=
{ a := 1, b := 0, c := 1, d := 1 }
-/
#guard_msgs in
#print ObeliskV6.Forms.BoundaryResponse.Um

/--
info: def ObeliskV6.Forms.BoundaryResponse.Uinv : ObeliskV6.Forms.HarmonicQuadruple.M2 Int :=
{ a := 1, b := 0, c := -1, d := 1 }
-/
#guard_msgs in
#print ObeliskV6.Forms.BoundaryResponse.Uinv

/--
info: def ObeliskV6.Forms.BoundaryResponse.Sm : ObeliskV6.Forms.HarmonicQuadruple.M2 Int :=
(ObeliskV6.Forms.BoundaryResponse.Tm.mul ObeliskV6.Forms.BoundaryResponse.Uinv).mul ObeliskV6.Forms.BoundaryResponse.Tm
-/
#guard_msgs in
#print ObeliskV6.Forms.BoundaryResponse.Sm

/--
info: 'ObeliskV6.Forms.BoundaryResponse.modular_relations' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BoundaryResponse.modular_relations

/--
info: ObeliskV6.Forms.BoundaryResponse.modular_relations :
  ObeliskV6.Forms.BoundaryResponse.Um.mul ObeliskV6.Forms.BoundaryResponse.Uinv =
      ObeliskV6.Forms.HarmonicQuadruple.M2.one ∧
    ObeliskV6.Forms.BoundaryResponse.Sm = { a := 0, b := 1, c := -1, d := 0 } ∧
      ObeliskV6.Forms.BoundaryResponse.Sm.mul ObeliskV6.Forms.BoundaryResponse.Sm =
          ObeliskV6.Forms.HarmonicQuadruple.M2.one.neg ∧
        ((ObeliskV6.Forms.BoundaryResponse.Sm.mul ObeliskV6.Forms.BoundaryResponse.Tm).mul
                  (ObeliskV6.Forms.BoundaryResponse.Sm.mul ObeliskV6.Forms.BoundaryResponse.Tm)).mul
              (ObeliskV6.Forms.BoundaryResponse.Sm.mul ObeliskV6.Forms.BoundaryResponse.Tm) =
            ObeliskV6.Forms.HarmonicQuadruple.M2.one ∧
          { a := 0, b := 1, c := 0, d := 0 }.mul { a := 0, b := 1, c := 0, d := 0 } =
              { a := 0, b := 0, c := 0, d := 0 } ∧
            { a := 0, b := 0, c := 1, d := 0 }.mul { a := 0, b := 0, c := 1, d := 0 } =
              { a := 0, b := 0, c := 0, d := 0 }
-/
#guard_msgs in
#check ObeliskV6.Forms.BoundaryResponse.modular_relations

/--
info: 'ObeliskV6.Forms.BoundaryResponse.farey_reflections' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BoundaryResponse.farey_reflections

/--
info: ObeliskV6.Forms.BoundaryResponse.farey_reflections :
  ObeliskV6.Forms.BinaryForm.Same
      (ObeliskV6.Forms.HarmonicResponse.respond ObeliskV6.Forms.HarmonicResponse.zeroP
          ObeliskV6.Forms.HarmonicResponse.infP ObeliskV6.Forms.HarmonicResponse.oneP).fst
      (ObeliskV6.Forms.HarmonicResponse.respond ObeliskV6.Forms.HarmonicResponse.zeroP
          ObeliskV6.Forms.HarmonicResponse.infP ObeliskV6.Forms.HarmonicResponse.oneP).snd
      (-1) 1 ∧
    ObeliskV6.Forms.BinaryForm.Same
        (ObeliskV6.Forms.HarmonicResponse.respond ObeliskV6.Forms.HarmonicResponse.oneP
            ObeliskV6.Forms.HarmonicResponse.infP ObeliskV6.Forms.HarmonicResponse.zeroP).fst
        (ObeliskV6.Forms.HarmonicResponse.respond ObeliskV6.Forms.HarmonicResponse.oneP
            ObeliskV6.Forms.HarmonicResponse.infP ObeliskV6.Forms.HarmonicResponse.zeroP).snd
        2 1 ∧
      ObeliskV6.Forms.BinaryForm.Same
        (ObeliskV6.Forms.HarmonicResponse.respond ObeliskV6.Forms.HarmonicResponse.zeroP
            ObeliskV6.Forms.HarmonicResponse.oneP ObeliskV6.Forms.HarmonicResponse.infP).fst
        (ObeliskV6.Forms.HarmonicResponse.respond ObeliskV6.Forms.HarmonicResponse.zeroP
            ObeliskV6.Forms.HarmonicResponse.oneP ObeliskV6.Forms.HarmonicResponse.infP).snd
        1 2
-/
#guard_msgs in
#check ObeliskV6.Forms.BoundaryResponse.farey_reflections

/--
info: 'ObeliskV6.Forms.BoundaryResponse.lifts_exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.BoundaryResponse.lifts_exchange

/--
info: ObeliskV6.Forms.BoundaryResponse.lifts_exchange (P Q : Rat × Rat) :
  ObeliskV6.Forms.PortCrossRatio.portElt Q P = ObeliskV6.Forms.PortCrossRatio.portElt P Q ∧
    (ObeliskV6.Forms.PortCrossRatio.portElt P Q).app P.fst P.snd =
        (ObeliskV6.Forms.HarmonicQuadruple.bracket P Q / 2 * P.fst,
          ObeliskV6.Forms.HarmonicQuadruple.bracket P Q / 2 * P.snd) ∧
      (ObeliskV6.Forms.PortCrossRatio.portElt Q P).app Q.fst Q.snd =
          (ObeliskV6.Forms.HarmonicQuadruple.bracket Q P / 2 * Q.fst,
            ObeliskV6.Forms.HarmonicQuadruple.bracket Q P / 2 * Q.snd) ∧
        ObeliskV6.Forms.HarmonicQuadruple.bracket Q P = -ObeliskV6.Forms.HarmonicQuadruple.bracket P Q
-/
#guard_msgs in
#check ObeliskV6.Forms.BoundaryResponse.lifts_exchange
