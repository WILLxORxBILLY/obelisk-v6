import ObeliskV6.Bridges.SquareFoundationJoin

/-! # Guard entries for `ObeliskV6.Bridges.SquareFoundationJoin`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.SquareFoundationJoin — `core/ObeliskV6/Bridges/SquareFoundationJoin.lean` -/

/--
info: def ObeliskV6.Bridges.SquareFoundationJoin.meridianTraceless : {F Θ : Type} →
  [Lean.Grind.Field F] → Obelisk.Pt F Θ → ObeliskV6.Forms.SquareClass.T F :=
fun {F Θ : Type} [Lean.Grind.Field F] (p : Obelisk.Pt F Θ) =>
  { a := 0, b := Obelisk.ThreeOrders.y p - Obelisk.ThreeOrders.x p,
    c := Obelisk.ThreeOrders.y p + Obelisk.ThreeOrders.x p }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SquareFoundationJoin.meridianTraceless

/--
info: 'ObeliskV6.Bridges.SquareFoundationJoin.squareClass_isSquare_iff' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SquareFoundationJoin.squareClass_isSquare_iff

/--
info: ObeliskV6.Bridges.SquareFoundationJoin.squareClass_isSquare_iff {F : Type} [Lean.Grind.Field F] (a : F) :
  ObeliskV6.Forms.SquareClass.IsSquare a ↔ Obelisk.SquareFoundation.IsSquare a
-/
#guard_msgs in
#check ObeliskV6.Bridges.SquareFoundationJoin.squareClass_isSquare_iff

/--
info: 'ObeliskV6.Bridges.SquareFoundationJoin.meridianTraceless_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SquareFoundationJoin.meridianTraceless_sq

/--
info: ObeliskV6.Bridges.SquareFoundationJoin.meridianTraceless_sq {F Θ : Type} [Lean.Grind.Field F] (p : Obelisk.Pt F Θ) :
  (ObeliskV6.Bridges.SquareFoundationJoin.meridianTraceless p).sq = Obelisk.SquareFoundation.disc p
-/
#guard_msgs in
#check ObeliskV6.Bridges.SquareFoundationJoin.meridianTraceless_sq

/--
info: 'ObeliskV6.Bridges.SquareFoundationJoin.meridianTraceless_fixPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SquareFoundationJoin.meridianTraceless_fixPoly

/--
info: ObeliskV6.Bridges.SquareFoundationJoin.meridianTraceless_fixPoly {F Θ : Type} [Lean.Grind.Field F] (p : Obelisk.Pt F Θ)
  (w : Obelisk.ExteriorField.Port F) :
  (ObeliskV6.Bridges.SquareFoundationJoin.meridianTraceless p).fixPoly w.u w.v =
    Obelisk.SquareFoundation.meridianForm p w
-/
#guard_msgs in
#check ObeliskV6.Bridges.SquareFoundationJoin.meridianTraceless_fixPoly

/--
info: 'ObeliskV6.Bridges.SquareFoundationJoin.meridianTraceless_port_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SquareFoundationJoin.meridianTraceless_port_iff

/--
info: ObeliskV6.Bridges.SquareFoundationJoin.meridianTraceless_port_iff {F Θ : Type} [Lean.Grind.Field F]
  (p : Obelisk.Pt F Θ) :
  (∃ (u : F),
      ∃ (v : F), ObeliskV6.Forms.SquareClass.IsPort (ObeliskV6.Bridges.SquareFoundationJoin.meridianTraceless p) u v) ↔
    Obelisk.SquareFoundation.HasMeridianPort p
-/
#guard_msgs in
#check ObeliskV6.Bridges.SquareFoundationJoin.meridianTraceless_port_iff

/--
info: 'ObeliskV6.Bridges.SquareFoundationJoin.meridianTraceless_escape_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SquareFoundationJoin.meridianTraceless_escape_iff

/--
info: ObeliskV6.Bridges.SquareFoundationJoin.meridianTraceless_escape_iff {F Θ : Type} [Lean.Grind.Field F] (h2 : 2 ≠ 0)
  (p : Obelisk.Pt F Θ) :
  ObeliskV6.Forms.Diagonal.Escape ObeliskV6.Forms.SquareClass.SameDir
      (ObeliskV6.Forms.SquareClass.act (ObeliskV6.Bridges.SquareFoundationJoin.meridianTraceless p)) ↔
    ¬Obelisk.SquareFoundation.HasMeridianPort p
-/
#guard_msgs in
#check ObeliskV6.Bridges.SquareFoundationJoin.meridianTraceless_escape_iff

/--
info: def ObeliskV6.Bridges.SquareFoundationJoin.gaussAxisPt : Obelisk.Pt ObeliskV6.Forms.Gauss.GQ Unit :=
{ r := 0, θ := (), h := 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SquareFoundationJoin.gaussAxisPt

/--
info: def ObeliskV6.Bridges.SquareFoundationJoin.gaussIncompletePt : Obelisk.Pt ObeliskV6.Forms.Gauss.GQ Unit :=
{ r := (1 + ObeliskV6.Forms.Gauss.GQ.I) / 2, θ := (), h := (1 + ObeliskV6.Forms.Gauss.GQ.I) / 2 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SquareFoundationJoin.gaussIncompletePt

/--
info: 'ObeliskV6.Bridges.SquareFoundationJoin.gauss_axis_and_incomplete_pts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SquareFoundationJoin.gauss_axis_and_incomplete_pts

/--
info: ObeliskV6.Bridges.SquareFoundationJoin.gauss_axis_and_incomplete_pts :
  Obelisk.SquareFoundation.disc ObeliskV6.Bridges.SquareFoundationJoin.gaussAxisPt = -1 ∧
    Obelisk.SquareFoundation.HasMeridianPort ObeliskV6.Bridges.SquareFoundationJoin.gaussAxisPt ∧
      Obelisk.SquareFoundation.disc ObeliskV6.Bridges.SquareFoundationJoin.gaussIncompletePt =
          ObeliskV6.Forms.Gauss.GQ.I ∧
        ¬Obelisk.SquareFoundation.HasMeridianPort ObeliskV6.Bridges.SquareFoundationJoin.gaussIncompletePt ∧
          ObeliskV6.Forms.Diagonal.Escape ObeliskV6.Forms.SquareClass.SameDir
            (ObeliskV6.Forms.SquareClass.act
              (ObeliskV6.Bridges.SquareFoundationJoin.meridianTraceless
                ObeliskV6.Bridges.SquareFoundationJoin.gaussIncompletePt))
-/
#guard_msgs in
#check ObeliskV6.Bridges.SquareFoundationJoin.gauss_axis_and_incomplete_pts

/--
info: 'ObeliskV6.Bridges.SquareFoundationJoin.oneForm_mdet_eq_neg_quarter_disc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SquareFoundationJoin.oneForm_mdet_eq_neg_quarter_disc

/--
info: ObeliskV6.Bridges.SquareFoundationJoin.oneForm_mdet_eq_neg_quarter_disc {Θ : Type} (r h : Rat) (θ : Θ) :
  4 * ObeliskV6.Bridges.OneForm.mdet r h = -Obelisk.SquareFoundation.disc { r := r, θ := θ, h := h }
-/
#guard_msgs in
#check ObeliskV6.Bridges.SquareFoundationJoin.oneForm_mdet_eq_neg_quarter_disc

/--
info: 'ObeliskV6.Bridges.SquareFoundationJoin.oneForm_isotropic_iff_meridianPort' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SquareFoundationJoin.oneForm_isotropic_iff_meridianPort

/--
info: ObeliskV6.Bridges.SquareFoundationJoin.oneForm_isotropic_iff_meridianPort {Θ : Type} (r h : Rat) (θ : Θ) :
  ObeliskV6.Bridges.OneForm.Isotropic ((1 - h) / 2) (r / 2) 0 ↔
    Obelisk.SquareFoundation.HasMeridianPort { r := r, θ := θ, h := h }
-/
#guard_msgs in
#check ObeliskV6.Bridges.SquareFoundationJoin.oneForm_isotropic_iff_meridianPort

/--
info: 'ObeliskV6.Bridges.SquareFoundationJoin.op_sq_eq_quarter_disc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SquareFoundationJoin.op_sq_eq_quarter_disc

/--
info: ObeliskV6.Bridges.SquareFoundationJoin.op_sq_eq_quarter_disc {Θ : Type} (p : Obelisk.Pt Rat Θ) (x₀ z₀ : Rat)
  (hv : ObeliskV6.Bridges.FormBoundary.Reads p x₀ z₀) :
  4 * (ObeliskV6.Bridges.SetpointRatio.op p x₀ z₀).sq = Obelisk.SquareFoundation.disc p
-/
#guard_msgs in
#check ObeliskV6.Bridges.SquareFoundationJoin.op_sq_eq_quarter_disc

/--
info: 'ObeliskV6.Bridges.SquareFoundationJoin.disc_sameClass_setpointRatio' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SquareFoundationJoin.disc_sameClass_setpointRatio

/--
info: ObeliskV6.Bridges.SquareFoundationJoin.disc_sameClass_setpointRatio {Θ : Type} (p : Obelisk.Pt Rat Θ)
  (hne : p.r - (1 - p.h) ≠ 0) :
  ObeliskV6.Bridges.SetpointRatio.SameClass (Obelisk.SquareFoundation.disc p)
    (ObeliskV6.Bridges.SetpointRatio.setpointRatio p)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SquareFoundationJoin.disc_sameClass_setpointRatio

/--
info: 'ObeliskV6.Bridges.SquareFoundationJoin.meridianPort_iff_setpointRatio_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SquareFoundationJoin.meridianPort_iff_setpointRatio_square

/--
info: ObeliskV6.Bridges.SquareFoundationJoin.meridianPort_iff_setpointRatio_square {Θ : Type} (p : Obelisk.Pt Rat Θ)
  (hne : p.r - (1 - p.h) ≠ 0) :
  Obelisk.SquareFoundation.HasMeridianPort p ↔
    Obelisk.SquareFoundation.IsSquare (ObeliskV6.Bridges.SetpointRatio.setpointRatio p)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SquareFoundationJoin.meridianPort_iff_setpointRatio_square

/--
info: def ObeliskV6.Bridges.SquareFoundationJoin.gradedAction : {α Θ : Type} →
  [Lean.Grind.CommRing α] → Bool → Obelisk.SquareFoundation.GradedPt α Θ → Obelisk.SquareFoundation.GradedPt α Θ :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (e : Bool) (q : Obelisk.SquareFoundation.GradedPt α Θ) =>
  if e = true then Obelisk.SquareFoundation.flipGraded q else q
-/
#guard_msgs in
#print ObeliskV6.Bridges.SquareFoundationJoin.gradedAction

/--
info: 'ObeliskV6.Bridges.SquareFoundationJoin.nappe_grading_matches_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SquareFoundationJoin.nappe_grading_matches_factor

/--
info: ObeliskV6.Bridges.SquareFoundationJoin.nappe_grading_matches_factor {α Θ : Type} [Lean.Grind.CommRing α]
  (p : Obelisk.Pt α Θ) (b : Bool) :
  Obelisk.SquareFoundation.disc (Obelisk.SquareFoundation.flipNappe p) = Obelisk.SquareFoundation.disc p ∧
    (Obelisk.SquareFoundation.HasMeridianPort (Obelisk.SquareFoundation.flipNappe p) ↔
        Obelisk.SquareFoundation.HasMeridianPort p) ∧
      ObeliskV6.Bridges.SquareFoundationJoin.gradedAction true
            (ObeliskV6.Bridges.SquareFoundationJoin.gradedAction true (p, b)) =
          (p, b) ∧
        (ObeliskV6.Bridges.SquareFoundationJoin.gradedAction true (p, b)).snd = !b ∧
          ObeliskV6.Bridges.SquareFoundationJoin.gradedAction true (p, b) ≠ (p, b) ∧
            ObeliskV6.Bridges.QuaternionFourClass.aa ObeliskV6.Bridges.QuaternionFourClass.tt = 1 ∧
              ObeliskV6.Bridges.QuaternionFourClass.aa ObeliskV6.Bridges.NappeChoice.gMinus = 0 ∧
                ObeliskV6.Bridges.QuaternionFourClass.pair4
                      (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.om)
                      ObeliskV6.Bridges.QuaternionFourClass.C4 =
                    -3 / 2 ∧
                  ObeliskV6.Bridges.QuaternionFourClass.pair4
                      (ObeliskV6.Bridges.QuaternionFourClass.half4 ObeliskV6.Bridges.QuaternionFourClass.om)
                      (ObeliskV6.Bridges.NappeChoice.crossAt ObeliskV6.Bridges.NappeChoice.gMinus
                        ObeliskV6.Bridges.QuaternionClass.cyc) =
                    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.SquareFoundationJoin.nappe_grading_matches_factor
