import ObeliskV6.Bridges.Information.TestLadder

/-! # Guard entries for `ObeliskV6.Bridges.Information.TestLadder`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.Information.TestLadder — `core/ObeliskV6/Bridges/Information/TestLadder.lean` -/

/--
info: def ObeliskV6.Bridges.Information.TestLadder.frame : Rat × Rat →
  Rat × Rat → Rat × Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (P Q R : Rat × Rat) =>
  { a := ObeliskV6.Forms.HarmonicQuadruple.bracket P R / ObeliskV6.Forms.HarmonicQuadruple.bracket P Q * Q.fst,
    b := ObeliskV6.Forms.HarmonicQuadruple.bracket R Q / ObeliskV6.Forms.HarmonicQuadruple.bracket P Q * P.fst,
    c := ObeliskV6.Forms.HarmonicQuadruple.bracket P R / ObeliskV6.Forms.HarmonicQuadruple.bracket P Q * Q.snd,
    d := ObeliskV6.Forms.HarmonicQuadruple.bracket R Q / ObeliskV6.Forms.HarmonicQuadruple.bracket P Q * P.snd }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.TestLadder.frame

/--
info: 'ObeliskV6.Bridges.Information.TestLadder.three_points_no_evidence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.TestLadder.three_points_no_evidence

/--
info: ObeliskV6.Bridges.Information.TestLadder.three_points_no_evidence (P Q R : Rat × Rat)
  (hPQ : ObeliskV6.Forms.HarmonicQuadruple.bracket P Q ≠ 0) (hPR : ObeliskV6.Forms.HarmonicQuadruple.bracket P R ≠ 0)
  (hRQ : ObeliskV6.Forms.HarmonicQuadruple.bracket R Q ≠ 0) :
  ObeliskV6.Forms.HarmonicQuadruple.det (ObeliskV6.Bridges.Information.TestLadder.frame P Q R) ≠ 0 ∧
    ObeliskV6.Forms.PortCrossRatio.gapp (ObeliskV6.Bridges.Information.TestLadder.frame P Q R)
          ObeliskV6.Forms.HarmonicQuadruple.infty =
        (ObeliskV6.Forms.HarmonicQuadruple.bracket P R / ObeliskV6.Forms.HarmonicQuadruple.bracket P Q * Q.fst,
          ObeliskV6.Forms.HarmonicQuadruple.bracket P R / ObeliskV6.Forms.HarmonicQuadruple.bracket P Q * Q.snd) ∧
      ObeliskV6.Forms.PortCrossRatio.gapp (ObeliskV6.Bridges.Information.TestLadder.frame P Q R)
            ObeliskV6.Forms.HarmonicQuadruple.zero =
          (ObeliskV6.Forms.HarmonicQuadruple.bracket R Q / ObeliskV6.Forms.HarmonicQuadruple.bracket P Q * P.fst,
            ObeliskV6.Forms.HarmonicQuadruple.bracket R Q / ObeliskV6.Forms.HarmonicQuadruple.bracket P Q * P.snd) ∧
        ObeliskV6.Forms.PortCrossRatio.gapp (ObeliskV6.Bridges.Information.TestLadder.frame P Q R)
            ObeliskV6.Forms.HarmonicQuadruple.one =
          R
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.TestLadder.three_points_no_evidence

/--
info: 'ObeliskV6.Bridges.Information.TestLadder.fourth_point_cross_ratio' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.TestLadder.fourth_point_cross_ratio

/--
info: ObeliskV6.Bridges.Information.TestLadder.fourth_point_cross_ratio (x : Rat) (hx : x ≠ 0) :
  ObeliskV6.Forms.PortCrossRatio.crossRatio ObeliskV6.Forms.HarmonicQuadruple.zero
      ObeliskV6.Forms.HarmonicQuadruple.infty ObeliskV6.Forms.HarmonicQuadruple.one
      (ObeliskV6.Forms.HarmonicQuadruple.pt x) =
    1 / x
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.TestLadder.fourth_point_cross_ratio

/--
info: 'ObeliskV6.Bridges.Information.TestLadder.fourth_point_determines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.TestLadder.fourth_point_determines

/--
info: ObeliskV6.Bridges.Information.TestLadder.fourth_point_determines (x y : Rat) (hx : x ≠ 0) (hy : y ≠ 0)
  (h :
    ObeliskV6.Forms.PortCrossRatio.crossRatio ObeliskV6.Forms.HarmonicQuadruple.zero
        ObeliskV6.Forms.HarmonicQuadruple.infty ObeliskV6.Forms.HarmonicQuadruple.one
        (ObeliskV6.Forms.HarmonicQuadruple.pt x) =
      ObeliskV6.Forms.PortCrossRatio.crossRatio ObeliskV6.Forms.HarmonicQuadruple.zero
        ObeliskV6.Forms.HarmonicQuadruple.infty ObeliskV6.Forms.HarmonicQuadruple.one
        (ObeliskV6.Forms.HarmonicQuadruple.pt y)) :
  x = y
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.TestLadder.fourth_point_determines

/--
info: def ObeliskV6.Bridges.Information.TestLadder.Sg : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
{ a := 0, b := -1, c := 1, d := 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.TestLadder.Sg

/--
info: def ObeliskV6.Bridges.Information.TestLadder.Tg : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
{ a := 1, b := 1, c := 0, d := 1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.TestLadder.Tg

/--
info: def ObeliskV6.Bridges.Information.TestLadder.negI : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
{ a := -1, b := 0, c := 0, d := -1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.TestLadder.negI

/--
info: 'ObeliskV6.Bridges.Information.TestLadder.composition_S' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.TestLadder.composition_S

/--
info: ObeliskV6.Bridges.Information.TestLadder.composition_S :
  ObeliskV6.Bridges.Information.TestLadder.Sg.mul ObeliskV6.Bridges.Information.TestLadder.Sg =
    ObeliskV6.Bridges.Information.TestLadder.negI
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.TestLadder.composition_S

/--
info: 'ObeliskV6.Bridges.Information.TestLadder.composition_ST' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.TestLadder.composition_ST

/--
info: ObeliskV6.Bridges.Information.TestLadder.composition_ST :
  ((ObeliskV6.Bridges.Information.TestLadder.Sg.mul ObeliskV6.Bridges.Information.TestLadder.Tg).mul
          (ObeliskV6.Bridges.Information.TestLadder.Sg.mul ObeliskV6.Bridges.Information.TestLadder.Tg)).mul
      (ObeliskV6.Bridges.Information.TestLadder.Sg.mul ObeliskV6.Bridges.Information.TestLadder.Tg) =
    ObeliskV6.Bridges.Information.TestLadder.negI
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.TestLadder.composition_ST
