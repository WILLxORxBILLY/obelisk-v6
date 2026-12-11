import ObeliskV6.Bridges.Information.CrossRatioOdds

/-! # Guard entries for `ObeliskV6.Bridges.Information.CrossRatioOdds`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.Information.CrossRatioOdds — `ObeliskV6/Bridges/Information/CrossRatioOdds.lean` -/

/--
info: 'ObeliskV6.Bridges.Information.CrossRatioOdds.crossRatio_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.CrossRatioOdds.crossRatio_mul

/--
info: ObeliskV6.Bridges.Information.CrossRatioOdds.crossRatio_mul (a b c d e : Rat × Rat)
  (h1 : ObeliskV6.Forms.HarmonicQuadruple.bracket a d ≠ 0) (h2 : ObeliskV6.Forms.HarmonicQuadruple.bracket b d ≠ 0)
  (h3 : ObeliskV6.Forms.HarmonicQuadruple.bracket a e ≠ 0) (h4 : ObeliskV6.Forms.HarmonicQuadruple.bracket b c ≠ 0) :
  ObeliskV6.Forms.PortCrossRatio.crossRatio a b c d * ObeliskV6.Forms.PortCrossRatio.crossRatio a b d e =
    ObeliskV6.Forms.PortCrossRatio.crossRatio a b c e
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.CrossRatioOdds.crossRatio_mul

/--
info: def ObeliskV6.Bridges.Information.CrossRatioOdds.odds : Rat → Rat :=
fun (m : Rat) => (1 + m) / (1 - m)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.CrossRatioOdds.odds

/--
info: 'ObeliskV6.Bridges.Information.CrossRatioOdds.crossRatio_axis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.CrossRatioOdds.crossRatio_axis

/--
info: ObeliskV6.Bridges.Information.CrossRatioOdds.crossRatio_axis (m m' : Rat) (h : m ≠ 1) (h' : m' ≠ 1) (hm : m ≠ -1) :
  ObeliskV6.Forms.PortCrossRatio.crossRatio (ObeliskV6.Forms.HarmonicQuadruple.pt 1)
      (ObeliskV6.Forms.HarmonicQuadruple.pt (-1)) (ObeliskV6.Forms.HarmonicQuadruple.pt m)
      (ObeliskV6.Forms.HarmonicQuadruple.pt m') =
    ObeliskV6.Bridges.Information.CrossRatioOdds.odds m' / ObeliskV6.Bridges.Information.CrossRatioOdds.odds m
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.CrossRatioOdds.crossRatio_axis

/--
info: 'ObeliskV6.Bridges.Information.CrossRatioOdds.crossRatio_axis_one_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.CrossRatioOdds.crossRatio_axis_one_iff

/--
info: ObeliskV6.Bridges.Information.CrossRatioOdds.crossRatio_axis_one_iff (m m' : Rat) (h : m ≠ 1) (h' : m' ≠ 1)
  (hm : m ≠ -1) (hm' : m' ≠ -1) :
  ObeliskV6.Forms.PortCrossRatio.crossRatio (ObeliskV6.Forms.HarmonicQuadruple.pt 1)
        (ObeliskV6.Forms.HarmonicQuadruple.pt (-1)) (ObeliskV6.Forms.HarmonicQuadruple.pt m)
        (ObeliskV6.Forms.HarmonicQuadruple.pt m') =
      1 ↔
    m = m'
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.CrossRatioOdds.crossRatio_axis_one_iff

/--
info: 'ObeliskV6.Bridges.Information.CrossRatioOdds.crossRatio_axis_degenerate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.CrossRatioOdds.crossRatio_axis_degenerate

/--
info: ObeliskV6.Bridges.Information.CrossRatioOdds.crossRatio_axis_degenerate (m : Rat) :
  ObeliskV6.Forms.PortCrossRatio.crossRatio (ObeliskV6.Forms.HarmonicQuadruple.pt 1)
        (ObeliskV6.Forms.HarmonicQuadruple.pt (-1)) (ObeliskV6.Forms.HarmonicQuadruple.pt m)
        (ObeliskV6.Forms.HarmonicQuadruple.pt 1) =
      0 ∧
    ObeliskV6.Forms.HarmonicQuadruple.bracket (ObeliskV6.Forms.HarmonicQuadruple.pt 1)
          (ObeliskV6.Forms.HarmonicQuadruple.pt 1) *
        ObeliskV6.Forms.HarmonicQuadruple.bracket (ObeliskV6.Forms.HarmonicQuadruple.pt (-1))
          (ObeliskV6.Forms.HarmonicQuadruple.pt m) =
      0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.CrossRatioOdds.crossRatio_axis_degenerate

/-! ## ObeliskV6.Bridges.Information.CrossRatioOdds — `core/ObeliskV6/Bridges/Information/CrossRatioOdds.lean` -/

/--
info: 'ObeliskV6.Bridges.Information.CrossRatioOdds.crossRatio_eq_endpointRatio' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.CrossRatioOdds.crossRatio_eq_endpointRatio

/--
info: ObeliskV6.Bridges.Information.CrossRatioOdds.crossRatio_eq_endpointRatio (P Q R S : Rat × Rat) :
  ObeliskV6.Forms.PortCrossRatio.crossRatio P Q R S =
    Obelisk.endpointRatio (ObeliskV6.Forms.HarmonicQuadruple.bracket P R)
      (ObeliskV6.Forms.HarmonicQuadruple.bracket P S) (ObeliskV6.Forms.HarmonicQuadruple.bracket Q R)
      (ObeliskV6.Forms.HarmonicQuadruple.bracket Q S)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.CrossRatioOdds.crossRatio_eq_endpointRatio

/--
info: 'ObeliskV6.Bridges.Information.CrossRatioOdds.crossRatio_scale_cancels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.CrossRatioOdds.crossRatio_scale_cancels

/--
info: ObeliskV6.Bridges.Information.CrossRatioOdds.crossRatio_scale_cancels (u v x y : Rat) (P Q R S : Rat × Rat) (hu : u ≠ 0)
  (hv : v ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
  ObeliskV6.Forms.PortCrossRatio.crossRatio (u * P.fst, u * P.snd) (v * Q.fst, v * Q.snd) (x * R.fst, x * R.snd)
      (y * S.fst, y * S.snd) =
    ObeliskV6.Forms.PortCrossRatio.crossRatio P Q R S
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.CrossRatioOdds.crossRatio_scale_cancels
