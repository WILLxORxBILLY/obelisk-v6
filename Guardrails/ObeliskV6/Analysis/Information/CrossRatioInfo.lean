import ObeliskV6.Analysis.Information.CrossRatioInfo

/-! # Guard entries for `ObeliskV6.Analysis.Information.CrossRatioInfo`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.CrossRatioInfo — `ObeliskV6/Analysis/Information/CrossRatioInfo.lean` -/

/--
info: 'ObeliskV6.Analysis.Information.CrossRatioInfo.log_crossRatio_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CrossRatioInfo.log_crossRatio_add

/--
info: ObeliskV6.Analysis.Information.CrossRatioInfo.log_crossRatio_add (a b c d e : ℚ × ℚ)
  (h1 : ObeliskV6.Forms.HarmonicQuadruple.bracket a d ≠ 0) (h2 : ObeliskV6.Forms.HarmonicQuadruple.bracket b d ≠ 0)
  (h3 : ObeliskV6.Forms.HarmonicQuadruple.bracket a e ≠ 0) (h4 : ObeliskV6.Forms.HarmonicQuadruple.bracket b c ≠ 0)
  (h5 : ObeliskV6.Forms.PortCrossRatio.crossRatio a b c d ≠ 0)
  (h6 : ObeliskV6.Forms.PortCrossRatio.crossRatio a b d e ≠ 0) :
  Real.log (↑(ObeliskV6.Forms.PortCrossRatio.crossRatio a b c e) : ℝ) =
    Real.log (↑(ObeliskV6.Forms.PortCrossRatio.crossRatio a b c d) : ℝ) +
      Real.log (↑(ObeliskV6.Forms.PortCrossRatio.crossRatio a b d e) : ℝ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CrossRatioInfo.log_crossRatio_add

/--
info: def ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds : ℝ → ℝ :=
fun (m : ℝ) => Real.log ((1 + m) / (1 - m))
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds

/--
info: 'ObeliskV6.Analysis.Information.CrossRatioInfo.log_crossRatio_axis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CrossRatioInfo.log_crossRatio_axis

/--
info: ObeliskV6.Analysis.Information.CrossRatioInfo.log_crossRatio_axis (m m' : ℚ) (h : m < 1) (h' : m' < 1) (hm : -1 < m)
  (hm' : -1 < m') :
  Real.log
      (↑(ObeliskV6.Forms.PortCrossRatio.crossRatio (ObeliskV6.Forms.HarmonicQuadruple.pt 1)
            (ObeliskV6.Forms.HarmonicQuadruple.pt (-1)) (ObeliskV6.Forms.HarmonicQuadruple.pt m)
            (ObeliskV6.Forms.HarmonicQuadruple.pt m')) :
        ℝ) =
    ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds (↑m' : ℝ) -
      ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds (↑m : ℝ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CrossRatioInfo.log_crossRatio_axis

/--
info: 'ObeliskV6.Analysis.Information.CrossRatioInfo.klBin_eq_relEnt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CrossRatioInfo.klBin_eq_relEnt

/--
info: ObeliskV6.Analysis.Information.CrossRatioInfo.klBin_eq_relEnt (p q : ℝ) :
  ObeliskV6.Analysis.Information.SeamSplit.klBin p q =
    ObeliskV6.Analysis.Information.Shannon.relEnt ![p, 1 - p] ![q, 1 - q]
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CrossRatioInfo.klBin_eq_relEnt

/--
info: 'ObeliskV6.Analysis.Information.CrossRatioInfo.jeffreys_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CrossRatioInfo.jeffreys_eq

/--
info: ObeliskV6.Analysis.Information.CrossRatioInfo.jeffreys_eq (m m' : ℚ) (h : m < 1) (h' : m' < 1) (hm : -1 < m)
  (hm' : -1 < m') :
  ObeliskV6.Analysis.Information.SeamSplit.klBin ((1 + (↑m : ℝ)) / 2) ((1 + (↑m' : ℝ)) / 2) +
      ObeliskV6.Analysis.Information.SeamSplit.klBin ((1 + (↑m' : ℝ)) / 2) ((1 + (↑m : ℝ)) / 2) =
    ((↑m' : ℝ) - (↑m : ℝ)) / 2 *
      Real.log
        (↑(ObeliskV6.Forms.PortCrossRatio.crossRatio (ObeliskV6.Forms.HarmonicQuadruple.pt 1)
              (ObeliskV6.Forms.HarmonicQuadruple.pt (-1)) (ObeliskV6.Forms.HarmonicQuadruple.pt m)
              (ObeliskV6.Forms.HarmonicQuadruple.pt m')) :
          ℝ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CrossRatioInfo.jeffreys_eq

/--
info: 'ObeliskV6.Analysis.Information.CrossRatioInfo.hasDerivAt_logOdds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CrossRatioInfo.hasDerivAt_logOdds

/--
info: ObeliskV6.Analysis.Information.CrossRatioInfo.hasDerivAt_logOdds (m : ℝ) (h1 : m < 1) (h2 : -1 < m) :
  HasDerivAt ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds (2 / (1 - m ^ 2)) m
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CrossRatioInfo.hasDerivAt_logOdds

/--
info: 'ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds_deriv_twice_fisher' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds_deriv_twice_fisher

/--
info: ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds_deriv_twice_fisher (m : ℝ) (h1 : m < 1) (h2 : -1 < m) :
  2 / (1 - m ^ 2) = 2 * ((1 / 2) ^ 2 / ((1 + m) / 2) + (-(1 / 2)) ^ 2 / ((1 - m) / 2))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds_deriv_twice_fisher

/--
info: 'ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds_tendsto_atTop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds_tendsto_atTop

/--
info: ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds_tendsto_atTop :
  Filter.Tendsto ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds (nhdsWithin 1 (Set.Iio 1)) Filter.atTop
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds_tendsto_atTop

/--
info: 'ObeliskV6.Analysis.Information.CrossRatioInfo.foldCost_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CrossRatioInfo.foldCost_tendsto

/--
info: ObeliskV6.Analysis.Information.CrossRatioInfo.foldCost_tendsto :
  Filter.Tendsto (fun (m : ℝ) => ObeliskV6.Analysis.Information.BoundaryEntropy.foldCost (1 - m))
    (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.log 2))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CrossRatioInfo.foldCost_tendsto
