import ObeliskV6.Analysis.Information.BoostTemperature

/-! # Guard entries for `ObeliskV6.Analysis.Information.BoostTemperature`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.BoostTemperature — `ObeliskV6/Analysis/Information/BoostTemperature.lean` -/

/--
info: def ObeliskV6.Analysis.Information.BoostTemperature.boostPlus : ℝ → ℝ → ℝ → ℝ :=
fun (t z η : ℝ) => (t + z) * Real.exp η
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.BoostTemperature.boostPlus

/--
info: def ObeliskV6.Analysis.Information.BoostTemperature.boostMinus : ℝ → ℝ → ℝ → ℝ :=
fun (t z η : ℝ) => (t - z) * Real.exp (-η)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.BoostTemperature.boostMinus

/--
info: 'ObeliskV6.Analysis.Information.BoostTemperature.boost_t' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.BoostTemperature.boost_t

/--
info: ObeliskV6.Analysis.Information.BoostTemperature.boost_t (t z η : ℝ) :
  (ObeliskV6.Analysis.Information.BoostTemperature.boostPlus t z η +
        ObeliskV6.Analysis.Information.BoostTemperature.boostMinus t z η) /
      2 =
    t * Real.cosh η + z * Real.sinh η
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.BoostTemperature.boost_t

/--
info: 'ObeliskV6.Analysis.Information.BoostTemperature.boost_z' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.BoostTemperature.boost_z

/--
info: ObeliskV6.Analysis.Information.BoostTemperature.boost_z (t z η : ℝ) :
  (ObeliskV6.Analysis.Information.BoostTemperature.boostPlus t z η -
        ObeliskV6.Analysis.Information.BoostTemperature.boostMinus t z η) /
      2 =
    t * Real.sinh η + z * Real.cosh η
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.BoostTemperature.boost_z

/--
info: 'ObeliskV6.Analysis.Information.BoostTemperature.boost_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.BoostTemperature.boost_det

/--
info: ObeliskV6.Analysis.Information.BoostTemperature.boost_det (t z x η : ℝ) :
  ObeliskV6.Analysis.Information.BoostTemperature.boostPlus t z η *
        ObeliskV6.Analysis.Information.BoostTemperature.boostMinus t z η -
      x ^ 2 =
    t ^ 2 - x ^ 2 - z ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.BoostTemperature.boost_det

/--
info: 'ObeliskV6.Analysis.Information.BoostTemperature.state_is_boost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.BoostTemperature.state_is_boost

/--
info: ObeliskV6.Analysis.Information.BoostTemperature.state_is_boost {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
  (1 + r) / 2 =
      Real.exp (ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds r) /
        (Real.exp (ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds r) + 1) ∧
    (1 - r) / 2 = 1 / (Real.exp (ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds r) + 1)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.BoostTemperature.state_is_boost

/--
info: 'ObeliskV6.Analysis.Information.BoostTemperature.modular_is_boost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.BoostTemperature.modular_is_boost

/--
info: ObeliskV6.Analysis.Information.BoostTemperature.modular_is_boost {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
  -Real.log ((1 + r) / 2) - -Real.log ((1 - r) / 2) = -ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds r
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.BoostTemperature.modular_is_boost

/--
info: 'ObeliskV6.Analysis.Information.BoostTemperature.beta_is_distance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.BoostTemperature.beta_is_distance

/--
info: ObeliskV6.Analysis.Information.BoostTemperature.beta_is_distance {x z r : ℝ} (hr : r ^ 2 = x ^ 2 + z ^ 2) (h0 : 0 ≤ r)
  (h1 : r < 1) :
  ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds r =
    ObeliskV6.Analysis.Information.HilbertDisk.hilbert (ObeliskV6.Analysis.Information.HilbertDisk.state x z)
      ObeliskV6.Analysis.Information.HilbertDisk.omega
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.BoostTemperature.beta_is_distance

/--
info: 'ObeliskV6.Analysis.Information.BoostTemperature.beta_onto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.BoostTemperature.beta_onto

/--
info: ObeliskV6.Analysis.Information.BoostTemperature.beta_onto {β : ℝ} (hβ : 0 ≤ β) :
  ∃ (r : ℝ), 0 ≤ r ∧ r < 1 ∧ ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds r = β
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.BoostTemperature.beta_onto
