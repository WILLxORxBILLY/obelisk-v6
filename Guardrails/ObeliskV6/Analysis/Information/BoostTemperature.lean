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

/--
info: 'ObeliskV6.Analysis.Information.BoostTemperature.rapidity_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.BoostTemperature.rapidity_half

/--
info: ObeliskV6.Analysis.Information.BoostTemperature.rapidity_half {r : ℝ} (h0 : -1 < r) (h1 : r < 1) :
  r = Real.tanh (ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds r / 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.BoostTemperature.rapidity_half

/--
info: def ObeliskV6.Analysis.Information.BoostTemperature.Nmat : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
fun (nx nz : ℝ) => !![nz, nx; nx, -nz]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.BoostTemperature.Nmat

/--
info: 'ObeliskV6.Analysis.Information.BoostTemperature.N_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.BoostTemperature.N_sq

/--
info: ObeliskV6.Analysis.Information.BoostTemperature.N_sq {nx nz : ℝ} (hn : nx ^ 2 + nz ^ 2 = 1) :
  ObeliskV6.Analysis.Information.BoostTemperature.Nmat nx nz *
      ObeliskV6.Analysis.Information.BoostTemperature.Nmat nx nz =
    1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.BoostTemperature.N_sq

/--
info: def ObeliskV6.Analysis.Information.BoostTemperature.gN : ℝ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
fun (nx nz η : ℝ) =>
  Real.cosh (η / 2) • 1 + Real.sinh (η / 2) • ObeliskV6.Analysis.Information.BoostTemperature.Nmat nx nz
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.BoostTemperature.gN

/--
info: 'ObeliskV6.Analysis.Information.BoostTemperature.boost_centre' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.BoostTemperature.boost_centre

/--
info: ObeliskV6.Analysis.Information.BoostTemperature.boost_centre {nx nz : ℝ} (hn : nx ^ 2 + nz ^ 2 = 1) (η : ℝ) :
  ObeliskV6.Analysis.Information.BoostTemperature.gN nx nz η * (1 / 2) • 1 *
      ObeliskV6.Analysis.Information.BoostTemperature.gN nx nz η =
    (1 / 2) • (Real.cosh η • 1 + Real.sinh η • ObeliskV6.Analysis.Information.BoostTemperature.Nmat nx nz)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.BoostTemperature.boost_centre

/--
info: 'ObeliskV6.Analysis.Information.BoostTemperature.state_any_direction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.BoostTemperature.state_any_direction

/--
info: ObeliskV6.Analysis.Information.BoostTemperature.state_any_direction (nx nz η : ℝ) :
  (1 / (2 * Real.cosh η)) •
      (Real.cosh η • 1 + Real.sinh η • ObeliskV6.Analysis.Information.BoostTemperature.Nmat nx nz) =
    (1 / 2) • (1 + Real.tanh η • ObeliskV6.Analysis.Information.BoostTemperature.Nmat nx nz)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.BoostTemperature.state_any_direction

/--
info: 'ObeliskV6.Analysis.Information.BoostTemperature.modular_any_direction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.BoostTemperature.modular_any_direction

/--
info: ObeliskV6.Analysis.Information.BoostTemperature.modular_any_direction {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) {nx nz : ℝ}
  (hn : nx ^ 2 + nz ^ 2 = 1) :
  have Pp := (1 / 2) • (1 + ObeliskV6.Analysis.Information.BoostTemperature.Nmat nx nz);
  have Pm := (1 / 2) • (1 - ObeliskV6.Analysis.Information.BoostTemperature.Nmat nx nz);
  Pp * Pp = Pp ∧
    Pm * Pm = Pm ∧
      Pp * Pm = 0 ∧
        ((1 + r) / 2) • Pp + ((1 - r) / 2) • Pm =
            (1 / 2) • (1 + r • ObeliskV6.Analysis.Information.BoostTemperature.Nmat nx nz) ∧
          -Real.log ((1 + r) / 2) • Pp + -Real.log ((1 - r) / 2) • Pm =
            (-(Real.log ((1 + r) / 2) + Real.log ((1 - r) / 2)) / 2) • 1 -
              (ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds r / 2) •
                ObeliskV6.Analysis.Information.BoostTemperature.Nmat nx nz
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.BoostTemperature.modular_any_direction
