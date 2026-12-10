import ObeliskV6.Analysis.Information.FormTemperature

/-! # Guard entries for `ObeliskV6.Analysis.Information.FormTemperature`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.FormTemperature — `ObeliskV6/Analysis/Information/FormTemperature.lean` -/

/--
info: 'ObeliskV6.Analysis.Information.FormTemperature.one_quantity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FormTemperature.one_quantity

/--
info: ObeliskV6.Analysis.Information.FormTemperature.one_quantity {x z r : ℝ} (hr : r ^ 2 = x ^ 2 + z ^ 2) (h0 : 0 ≤ r)
  (h1 : r < 1) :
  have ℓ := ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds r;
  ObeliskV6.Analysis.Information.HilbertDisk.hilbert (ObeliskV6.Analysis.Information.HilbertDisk.state x z)
        ObeliskV6.Analysis.Information.HilbertDisk.omega =
      ℓ ∧
    (1 + r) / 2 = Real.exp ℓ / (Real.exp ℓ + 1) ∧
      (1 - r) / 2 = 1 / (Real.exp ℓ + 1) ∧ -Real.log ((1 + r) / 2) - -Real.log ((1 - r) / 2) = -ℓ
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FormTemperature.one_quantity

/--
info: 'ObeliskV6.Analysis.Information.FormTemperature.to_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FormTemperature.to_boundary

/--
info: ObeliskV6.Analysis.Information.FormTemperature.to_boundary :
  Filter.Tendsto ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds (nhdsWithin 1 (Set.Iio 1)) Filter.atTop
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FormTemperature.to_boundary

/--
info: 'ObeliskV6.Analysis.Information.FormTemperature.boundary_unreachable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FormTemperature.boundary_unreachable

/--
info: ObeliskV6.Analysis.Information.FormTemperature.boundary_unreachable {A B : ObeliskV6.Analysis.Information.HilbertDisk.F}
  (hA : A.Interior) (hd : B.det = 0) (l : ℝ) : ¬∀ (u v : ℝ), A.val u v ≤ l * B.val u v
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FormTemperature.boundary_unreachable

/--
info: 'ObeliskV6.Analysis.Information.FormTemperature.every_beta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FormTemperature.every_beta

/--
info: ObeliskV6.Analysis.Information.FormTemperature.every_beta {β : ℝ} (hβ : 0 ≤ β) :
  ∃ (r : ℝ),
    0 ≤ r ∧
      r < 1 ∧
        ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds r = β ∧
          ObeliskV6.Analysis.Information.HilbertDisk.hilbert (ObeliskV6.Analysis.Information.HilbertDisk.state r 0)
              ObeliskV6.Analysis.Information.HilbertDisk.omega =
            β
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FormTemperature.every_beta

/--
info: 'ObeliskV6.Analysis.Information.FormTemperature.at_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FormTemperature.at_two_pi

/--
info: ObeliskV6.Analysis.Information.FormTemperature.at_two_pi {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
  ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds r = 2 * Real.pi ↔ r = Real.tanh Real.pi
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FormTemperature.at_two_pi

/--
info: 'ObeliskV6.Analysis.Information.FormTemperature.distance_two_pi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FormTemperature.distance_two_pi

/--
info: ObeliskV6.Analysis.Information.FormTemperature.distance_two_pi {x z : ℝ} (hr : Real.tanh Real.pi ^ 2 = x ^ 2 + z ^ 2)
  (h0 : 0 ≤ Real.tanh Real.pi) :
  ObeliskV6.Analysis.Information.HilbertDisk.hilbert (ObeliskV6.Analysis.Information.HilbertDisk.state x z)
      ObeliskV6.Analysis.Information.HilbertDisk.omega =
    2 * Real.pi
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FormTemperature.distance_two_pi
