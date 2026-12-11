import ObeliskV6.Analysis.Information.LeakRecovery

/-! # Guard entries for `ObeliskV6.Analysis.Information.LeakRecovery`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.LeakRecovery — `ObeliskV6/Analysis/Information/LeakRecovery.lean` -/

/--
info: def ObeliskV6.Analysis.Information.LeakRecovery.angle : ℝ → ℝ → ℝ :=
fun (m M : ℝ) => (Real.arccos m - Real.arccos M) / 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.LeakRecovery.angle

/--
info: 'ObeliskV6.Analysis.Information.LeakRecovery.centred_angle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.LeakRecovery.centred_angle

/--
info: ObeliskV6.Analysis.Information.LeakRecovery.centred_angle {Δ : ℝ} (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1) :
  ObeliskV6.Analysis.Information.LeakRecovery.angle (-Δ) Δ = Real.arcsin Δ ∧
    Real.cos (ObeliskV6.Analysis.Information.LeakRecovery.angle (-Δ) Δ) = √(1 - Δ ^ 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.LeakRecovery.centred_angle

/--
info: 'ObeliskV6.Analysis.Information.LeakRecovery.centred_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.LeakRecovery.centred_error

/--
info: ObeliskV6.Analysis.Information.LeakRecovery.centred_error {Δ : ℝ} (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1) :
  (1 - Real.cos (ObeliskV6.Analysis.Information.LeakRecovery.angle (-Δ) Δ)) / 2 = (1 - √(1 - Δ ^ 2)) / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.LeakRecovery.centred_error

/--
info: 'ObeliskV6.Analysis.Information.LeakRecovery.centred_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.LeakRecovery.centred_bounds

/--
info: ObeliskV6.Analysis.Information.LeakRecovery.centred_bounds {Δ : ℝ} (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1) :
  Δ ^ 2 / 4 ≤ (1 - √(1 - Δ ^ 2)) / 2 ∧ (1 - √(1 - Δ ^ 2)) / 2 ≤ Δ ^ 2 / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.LeakRecovery.centred_bounds

/--
info: 'ObeliskV6.Analysis.Information.LeakRecovery.defect_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.LeakRecovery.defect_error

/--
info: ObeliskV6.Analysis.Information.LeakRecovery.defect_error (D : ℝ) :
  (1 - √(1 - (D / 4) ^ 2)) / 2 = (1 - √(1 - D ^ 2 / 16)) / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.LeakRecovery.defect_error

/--
info: 'ObeliskV6.Analysis.Information.LeakRecovery.deterministic_angle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.LeakRecovery.deterministic_angle

/--
info: ObeliskV6.Analysis.Information.LeakRecovery.deterministic_angle {Δ : ℝ} (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1) :
  Real.cos (ObeliskV6.Analysis.Information.LeakRecovery.angle (1 - 2 * Δ) 1) = √(1 - Δ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.LeakRecovery.deterministic_angle
