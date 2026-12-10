import ObeliskV6.Analysis.Substrate.Volumes

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.Volumes`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.Volumes — `ObeliskV6/Analysis/Substrate/Volumes.lean` -/

/--
info: def Obelisk.Substrate.fromRevolution : Obelisk.Substrate.Revolution.Point ≃ₗ[ℝ] Obelisk.Substrate.Spin3 :=
{ toFun := fun (p : Obelisk.Substrate.Revolution.Point) => (p.2, p.1.ofLp 0, p.1.ofLp 1),
  map_add' := Obelisk.Substrate.fromRevolution._proof_2, map_smul' := Obelisk.Substrate.fromRevolution._proof_3,
  invFun := fun (p : Obelisk.Substrate.Spin3) =>
    (((WithLp.equiv 2 (Fin 2 → ℝ)).symm : (Fin 2 → ℝ) → WithLp 2 (Fin 2 → ℝ)) ![p.2.1, p.2.2], p.1),
  left_inv := Obelisk.Substrate.fromRevolution._proof_5, right_inv := Obelisk.Substrate.fromRevolution._proof_6 }
-/
#guard_msgs in
#print Obelisk.Substrate.fromRevolution

/--
info: 'Obelisk.Substrate.horizontal_norm_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.horizontal_norm_eq

/--
info: Obelisk.Substrate.horizontal_norm_eq (p : Obelisk.Substrate.Revolution.Point) :
  ‖p.1‖ =
    √(((Obelisk.Substrate.fromRevolution : Obelisk.Substrate.Revolution.Point → Obelisk.Substrate.Spin3) p).2.1 ^ 2 +
        ((Obelisk.Substrate.fromRevolution : Obelisk.Substrate.Revolution.Point → Obelisk.Substrate.Spin3) p).2.2 ^ 2)
-/
#guard_msgs in
#check Obelisk.Substrate.horizontal_norm_eq

/--
info: 'Obelisk.Substrate.fromRevolution_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.fromRevolution_continuous

/--
info: Obelisk.Substrate.fromRevolution_continuous :
  Continuous (⇑Obelisk.Substrate.fromRevolution : Obelisk.Substrate.Revolution.Point → Obelisk.Substrate.Spin3)
-/
#guard_msgs in
#check Obelisk.Substrate.fromRevolution_continuous

/--
info: 'Obelisk.Substrate.fromRevolution_symm_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.fromRevolution_symm_continuous

/--
info: Obelisk.Substrate.fromRevolution_symm_continuous :
  Continuous (⇑Obelisk.Substrate.fromRevolution.symm : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Revolution.Point)
-/
#guard_msgs in
#check Obelisk.Substrate.fromRevolution_symm_continuous

/--
info: def Obelisk.Substrate.spinCone : Set Obelisk.Substrate.Spin3 :=
{p : Obelisk.Substrate.Spin3 | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2.1 ^ 2 + p.2.2 ^ 2 ≤ (1 - p.1) ^ 2}
-/
#guard_msgs in
#print Obelisk.Substrate.spinCone

/--
info: def Obelisk.Substrate.spinCylinder : Set Obelisk.Substrate.Spin3 :=
{p : Obelisk.Substrate.Spin3 | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1}
-/
#guard_msgs in
#print Obelisk.Substrate.spinCylinder

/--
info: def Obelisk.Substrate.spinHalfBall : Set Obelisk.Substrate.Spin3 :=
{p : Obelisk.Substrate.Spin3 | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1 - p.1 ^ 2}
-/
#guard_msgs in
#print Obelisk.Substrate.spinHalfBall

/--
info: def Obelisk.Substrate.halfBall : Set Obelisk.Substrate.Revolution.Point :=
{p : Obelisk.Substrate.Revolution.Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ^ 2 ≤ 1 - p.2 ^ 2}
-/
#guard_msgs in
#print Obelisk.Substrate.halfBall

/--
info: 'Obelisk.Substrate.spinCone_preimage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spinCone_preimage

/--
info: Obelisk.Substrate.spinCone_preimage :
  Obelisk.Substrate.spinCone =
    (⇑Obelisk.Substrate.fromRevolution.symm : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Revolution.Point) ⁻¹'
      Obelisk.Substrate.Revolution.cone
-/
#guard_msgs in
#check Obelisk.Substrate.spinCone_preimage

/--
info: 'Obelisk.Substrate.spinCylinder_preimage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spinCylinder_preimage

/--
info: Obelisk.Substrate.spinCylinder_preimage :
  Obelisk.Substrate.spinCylinder =
    (⇑Obelisk.Substrate.fromRevolution.symm : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Revolution.Point) ⁻¹'
      Obelisk.Substrate.Revolution.cylinder
-/
#guard_msgs in
#check Obelisk.Substrate.spinCylinder_preimage

/--
info: 'Obelisk.Substrate.spinHalfBall_preimage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spinHalfBall_preimage

/--
info: Obelisk.Substrate.spinHalfBall_preimage :
  Obelisk.Substrate.spinHalfBall =
    (⇑Obelisk.Substrate.fromRevolution.symm : Obelisk.Substrate.Spin3 → Obelisk.Substrate.Revolution.Point) ⁻¹'
      Obelisk.Substrate.halfBall
-/
#guard_msgs in
#check Obelisk.Substrate.spinHalfBall_preimage

/--
info: def Obelisk.Substrate.spinVolume : MeasureTheory.Measure Obelisk.Substrate.Spin3 :=
MeasureTheory.Measure.map
  (⇑Obelisk.Substrate.fromRevolution : Obelisk.Substrate.Revolution.Point → Obelisk.Substrate.Spin3)
  MeasureTheory.volume
-/
#guard_msgs in
#print Obelisk.Substrate.spinVolume

/--
info: 'Obelisk.Substrate.spinCone_volume' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spinCone_volume

/--
info: Obelisk.Substrate.spinCone_volume :
  (Obelisk.Substrate.spinVolume : Set Obelisk.Substrate.Spin3 → ENNReal) Obelisk.Substrate.spinCone =
    ENNReal.ofReal (Real.pi / 3)
-/
#guard_msgs in
#check Obelisk.Substrate.spinCone_volume

/--
info: 'Obelisk.Substrate.spinCylinder_volume' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spinCylinder_volume

/--
info: Obelisk.Substrate.spinCylinder_volume :
  (Obelisk.Substrate.spinVolume : Set Obelisk.Substrate.Spin3 → ENNReal) Obelisk.Substrate.spinCylinder =
    ENNReal.ofReal Real.pi
-/
#guard_msgs in
#check Obelisk.Substrate.spinCylinder_volume

/--
info: 'Obelisk.Substrate.halfBall_volume' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.halfBall_volume

/--
info: Obelisk.Substrate.halfBall_volume :
  (MeasureTheory.volume : Set Obelisk.Substrate.Revolution.Point → ENNReal) Obelisk.Substrate.halfBall =
    ENNReal.ofReal (2 * Real.pi / 3)
-/
#guard_msgs in
#check Obelisk.Substrate.halfBall_volume

/--
info: 'Obelisk.Substrate.spinHalfBall_volume' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spinHalfBall_volume

/--
info: Obelisk.Substrate.spinHalfBall_volume :
  (Obelisk.Substrate.spinVolume : Set Obelisk.Substrate.Spin3 → ENNReal) Obelisk.Substrate.spinHalfBall =
    ENNReal.ofReal (2 * Real.pi / 3)
-/
#guard_msgs in
#check Obelisk.Substrate.spinHalfBall_volume

/--
info: 'Obelisk.Substrate.spin_volume_ratio_1_2_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spin_volume_ratio_1_2_3

/--
info: Obelisk.Substrate.spin_volume_ratio_1_2_3 :
  (Obelisk.Substrate.spinVolume : Set Obelisk.Substrate.Spin3 → ENNReal) Obelisk.Substrate.spinCone =
      ENNReal.ofReal (Real.pi / 3) ∧
    (Obelisk.Substrate.spinVolume : Set Obelisk.Substrate.Spin3 → ENNReal) Obelisk.Substrate.spinHalfBall =
        ENNReal.ofReal (2 * Real.pi / 3) ∧
      (Obelisk.Substrate.spinVolume : Set Obelisk.Substrate.Spin3 → ENNReal) Obelisk.Substrate.spinCylinder =
        ENNReal.ofReal Real.pi
-/
#guard_msgs in
#check Obelisk.Substrate.spin_volume_ratio_1_2_3

/--
info: 'Obelisk.Substrate.spin3_radius_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spin3_radius_eq

/--
info: Obelisk.Substrate.spin3_radius_eq (p : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.radius Obelisk.Substrate.spin3Law p = √(p.2.1 ^ 2 + p.2.2 ^ 2)
-/
#guard_msgs in
#check Obelisk.Substrate.spin3_radius_eq

/--
info: 'Obelisk.Substrate.spin3_metric_self_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spin3_metric_self_eq

/--
info: Obelisk.Substrate.spin3_metric_self_eq (p : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.metric Obelisk.Substrate.spin3Law p p = p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2
-/
#guard_msgs in
#check Obelisk.Substrate.spin3_metric_self_eq

/--
info: 'Obelisk.Substrate.spinCone_eq_coneBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spinCone_eq_coneBall

/--
info: Obelisk.Substrate.spinCone_eq_coneBall :
  Obelisk.Substrate.spinCone =
    {p : Obelisk.Substrate.Spin3 |
      p ∈ Obelisk.Substrate.ConeBall Obelisk.Substrate.spin3Law ∧
        0 ≤ (Obelisk.Substrate.spin3Law.trace : Obelisk.Substrate.Spin3 → ℝ) p}
-/
#guard_msgs in
#check Obelisk.Substrate.spinCone_eq_coneBall

/--
info: 'Obelisk.Substrate.spinHalfBall_eq_metricBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spinHalfBall_eq_metricBall

/--
info: Obelisk.Substrate.spinHalfBall_eq_metricBall :
  Obelisk.Substrate.spinHalfBall =
    {p : Obelisk.Substrate.Spin3 |
      0 ≤ (Obelisk.Substrate.spin3Law.trace : Obelisk.Substrate.Spin3 → ℝ) p ∧
        Obelisk.Substrate.metric Obelisk.Substrate.spin3Law p p ≤ 1}
-/
#guard_msgs in
#check Obelisk.Substrate.spinHalfBall_eq_metricBall

/--
info: 'Obelisk.Substrate.spinCylinder_eq_cylinderBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spinCylinder_eq_cylinderBall

/--
info: Obelisk.Substrate.spinCylinder_eq_cylinderBall :
  Obelisk.Substrate.spinCylinder =
    {p : Obelisk.Substrate.Spin3 |
      p ∈ Obelisk.Substrate.CylinderBall Obelisk.Substrate.spin3Law ∧
        0 ≤ (Obelisk.Substrate.spin3Law.trace : Obelisk.Substrate.Spin3 → ℝ) p}
-/
#guard_msgs in
#check Obelisk.Substrate.spinCylinder_eq_cylinderBall

/--
info: 'Obelisk.Substrate.derived_volume_1_2_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.derived_volume_1_2_3

/--
info: Obelisk.Substrate.derived_volume_1_2_3 :
  (Obelisk.Substrate.spinVolume : Set Obelisk.Substrate.Spin3 → ENNReal)
        {p : Obelisk.Substrate.Spin3 |
          p ∈ Obelisk.Substrate.ConeBall Obelisk.Substrate.spin3Law ∧
            0 ≤ (Obelisk.Substrate.spin3Law.trace : Obelisk.Substrate.Spin3 → ℝ) p} =
      ENNReal.ofReal (Real.pi / 3) ∧
    (Obelisk.Substrate.spinVolume : Set Obelisk.Substrate.Spin3 → ENNReal)
          {p : Obelisk.Substrate.Spin3 |
            0 ≤ (Obelisk.Substrate.spin3Law.trace : Obelisk.Substrate.Spin3 → ℝ) p ∧
              Obelisk.Substrate.metric Obelisk.Substrate.spin3Law p p ≤ 1} =
        ENNReal.ofReal (2 * Real.pi / 3) ∧
      (Obelisk.Substrate.spinVolume : Set Obelisk.Substrate.Spin3 → ENNReal)
          {p : Obelisk.Substrate.Spin3 |
            p ∈ Obelisk.Substrate.CylinderBall Obelisk.Substrate.spin3Law ∧
              0 ≤ (Obelisk.Substrate.spin3Law.trace : Obelisk.Substrate.Spin3 → ℝ) p} =
        ENNReal.ofReal Real.pi
-/
#guard_msgs in
#check Obelisk.Substrate.derived_volume_1_2_3
