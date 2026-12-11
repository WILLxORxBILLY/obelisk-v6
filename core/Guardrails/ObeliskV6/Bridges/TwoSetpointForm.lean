import ObeliskV6.Bridges.TwoSetpointForm

/-! # Guard entries for `ObeliskV6.Bridges.TwoSetpointForm`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.TwoSetpointForm — `core/ObeliskV6/Bridges/TwoSetpointForm.lean` -/

/--
info: 'ObeliskV6.Bridges.TwoSetpointForm.radialAdmissible_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwoSetpointForm.radialAdmissible_iff

/--
info: ObeliskV6.Bridges.TwoSetpointForm.radialAdmissible_iff {Θ : Type} (p : Obelisk.Pt Rat Θ) :
  Obelisk.InCone (Obelisk.radialSetpoint p) ↔ 0 ≤ p.h ∧ p.h ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwoSetpointForm.radialAdmissible_iff

/--
info: 'ObeliskV6.Bridges.TwoSetpointForm.radialAdmissible_trace_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwoSetpointForm.radialAdmissible_trace_iff

/--
info: ObeliskV6.Bridges.TwoSetpointForm.radialAdmissible_trace_iff {Θ : Type} (p : Obelisk.Pt Rat Θ) (x z : Rat) :
  Obelisk.InCone (Obelisk.radialSetpoint p) ↔
    0 ≤ (ObeliskV6.Bridges.FormBoundary.remainderAt p x z).t ∧
      (ObeliskV6.Bridges.FormBoundary.remainderAt p x z).t ≤ 1 / 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwoSetpointForm.radialAdmissible_trace_iff

/--
info: 'ObeliskV6.Bridges.TwoSetpointForm.verticalAdmissible_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwoSetpointForm.verticalAdmissible_iff

/--
info: ObeliskV6.Bridges.TwoSetpointForm.verticalAdmissible_iff {Θ : Type} (p : Obelisk.Pt Rat Θ) (x z : Rat)
  (hv : ObeliskV6.Bridges.FormBoundary.Reads p x z) :
  Obelisk.InCone (Obelisk.verticalSetpoint p) ↔ ObeliskV6.Bridges.FormBoundary.StateOK x z
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwoSetpointForm.verticalAdmissible_iff

/--
info: 'ObeliskV6.Bridges.TwoSetpointForm.twoSetpointAdmissible_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwoSetpointForm.twoSetpointAdmissible_iff

/--
info: ObeliskV6.Bridges.TwoSetpointForm.twoSetpointAdmissible_iff {Θ : Type} (p : Obelisk.Pt Rat Θ) (x z : Rat)
  (hv : ObeliskV6.Bridges.FormBoundary.Reads p x z) :
  Obelisk.TwoSetpointAdmissible p ↔ 0 ≤ p.h ∧ p.h ≤ 1 ∧ ObeliskV6.Bridges.FormBoundary.StateOK x z
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwoSetpointForm.twoSetpointAdmissible_iff

/--
info: 'ObeliskV6.Bridges.TwoSetpointForm.vertical_setpoint_det_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwoSetpointForm.vertical_setpoint_det_zero

/--
info: ObeliskV6.Bridges.TwoSetpointForm.vertical_setpoint_det_zero {Θ : Type} (p : Obelisk.Pt Rat Θ) (x z : Rat)
  (hv : ObeliskV6.Bridges.FormBoundary.Reads p x z) :
  (ObeliskV6.Bridges.FormBoundary.remainderAt (Obelisk.verticalSetpoint p) x z).det = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwoSetpointForm.vertical_setpoint_det_zero

/--
info: def ObeliskV6.Bridges.TwoSetpointForm.HasLagrangianLine : ObeliskV6.Forms.BinaryForm.Form → Prop :=
fun (Q : ObeliskV6.Forms.BinaryForm.Form) =>
  ∃ (u : Rat), ∃ (v : Rat), (u ≠ 0 ∨ v ≠ 0) ∧ ObeliskV6.Forms.LagrangianPorts.Lagrangian (Q.t + Q.z) Q.x (Q.t - Q.z) u v
-/
#guard_msgs in
#print ObeliskV6.Bridges.TwoSetpointForm.HasLagrangianLine

/--
info: 'ObeliskV6.Bridges.TwoSetpointForm.not_hasLagrangianLine_of_det_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwoSetpointForm.not_hasLagrangianLine_of_det_pos

/--
info: ObeliskV6.Bridges.TwoSetpointForm.not_hasLagrangianLine_of_det_pos (Q : ObeliskV6.Forms.BinaryForm.Form)
  (hdet : 0 < Q.det) : ¬ObeliskV6.Bridges.TwoSetpointForm.HasLagrangianLine Q
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwoSetpointForm.not_hasLagrangianLine_of_det_pos

/--
info: 'ObeliskV6.Bridges.TwoSetpointForm.admissible_not_lagrangian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwoSetpointForm.admissible_not_lagrangian

/--
info: ObeliskV6.Bridges.TwoSetpointForm.admissible_not_lagrangian :
  ObeliskV6.Bridges.FormBoundary.Reads Obelisk.sampleInteriorPt (1 / 2) 0 ∧
    Obelisk.TwoSetpointAdmissible Obelisk.sampleInteriorPt ∧
      ¬ObeliskV6.Bridges.TwoSetpointForm.HasLagrangianLine
          (ObeliskV6.Bridges.FormBoundary.remainderAt Obelisk.sampleInteriorPt (1 / 2) 0)
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwoSetpointForm.admissible_not_lagrangian

/--
info: def ObeliskV6.Bridges.TwoSetpointForm.farPt : Obelisk.Pt Rat Unit :=
{ r := 5 / 4, θ := (), h := 1 / 4 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.TwoSetpointForm.farPt

/--
info: 'ObeliskV6.Bridges.TwoSetpointForm.lagrangian_not_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TwoSetpointForm.lagrangian_not_admissible

/--
info: ObeliskV6.Bridges.TwoSetpointForm.lagrangian_not_admissible :
  ObeliskV6.Bridges.FormBoundary.Reads ObeliskV6.Bridges.TwoSetpointForm.farPt (5 / 4) 0 ∧
    ObeliskV6.Bridges.TwoSetpointForm.HasLagrangianLine
        (ObeliskV6.Bridges.FormBoundary.remainderAt ObeliskV6.Bridges.TwoSetpointForm.farPt (5 / 4) 0) ∧
      ¬Obelisk.TwoSetpointAdmissible ObeliskV6.Bridges.TwoSetpointForm.farPt
-/
#guard_msgs in
#check ObeliskV6.Bridges.TwoSetpointForm.lagrangian_not_admissible
