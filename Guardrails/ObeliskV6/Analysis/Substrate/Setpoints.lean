import ObeliskV6.Analysis.Substrate.Setpoints

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.Setpoints`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.Setpoints — `ObeliskV6/Analysis/Substrate/Setpoints.lean` -/

/--
info: def Obelisk.Substrate.Exterior.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → E → Prop :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) (x : E) =>
  ∃ (u : E) (lp : ℝ) (lm : ℝ),
    (J.trace : E → ℝ) u = 0 ∧
      Obelisk.Substrate.form J u u = 1 ∧
        0 < lp ∧
          lm < 0 ∧
            x = lp • Obelisk.Substrate.spectralIdempotent J u 1 + lm • Obelisk.Substrate.spectralIdempotent J u (-1)
-/
#guard_msgs in
#print Obelisk.Substrate.Exterior

/--
info: def Obelisk.Substrate.traceSetpoint.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → E → ℝ → ℝ → E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (lp lm : ℝ) =>
  (lp + lm) • Obelisk.Substrate.spectralIdempotent J u 1
-/
#guard_msgs in
#print Obelisk.Substrate.traceSetpoint

/--
info: def Obelisk.Substrate.splitSetpoint.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → E → ℝ → ℝ → E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (lp lm : ℝ) =>
  (lp - lm) • Obelisk.Substrate.spectralIdempotent J u 1
-/
#guard_msgs in
#print Obelisk.Substrate.splitSetpoint

/--
info: def Obelisk.Substrate.traceArm.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → E → ℝ → ℝ → E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (lp lm : ℝ) =>
  lm • (Obelisk.Substrate.spectralIdempotent J u (-1) - Obelisk.Substrate.spectralIdempotent J u 1)
-/
#guard_msgs in
#print Obelisk.Substrate.traceArm

/--
info: def Obelisk.Substrate.splitArm.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → E → ℝ → E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (lm : ℝ) => lm • J.e
-/
#guard_msgs in
#print Obelisk.Substrate.splitArm

/--
info: 'Obelisk.Substrate.trace_arm_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.trace_arm_decomposition

/--
info: Obelisk.Substrate.trace_arm_decomposition.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (lp lm : ℝ) :
  lp • Obelisk.Substrate.spectralIdempotent J u 1 + lm • Obelisk.Substrate.spectralIdempotent J u (-1) =
    Obelisk.Substrate.traceSetpoint J u lp lm + Obelisk.Substrate.traceArm J u lp lm
-/
#guard_msgs in
#check Obelisk.Substrate.trace_arm_decomposition

/--
info: 'Obelisk.Substrate.split_arm_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.split_arm_decomposition

/--
info: Obelisk.Substrate.split_arm_decomposition.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (lp lm : ℝ) :
  lp • Obelisk.Substrate.spectralIdempotent J u 1 + lm • Obelisk.Substrate.spectralIdempotent J u (-1) =
    Obelisk.Substrate.splitSetpoint J u lp lm + Obelisk.Substrate.splitArm J u lm
-/
#guard_msgs in
#check Obelisk.Substrate.split_arm_decomposition

/--
info: 'Obelisk.Substrate.traceArm_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.traceArm_horizontal

/--
info: Obelisk.Substrate.traceArm_horizontal.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (hu : (J.trace : E → ℝ) u = 0) (lp lm : ℝ) :
  Obelisk.Substrate.horizontal J (Obelisk.Substrate.traceArm J u lp lm) = -lm • u
-/
#guard_msgs in
#check Obelisk.Substrate.traceArm_horizontal

/--
info: 'Obelisk.Substrate.spectral_difference_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spectral_difference_horizontal

/--
info: Obelisk.Substrate.spectral_difference_horizontal.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (hu : (J.trace : E → ℝ) u = 0) :
  Obelisk.Substrate.horizontal J
      (Obelisk.Substrate.spectralIdempotent J u (-1) - Obelisk.Substrate.spectralIdempotent J u 1) =
    -u
-/
#guard_msgs in
#check Obelisk.Substrate.spectral_difference_horizontal

/--
info: 'Obelisk.Substrate.traceArm_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.traceArm_trace

/--
info: Obelisk.Substrate.traceArm_trace.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (hu : (J.trace : E → ℝ) u = 0) (lp lm : ℝ) :
  (J.trace : E → ℝ) (Obelisk.Substrate.traceArm J u lp lm) = 0
-/
#guard_msgs in
#check Obelisk.Substrate.traceArm_trace

/--
info: 'Obelisk.Substrate.traceArm_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.traceArm_form

/--
info: Obelisk.Substrate.traceArm_form.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (hu : (J.trace : E → ℝ) u = 0) (hn : Obelisk.Substrate.form J u u = 1)
  (lp lm : ℝ) :
  Obelisk.Substrate.form J (Obelisk.Substrate.horizontal J (Obelisk.Substrate.traceArm J u lp lm))
      (Obelisk.Substrate.horizontal J (Obelisk.Substrate.traceArm J u lp lm)) =
    lm ^ 2
-/
#guard_msgs in
#check Obelisk.Substrate.traceArm_form

/--
info: 'Obelisk.Substrate.setpoint_arm_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.setpoint_arm_norm_sq

/--
info: Obelisk.Substrate.setpoint_arm_norm_sq.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (hu : (J.trace : E → ℝ) u = 0) (hn : Obelisk.Substrate.form J u u = 1)
  (lp lm : ℝ) :
  Obelisk.Substrate.leftTraceForm J (Obelisk.Substrate.traceArm J u lp lm) (Obelisk.Substrate.traceArm J u lp lm) =
    Obelisk.Substrate.leftTraceForm J (Obelisk.Substrate.splitArm J u lm) (Obelisk.Substrate.splitArm J u lm)
-/
#guard_msgs in
#check Obelisk.Substrate.setpoint_arm_norm_sq

/--
info: 'Obelisk.Substrate.setpoint_arm_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.setpoint_arm_orthogonal

/--
info: Obelisk.Substrate.setpoint_arm_orthogonal.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (hu : (J.trace : E → ℝ) u = 0) (hn : Obelisk.Substrate.form J u u = 1)
  (lp lm : ℝ) :
  Obelisk.Substrate.leftTraceForm J (Obelisk.Substrate.traceArm J u lp lm) (Obelisk.Substrate.splitArm J u lm) = 0
-/
#guard_msgs in
#check Obelisk.Substrate.setpoint_arm_orthogonal
