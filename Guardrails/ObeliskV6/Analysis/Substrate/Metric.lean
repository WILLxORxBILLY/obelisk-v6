import ObeliskV6.Analysis.Substrate.Metric

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.Metric`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.Metric — `ObeliskV6/Analysis/Substrate/Metric.lean` -/

/--
info: def Obelisk.Substrate.horizontal.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → E → E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) (x : E) =>
  x - (J.trace : E → ℝ) x • J.e
-/
#guard_msgs in
#print Obelisk.Substrate.horizontal

/--
info: 'Obelisk.Substrate.trace_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.trace_horizontal

/--
info: Obelisk.Substrate.trace_horizontal.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x : E) : (J.trace : E → ℝ) (Obelisk.Substrate.horizontal J x) = 0
-/
#guard_msgs in
#check Obelisk.Substrate.trace_horizontal

/--
info: 'Obelisk.Substrate.horizontal_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.horizontal_add

/--
info: Obelisk.Substrate.horizontal_add.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x y : E) :
  Obelisk.Substrate.horizontal J (x + y) = Obelisk.Substrate.horizontal J x + Obelisk.Substrate.horizontal J y
-/
#guard_msgs in
#check Obelisk.Substrate.horizontal_add

/--
info: 'Obelisk.Substrate.horizontal_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.horizontal_sub

/--
info: Obelisk.Substrate.horizontal_sub.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x y : E) :
  Obelisk.Substrate.horizontal J (x - y) = Obelisk.Substrate.horizontal J x - Obelisk.Substrate.horizontal J y
-/
#guard_msgs in
#check Obelisk.Substrate.horizontal_sub

/--
info: 'Obelisk.Substrate.horizontal_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.horizontal_smul

/--
info: Obelisk.Substrate.horizontal_smul.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (c : ℝ) (x : E) :
  Obelisk.Substrate.horizontal J (c • x) = c • Obelisk.Substrate.horizontal J x
-/
#guard_msgs in
#check Obelisk.Substrate.horizontal_smul

/--
info: 'Obelisk.Substrate.horizontal_e' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.horizontal_e

/--
info: Obelisk.Substrate.horizontal_e.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) : Obelisk.Substrate.horizontal J J.e = 0
-/
#guard_msgs in
#check Obelisk.Substrate.horizontal_e

/--
info: 'Obelisk.Substrate.horizontal_of_trace_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.horizontal_of_trace_zero

/--
info: Obelisk.Substrate.horizontal_of_trace_zero.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) {u : E} (hu : (J.trace : E → ℝ) u = 0) : Obelisk.Substrate.horizontal J u = u
-/
#guard_msgs in
#check Obelisk.Substrate.horizontal_of_trace_zero

/--
info: 'Obelisk.Substrate.horizontal_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.horizontal_horizontal

/--
info: Obelisk.Substrate.horizontal_horizontal.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x : E) :
  Obelisk.Substrate.horizontal J (Obelisk.Substrate.horizontal J x) = Obelisk.Substrate.horizontal J x
-/
#guard_msgs in
#check Obelisk.Substrate.horizontal_horizontal

/--
info: def Obelisk.Substrate.metric.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → E → E → ℝ :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) (x y : E) =>
  (J.trace : E → ℝ) x * (J.trace : E → ℝ) y +
    Obelisk.Substrate.form J (Obelisk.Substrate.horizontal J x) (Obelisk.Substrate.horizontal J y)
-/
#guard_msgs in
#print Obelisk.Substrate.metric

/--
info: 'Obelisk.Substrate.metric_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.metric_comm

/--
info: Obelisk.Substrate.metric_comm.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  (x y : E) : Obelisk.Substrate.metric J x y = Obelisk.Substrate.metric J y x
-/
#guard_msgs in
#check Obelisk.Substrate.metric_comm

/--
info: 'Obelisk.Substrate.metric_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.metric_add_left

/--
info: Obelisk.Substrate.metric_add_left.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x y z : E) :
  Obelisk.Substrate.metric J (x + y) z = Obelisk.Substrate.metric J x z + Obelisk.Substrate.metric J y z
-/
#guard_msgs in
#check Obelisk.Substrate.metric_add_left

/--
info: 'Obelisk.Substrate.metric_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.metric_smul_left

/--
info: Obelisk.Substrate.metric_smul_left.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (c : ℝ) (x y : E) :
  Obelisk.Substrate.metric J (c • x) y = c * Obelisk.Substrate.metric J x y
-/
#guard_msgs in
#check Obelisk.Substrate.metric_smul_left

/--
info: 'Obelisk.Substrate.metric_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.metric_add_right

/--
info: Obelisk.Substrate.metric_add_right.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x y z : E) :
  Obelisk.Substrate.metric J x (y + z) = Obelisk.Substrate.metric J x y + Obelisk.Substrate.metric J x z
-/
#guard_msgs in
#check Obelisk.Substrate.metric_add_right

/--
info: 'Obelisk.Substrate.metric_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.metric_smul_right

/--
info: Obelisk.Substrate.metric_smul_right.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (c : ℝ) (x y : E) :
  Obelisk.Substrate.metric J x (c • y) = c * Obelisk.Substrate.metric J x y
-/
#guard_msgs in
#check Obelisk.Substrate.metric_smul_right

/--
info: 'Obelisk.Substrate.metric_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.metric_self

/--
info: Obelisk.Substrate.metric_self.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  (x : E) :
  Obelisk.Substrate.metric J x x =
    (J.trace : E → ℝ) x ^ 2 +
      Obelisk.Substrate.form J (Obelisk.Substrate.horizontal J x) (Obelisk.Substrate.horizontal J x)
-/
#guard_msgs in
#check Obelisk.Substrate.metric_self

/--
info: 'Obelisk.Substrate.metric_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.metric_nonneg

/--
info: Obelisk.Substrate.metric_nonneg.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (h : Obelisk.Substrate.FormallyReal J) (x : E) :
  0 ≤ Obelisk.Substrate.metric J x x
-/
#guard_msgs in
#check Obelisk.Substrate.metric_nonneg

/--
info: 'Obelisk.Substrate.metric_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.metric_eq_zero_iff

/--
info: Obelisk.Substrate.metric_eq_zero_iff.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (h : Obelisk.Substrate.FormallyReal J) (x : E) :
  Obelisk.Substrate.metric J x x = 0 ↔ x = 0
-/
#guard_msgs in
#check Obelisk.Substrate.metric_eq_zero_iff

/--
info: @[instance_reducible] def Obelisk.Substrate.metricCore.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      (J : Obelisk.Substrate.QuadraticLaw E) → Obelisk.Substrate.FormallyReal J → InnerProductSpace.Core ℝ E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
    (h : Obelisk.Substrate.FormallyReal J) =>
  { inner := fun (x y : E) => Obelisk.Substrate.metric J x y, conj_inner_symm := ⋯, re_inner_nonneg := ⋯, add_left := ⋯,
    smul_left := ⋯, definite := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.metricCore

/--
info: 'Obelisk.Substrate.metricCore_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.metricCore_inner

/--
info: Obelisk.Substrate.metricCore_inner.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (h : Obelisk.Substrate.FormallyReal J) (x y : E) :
  inner ℝ x y = Obelisk.Substrate.metric J x y
-/
#guard_msgs in
#check Obelisk.Substrate.metricCore_inner

/--
info: def Obelisk.Substrate.leftTraceForm.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → E → E → ℝ :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) (x y : E) =>
  3 *
    ((J.trace : E → ℝ) x * (J.trace : E → ℝ) y +
      Obelisk.Substrate.form J (Obelisk.Substrate.horizontal J x) (Obelisk.Substrate.horizontal J y))
-/
#guard_msgs in
#print Obelisk.Substrate.leftTraceForm

/--
info: 'Obelisk.Substrate.leftTraceForm_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.leftTraceForm_self

/--
info: Obelisk.Substrate.leftTraceForm_self.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (x : E) :
  Obelisk.Substrate.leftTraceForm J x x =
    3 *
      ((J.trace : E → ℝ) x ^ 2 +
        Obelisk.Substrate.form J (Obelisk.Substrate.horizontal J x) (Obelisk.Substrate.horizontal J x))
-/
#guard_msgs in
#check Obelisk.Substrate.leftTraceForm_self
