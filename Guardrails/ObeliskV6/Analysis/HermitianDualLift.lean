import ObeliskV6.Analysis.HermitianDualLift

/-! # Guard entries for `ObeliskV6.Analysis.HermitianDualLift`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.HermitianDualLift — `ObeliskV6/Analysis/HermitianDualLift.lean` -/

/--
info: @[reducible] def ObeliskV6.Analysis.HermitianDualLift.Mat : Type :=
Matrix (Fin 2) (Fin 2) ℂ
-/
#guard_msgs in
#print ObeliskV6.Analysis.HermitianDualLift.Mat

/--
info: def ObeliskV6.Analysis.HermitianDualLift.C : ObeliskV6.Analysis.HermitianDualLift.Mat →
  ObeliskV6.Analysis.HermitianDualLift.Mat :=
fun (U : ObeliskV6.Analysis.HermitianDualLift.Mat) => (Matrix.det U)⁻¹ • U
-/
#guard_msgs in
#print ObeliskV6.Analysis.HermitianDualLift.C

/--
info: 'ObeliskV6.Analysis.HermitianDualLift.det_C' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianDualLift.det_C

/--
info: ObeliskV6.Analysis.HermitianDualLift.det_C (U : ObeliskV6.Analysis.HermitianDualLift.Mat) :
  Matrix.det (ObeliskV6.Analysis.HermitianDualLift.C U) = (Matrix.det U)⁻¹
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianDualLift.det_C

/--
info: 'ObeliskV6.Analysis.HermitianDualLift.involution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianDualLift.involution

/--
info: ObeliskV6.Analysis.HermitianDualLift.involution (U : ObeliskV6.Analysis.HermitianDualLift.Mat) (h : Matrix.det U ≠ 0) :
  ObeliskV6.Analysis.HermitianDualLift.C (ObeliskV6.Analysis.HermitianDualLift.C U) = U
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianDualLift.involution

/--
info: 'ObeliskV6.Analysis.HermitianDualLift.multiplicative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianDualLift.multiplicative

/--
info: ObeliskV6.Analysis.HermitianDualLift.multiplicative (U V : ObeliskV6.Analysis.HermitianDualLift.Mat) :
  ObeliskV6.Analysis.HermitianDualLift.C (U * V) =
    ObeliskV6.Analysis.HermitianDualLift.C U * ObeliskV6.Analysis.HermitianDualLift.C V
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianDualLift.multiplicative

/--
info: 'ObeliskV6.Analysis.HermitianDualLift.fixed_of_det_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianDualLift.fixed_of_det_one

/--
info: ObeliskV6.Analysis.HermitianDualLift.fixed_of_det_one (U : ObeliskV6.Analysis.HermitianDualLift.Mat)
  (h : Matrix.det U = 1) : ObeliskV6.Analysis.HermitianDualLift.C U = U
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianDualLift.fixed_of_det_one

/--
info: 'ObeliskV6.Analysis.HermitianDualLift.same_action' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianDualLift.same_action

/--
info: ObeliskV6.Analysis.HermitianDualLift.same_action (U H : ObeliskV6.Analysis.HermitianDualLift.Mat)
  (h : ‖Matrix.det U‖ = 1) :
  ObeliskV6.Analysis.HermitianDualLift.C U * H * Matrix.conjTranspose (ObeliskV6.Analysis.HermitianDualLift.C U) =
    U * H * Matrix.conjTranspose U
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianDualLift.same_action

/--
info: def ObeliskV6.Analysis.HermitianDualLift.pair : ObeliskV6.Analysis.HermitianDualLift.Mat :=
!![0, 1; -1, 0]
-/
#guard_msgs in
#print ObeliskV6.Analysis.HermitianDualLift.pair

/--
info: 'ObeliskV6.Analysis.HermitianDualLift.pair_action' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianDualLift.pair_action

/--
info: ObeliskV6.Analysis.HermitianDualLift.pair_action (U : ObeliskV6.Analysis.HermitianDualLift.Mat) :
  U * ObeliskV6.Analysis.HermitianDualLift.pair * Matrix.transpose U =
    Matrix.det U • ObeliskV6.Analysis.HermitianDualLift.pair
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianDualLift.pair_action

/--
info: 'ObeliskV6.Analysis.HermitianDualLift.dual_pair_action' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianDualLift.dual_pair_action

/--
info: ObeliskV6.Analysis.HermitianDualLift.dual_pair_action (U : ObeliskV6.Analysis.HermitianDualLift.Mat) :
  ObeliskV6.Analysis.HermitianDualLift.C U * ObeliskV6.Analysis.HermitianDualLift.pair *
      Matrix.transpose (ObeliskV6.Analysis.HermitianDualLift.C U) =
    (Matrix.det U)⁻¹ • ObeliskV6.Analysis.HermitianDualLift.pair
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianDualLift.dual_pair_action

/--
info: 'ObeliskV6.Analysis.HermitianDualLift.act_C' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianDualLift.act_C

/--
info: ObeliskV6.Analysis.HermitianDualLift.act_C (U : ObeliskV6.Analysis.HermitianDualLift.Mat)
  (Q : ObeliskV6.Analysis.HermitianHilbert.HForm) (h : ‖Matrix.det U‖ = 1) :
  ObeliskV6.Analysis.HermitianHilbert.HForm.act (ObeliskV6.Analysis.HermitianDualLift.C U) Q =
    ObeliskV6.Analysis.HermitianHilbert.HForm.act U Q
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianDualLift.act_C

/--
info: 'ObeliskV6.Analysis.HermitianDualLift.act_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianDualLift.act_det

/--
info: ObeliskV6.Analysis.HermitianDualLift.act_det (U : ObeliskV6.Analysis.HermitianDualLift.Mat)
  (Q : ObeliskV6.Analysis.HermitianHilbert.HForm) (h : ‖Matrix.det U‖ = 1) :
  (ObeliskV6.Analysis.HermitianHilbert.HForm.act U Q).det = Q.det
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianDualLift.act_det

/--
info: 'ObeliskV6.Analysis.HermitianDualLift.invariant_pair_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianDualLift.invariant_pair_iff

/--
info: ObeliskV6.Analysis.HermitianDualLift.invariant_pair_iff (P : ObeliskV6.Analysis.HermitianDualLift.Mat) :
  (∀ (U : ObeliskV6.Analysis.HermitianDualLift.Mat), Matrix.det U = 1 → U * P * Matrix.transpose U = P) ↔
    ∃ (z : ℂ), P = z • ObeliskV6.Analysis.HermitianDualLift.pair
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianDualLift.invariant_pair_iff

/--
info: 'ObeliskV6.Analysis.HermitianDualLift.kernel_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.HermitianDualLift.kernel_iff

/--
info: ObeliskV6.Analysis.HermitianDualLift.kernel_iff (U : ObeliskV6.Analysis.HermitianDualLift.Mat) :
  (∀ (Q : ObeliskV6.Analysis.HermitianHilbert.HForm), ObeliskV6.Analysis.HermitianHilbert.HForm.act U Q = Q) ↔
    ∃ (z : ℂ), ‖z‖ = 1 ∧ U = z • 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.HermitianDualLift.kernel_iff
