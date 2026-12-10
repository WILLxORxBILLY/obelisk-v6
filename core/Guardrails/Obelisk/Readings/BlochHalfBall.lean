import Obelisk.Readings.BlochHalfBall

/-! # Guard entries for `Obelisk.Readings.BlochHalfBall`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/BlochHalfBall.lean` -/

/--
info: def Obelisk.BlochHalfBall.BlochFor : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → α → α → α → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) (nx ny nz : α) =>
  (nz = 1 - p.h ∨ nz = -(1 - p.h)) ∧ nx ^ 2 + ny ^ 2 + nz ^ 2 = p.r ^ 2
-/
#guard_msgs in
#print Obelisk.BlochHalfBall.BlochFor

/--
info: 'Obelisk.BlochHalfBall.transverseSq_eq_departure_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.BlochHalfBall.transverseSq_eq_departure_mul

/--
info: Obelisk.BlochHalfBall.transverseSq_eq_departure_mul {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ)
  (nx ny nz : α) (hb : Obelisk.BlochHalfBall.BlochFor p nx ny nz) :
  nx ^ 2 + ny ^ 2 = Obelisk.departure p * (p.r + (1 - p.h))
-/
#guard_msgs in
#check Obelisk.BlochHalfBall.transverseSq_eq_departure_mul

/--
info: 'Obelisk.BlochHalfBall.setpoints_carry_diagonal_states' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.BlochHalfBall.setpoints_carry_diagonal_states

/--
info: Obelisk.BlochHalfBall.setpoints_carry_diagonal_states {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ)
  (nx ny nz : α) (hb : Obelisk.BlochHalfBall.BlochFor p nx ny nz) :
  Obelisk.BlochHalfBall.BlochFor (Obelisk.radialSetpoint p) 0 0 nz ∧
    Obelisk.BlochHalfBall.BlochFor (Obelisk.verticalSetpoint p) 0 0 p.r
-/
#guard_msgs in
#check Obelisk.BlochHalfBall.setpoints_carry_diagonal_states

/--
info: 'Obelisk.BlochHalfBall.contract_scales_bloch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.BlochHalfBall.contract_scales_bloch

/--
info: Obelisk.BlochHalfBall.contract_scales_bloch {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (p : Obelisk.Pt α Θ)
  (nx ny nz : α) (hb : Obelisk.BlochHalfBall.BlochFor p nx ny nz) :
  Obelisk.BlochHalfBall.BlochFor (Obelisk.contract c p) (c * nx) (c * ny) (c * nz)
-/
#guard_msgs in
#check Obelisk.BlochHalfBall.contract_scales_bloch

/--
info: 'Obelisk.BlochHalfBall.coherence_zero_iff_interface' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.BlochHalfBall.coherence_zero_iff_interface

/--
info: Obelisk.BlochHalfBall.coherence_zero_iff_interface {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) (hp : Obelisk.IsCell p)
  (nx ny nz : α) (hb : Obelisk.BlochHalfBall.BlochFor p nx ny nz) : nx ^ 2 + ny ^ 2 = 0 ↔ Obelisk.OnLateralInterface p
-/
#guard_msgs in
#check Obelisk.BlochHalfBall.coherence_zero_iff_interface

/--
info: 'Obelisk.BlochHalfBall.cell_iff_in_ball_off_equator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.BlochHalfBall.cell_iff_in_ball_off_equator

/--
info: Obelisk.BlochHalfBall.cell_iff_in_ball_off_equator {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) (hr : 0 ≤ p.r)
  (hh : p.h ≤ 1) (nx ny nz : α) (hb : Obelisk.BlochHalfBall.BlochFor p nx ny nz) :
  Obelisk.IsCell p ↔ nz ≠ 0 ∧ nx ^ 2 + ny ^ 2 + nz ^ 2 ≤ 1
-/
#guard_msgs in
#check Obelisk.BlochHalfBall.cell_iff_in_ball_off_equator

/--
info: 'Obelisk.BlochHalfBall.blochFor_sampleCell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.BlochHalfBall.blochFor_sampleCell

/--
info: Obelisk.BlochHalfBall.blochFor_sampleCell :
  Obelisk.BlochHalfBall.BlochFor Obelisk.sampleCell (1 / 2) (1 / 4) (1 / 2) ∧ Obelisk.IsCell Obelisk.sampleCell
-/
#guard_msgs in
#check Obelisk.BlochHalfBall.blochFor_sampleCell
