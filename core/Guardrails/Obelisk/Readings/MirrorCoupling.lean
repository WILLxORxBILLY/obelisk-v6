import Obelisk.Readings.MirrorCoupling

/-! # Guard entries for `Obelisk.Readings.MirrorCoupling`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/MirrorCoupling.lean` -/

/--
info: 'Obelisk.MirrorCoupling.defect_coeff_X' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.MirrorCoupling.defect_coeff_X

/--
info: Obelisk.MirrorCoupling.defect_coeff_X (a m : Rat) :
  (a - 1 / 2) * (a - 3 / 2) + (a - 1 / 2) - m * m = a * (a - 1) + (1 / 4 - m * m)
-/
#guard_msgs in
#check Obelisk.MirrorCoupling.defect_coeff_X

/--
info: 'Obelisk.MirrorCoupling.defect_coeff_Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.MirrorCoupling.defect_coeff_Y

/--
info: Obelisk.MirrorCoupling.defect_coeff_Y (b m : Rat) :
  (b + 1 / 2) * (b - 1 / 2) = b * (b - 1) + b - m * m - (1 / 4 - m * m)
-/
#guard_msgs in
#check Obelisk.MirrorCoupling.defect_coeff_Y

/--
info: 'Obelisk.MirrorCoupling.angular_factor_ne_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.MirrorCoupling.angular_factor_ne_zero

/--
info: Obelisk.MirrorCoupling.angular_factor_ne_zero (m : Int) : 4 * (m * m) ≠ 1
-/
#guard_msgs in
#check Obelisk.MirrorCoupling.angular_factor_ne_zero

/--
info: def Obelisk.MirrorCoupling.tau : Rat → Rat × Rat × Rat × Rat → Rat × Rat × Rat × Rat :=
fun (ρ : Rat) (c : Rat × Rat × Rat × Rat) =>
  match c with
  | (gI, nI, gE, nE) => (gE, nE - gE / ρ, gI, nI + gI / ρ)
-/
#guard_msgs in
#print Obelisk.MirrorCoupling.tau

/--
info: 'Obelisk.MirrorCoupling.tau_involutive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.MirrorCoupling.tau_involutive

/--
info: Obelisk.MirrorCoupling.tau_involutive (ρ : Rat) (c : Rat × Rat × Rat × Rat) :
  Obelisk.MirrorCoupling.tau ρ (Obelisk.MirrorCoupling.tau ρ c) = c
-/
#guard_msgs in
#check Obelisk.MirrorCoupling.tau_involutive

/--
info: def Obelisk.MirrorCoupling.shear : Rat → Rat × Rat × Rat × Rat → Rat × Rat × Rat × Rat :=
fun (ρ : Rat) (c : Rat × Rat × Rat × Rat) =>
  match c with
  | (gI, nI, gE, nE) => (gI, nI + gI / (2 * ρ), gE, nE - gE / (2 * ρ))
-/
#guard_msgs in
#print Obelisk.MirrorCoupling.shear

/--
info: def Obelisk.MirrorCoupling.swap : Rat × Rat × Rat × Rat → Rat × Rat × Rat × Rat :=
fun (c : Rat × Rat × Rat × Rat) =>
  match c with
  | (gI, nI, gE, nE) => (gE, nE, gI, nI)
-/
#guard_msgs in
#print Obelisk.MirrorCoupling.swap

/--
info: 'Obelisk.MirrorCoupling.tau_is_swap_after_shear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.MirrorCoupling.tau_is_swap_after_shear

/--
info: Obelisk.MirrorCoupling.tau_is_swap_after_shear (ρ : Rat) (hρ : ρ ≠ 0) (c : Rat × Rat × Rat × Rat) :
  Obelisk.MirrorCoupling.shear ρ (Obelisk.MirrorCoupling.tau ρ c) =
    Obelisk.MirrorCoupling.swap (Obelisk.MirrorCoupling.shear ρ c)
-/
#guard_msgs in
#check Obelisk.MirrorCoupling.tau_is_swap_after_shear

/--
info: def Obelisk.MirrorCoupling.IsDelta : Rat → Rat × Rat × Rat × Rat → Prop :=
fun (σ : Rat) (c : Rat × Rat × Rat × Rat) => c.fst = c.snd.snd.fst ∧ c.snd.fst + c.snd.snd.snd = σ * c.fst
-/
#guard_msgs in
#print Obelisk.MirrorCoupling.IsDelta

/--
info: 'Obelisk.MirrorCoupling.delta_tau_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.MirrorCoupling.delta_tau_invariant

/--
info: Obelisk.MirrorCoupling.delta_tau_invariant (ρ σ : Rat) (c : Rat × Rat × Rat × Rat)
  (h : Obelisk.MirrorCoupling.IsDelta σ c) : Obelisk.MirrorCoupling.IsDelta σ (Obelisk.MirrorCoupling.tau ρ c)
-/
#guard_msgs in
#check Obelisk.MirrorCoupling.delta_tau_invariant

/--
info: 'Obelisk.MirrorCoupling.sealed_neumann_not_tau_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.MirrorCoupling.sealed_neumann_not_tau_invariant

/--
info: Obelisk.MirrorCoupling.sealed_neumann_not_tau_invariant (ρ : Rat) (hρ : ρ ≠ 0) :
  ¬(Obelisk.MirrorCoupling.tau ρ (1, 0, 1, 0)).snd.fst = 0
-/
#guard_msgs in
#check Obelisk.MirrorCoupling.sealed_neumann_not_tau_invariant

/--
info: def Obelisk.MirrorCoupling.IsDeltaPrime : Rat → Rat × Rat × Rat × Rat → Prop :=
fun (β : Rat) (c : Rat × Rat × Rat × Rat) => c.snd.fst + c.snd.snd.snd = 0 ∧ c.fst - c.snd.snd.fst = β * c.snd.fst
-/
#guard_msgs in
#print Obelisk.MirrorCoupling.IsDeltaPrime

/--
info: 'Obelisk.MirrorCoupling.deltaPrime_not_tau_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.MirrorCoupling.deltaPrime_not_tau_invariant

/--
info: Obelisk.MirrorCoupling.deltaPrime_not_tau_invariant (ρ β : Rat) (hρ : ρ ≠ 0) (hβ : β ≠ 0) :
  Obelisk.MirrorCoupling.IsDeltaPrime β (β, 1, 0, -1) ∧
    ¬Obelisk.MirrorCoupling.IsDeltaPrime β (Obelisk.MirrorCoupling.tau ρ (β, 1, 0, -1))
-/
#guard_msgs in
#check Obelisk.MirrorCoupling.deltaPrime_not_tau_invariant
