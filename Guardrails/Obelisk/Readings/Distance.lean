import Obelisk.Readings.Distance

/-! # Guard entries for `Obelisk.Readings.Distance`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Reading: Euclidean distance in a meridian (adds a squared distance) — `Obelisk/Readings/Distance.lean` -/

/--
info: def Obelisk.sqDistApex : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → α :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) => p.r ^ 2 + (1 - p.h) ^ 2
-/
#guard_msgs in
#print Obelisk.sqDistApex

/--
info: 'Obelisk.arms_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.arms_orthogonal

/--
info: Obelisk.arms_orthogonal {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  (p.r - (Obelisk.radialSetpoint p).r) * (p.r - (Obelisk.verticalSetpoint p).r) +
      (p.h - (Obelisk.radialSetpoint p).h) * (p.h - (Obelisk.verticalSetpoint p).h) =
    0
-/
#guard_msgs in
#check Obelisk.arms_orthogonal

/--
info: 'Obelisk.swap_meridional_isometry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.swap_meridional_isometry

/--
info: Obelisk.swap_meridional_isometry {α Θ : Type} [Lean.Grind.CommRing α] (p q : Obelisk.Pt α Θ) :
  ((Obelisk.swap p).r - (Obelisk.swap q).r) ^ 2 + ((Obelisk.swap p).h - (Obelisk.swap q).h) ^ 2 =
    (p.r - q.r) ^ 2 + (p.h - q.h) ^ 2
-/
#guard_msgs in
#check Obelisk.swap_meridional_isometry

/--
info: 'Obelisk.axle_perp_interface' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.axle_perp_interface

/--
info: Obelisk.axle_perp_interface {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  (p.r - (Obelisk.swap p).r) * ((Obelisk.verticalSetpoint p).r - (Obelisk.radialSetpoint p).r) +
      (p.h - (Obelisk.swap p).h) * ((Obelisk.verticalSetpoint p).h - (Obelisk.radialSetpoint p).h) =
    0
-/
#guard_msgs in
#check Obelisk.axle_perp_interface

/--
info: 'Obelisk.sqDistApex_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.sqDistApex_swap

/--
info: Obelisk.sqDistApex_swap {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.sqDistApex (Obelisk.swap p) = Obelisk.sqDistApex p
-/
#guard_msgs in
#check Obelisk.sqDistApex_swap

/--
info: 'Obelisk.sqDistApex_setpoints' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.sqDistApex_setpoints

/--
info: Obelisk.sqDistApex_setpoints {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.sqDistApex (Obelisk.radialSetpoint p) = 2 * (1 - p.h) ^ 2 ∧
    Obelisk.sqDistApex (Obelisk.verticalSetpoint p) = 2 * p.r ^ 2
-/
#guard_msgs in
#check Obelisk.sqDistApex_setpoints

/--
info: 'Obelisk.sqDistApex_setpoint_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.sqDistApex_setpoint_diff

/--
info: Obelisk.sqDistApex_setpoint_diff {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.sqDistApex (Obelisk.verticalSetpoint p) - Obelisk.sqDistApex (Obelisk.radialSetpoint p) =
    2 * Obelisk.departure p * (p.r + 1 - p.h)
-/
#guard_msgs in
#check Obelisk.sqDistApex_setpoint_diff

/--
info: 'Obelisk.sqDistApex_eq_dist_to_apex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.sqDistApex_eq_dist_to_apex

/--
info: Obelisk.sqDistApex_eq_dist_to_apex {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.sqDistApex p = (p.r - (Obelisk.apex p.θ).r) ^ 2 + ((Obelisk.apex p.θ).h - p.h) ^ 2
-/
#guard_msgs in
#check Obelisk.sqDistApex_eq_dist_to_apex

/--
info: 'Obelisk.apex_sqDist_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.apex_sqDist_zero

/--
info: Obelisk.apex_sqDist_zero {α Θ : Type} [Lean.Grind.CommRing α] (θ : Θ) : Obelisk.sqDistApex (Obelisk.apex θ) = 0
-/
#guard_msgs in
#check Obelisk.apex_sqDist_zero

/--
info: 'Obelisk.contract_scales_sq_dist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_scales_sq_dist

/--
info: Obelisk.contract_scales_sq_dist {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (p q : Obelisk.Pt α Θ) :
  ((Obelisk.contract c p).r - (Obelisk.contract c q).r) ^ 2 +
      ((Obelisk.contract c p).h - (Obelisk.contract c q).h) ^ 2 =
    c ^ 2 * ((p.r - q.r) ^ 2 + (p.h - q.h) ^ 2)
-/
#guard_msgs in
#check Obelisk.contract_scales_sq_dist

/--
info: 'Obelisk.contract_scales_sq_dist_to_apex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_scales_sq_dist_to_apex

/--
info: Obelisk.contract_scales_sq_dist_to_apex {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (p : Obelisk.Pt α Θ) :
  (Obelisk.contract c p).r ^ 2 + (1 - (Obelisk.contract c p).h) ^ 2 = c ^ 2 * (p.r ^ 2 + (1 - p.h) ^ 2)
-/
#guard_msgs in
#check Obelisk.contract_scales_sq_dist_to_apex

/--
info: 'Obelisk.strict_exterior_apex_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.strict_exterior_apex_order

/--
info: Obelisk.strict_exterior_apex_order {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) (hp : Obelisk.InStrictExterior p) :
  0 < 1 - p.h ∧
    1 - p.h < p.r ∧ Obelisk.sqDistApex (Obelisk.radialSetpoint p) < Obelisk.sqDistApex (Obelisk.verticalSetpoint p)
-/
#guard_msgs in
#check Obelisk.strict_exterior_apex_order

/--
info: 'Obelisk.apex_limit_of_both_domains' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.apex_limit_of_both_domains

/--
info: Obelisk.apex_limit_of_both_domains {Θ : Type} (θ : Θ) (ε : Rat) (pos : 0 < ε) :
  ∃ (p : Obelisk.Pt Rat Θ),
    ∃ (q : Obelisk.Pt Rat Θ),
      p.θ = θ ∧
        q.θ = θ ∧
          Obelisk.InInterior p ∧
            Obelisk.IsCell q ∧
              Obelisk.InStrictExterior q ∧
                0 < Obelisk.sqDistApex p ∧
                  Obelisk.sqDistApex p < ε ^ 2 ∧ 0 < Obelisk.sqDistApex q ∧ Obelisk.sqDistApex q < ε ^ 2
-/
#guard_msgs in
#check Obelisk.apex_limit_of_both_domains

/--
info: 'Obelisk.Slope.setpoint_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.setpoint_ratio

/--
info: Obelisk.Slope.setpoint_ratio {α Θ : Type} [Lean.Grind.CommRing α] (m k : α) (inv : m * k = 1) (p : Obelisk.Pt α Θ) :
  Obelisk.sqDistApex (Obelisk.Slope.radial m p) = (1 + m ^ 2) * (1 - p.h) ^ 2 ∧
    Obelisk.sqDistApex (Obelisk.Slope.vertical k p) = (1 + m ^ 2) * (k * p.r) ^ 2
-/
#guard_msgs in
#check Obelisk.Slope.setpoint_ratio
