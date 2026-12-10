import Obelisk.Geometry

/-! # Guard entries for `Obelisk.Geometry`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Geometry derived from the primitives — `Obelisk/Geometry.lean` -/

/--
info: def Obelisk.InCellDomain : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → [LT α] → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (p : Obelisk.Pt α Θ) =>
  0 ≤ p.h ∧ p.h < 1 ∧ 1 - p.h ≤ p.r ∧ p.r ≤ 1
-/
#guard_msgs in
#print Obelisk.InCellDomain

/--
info: def Obelisk.InStrictExterior : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → [LT α] → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (p : Obelisk.Pt α Θ) =>
  0 ≤ p.h ∧ p.h < 1 ∧ 1 - p.h < p.r ∧ p.r ≤ 1
-/
#guard_msgs in
#print Obelisk.InStrictExterior

/--
info: def Obelisk.swap : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → Obelisk.Pt α Θ :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) => { r := 1 - p.h, θ := p.θ, h := 1 - p.r }
-/
#guard_msgs in
#print Obelisk.swap

/--
info: def Obelisk.departure : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → α :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) => p.r + p.h - 1
-/
#guard_msgs in
#print Obelisk.departure

/--
info: def Obelisk.radialArm : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → α :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) => p.r - (Obelisk.radialSetpoint p).r
-/
#guard_msgs in
#print Obelisk.radialArm

/--
info: def Obelisk.verticalArm : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → α :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) => p.h - (Obelisk.verticalSetpoint p).h
-/
#guard_msgs in
#print Obelisk.verticalArm

/--
info: 'Obelisk.radialArm_eq_departure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.radialArm_eq_departure

/--
info: Obelisk.radialArm_eq_departure {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.radialArm p = Obelisk.departure p
-/
#guard_msgs in
#check Obelisk.radialArm_eq_departure

/--
info: 'Obelisk.verticalArm_eq_departure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.verticalArm_eq_departure

/--
info: Obelisk.verticalArm_eq_departure {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.verticalArm p = Obelisk.departure p
-/
#guard_msgs in
#check Obelisk.verticalArm_eq_departure

/--
info: 'Obelisk.arms_equal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.arms_equal

/--
info: Obelisk.arms_equal {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.radialArm p = Obelisk.verticalArm p
-/
#guard_msgs in
#check Obelisk.arms_equal

/--
info: 'Obelisk.departure_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.departure_eq_zero_iff

/--
info: Obelisk.departure_eq_zero_iff {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.departure p = 0 ↔ p.r = 1 - p.h
-/
#guard_msgs in
#check Obelisk.departure_eq_zero_iff

/--
info: 'Obelisk.swap_involutive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.swap_involutive

/--
info: Obelisk.swap_involutive {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) : Obelisk.swap (Obelisk.swap p) = p
-/
#guard_msgs in
#check Obelisk.swap_involutive

/--
info: 'Obelisk.swap_departure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.swap_departure

/--
info: Obelisk.swap_departure {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.departure (Obelisk.swap p) = -Obelisk.departure p
-/
#guard_msgs in
#check Obelisk.swap_departure

/--
info: 'Obelisk.meridian_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.meridian_square

/--
info: Obelisk.meridian_square {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.radialSetpoint (Obelisk.swap p) = Obelisk.verticalSetpoint p ∧
    Obelisk.verticalSetpoint (Obelisk.swap p) = Obelisk.radialSetpoint p ∧
      (Obelisk.swap p).r = (Obelisk.radialSetpoint p).r ∧
        (Obelisk.swap p).h = (Obelisk.verticalSetpoint p).h ∧
          (Obelisk.radialSetpoint p).r - (Obelisk.swap p).r = 0 ∧
            (Obelisk.radialSetpoint p).h - (Obelisk.swap p).h = Obelisk.departure p ∧
              (Obelisk.verticalSetpoint p).r - (Obelisk.swap p).r = Obelisk.departure p ∧
                (Obelisk.verticalSetpoint p).h - (Obelisk.swap p).h = 0
-/
#guard_msgs in
#check Obelisk.meridian_square

/--
info: 'Obelisk.verticalSetpoint_valid_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.verticalSetpoint_valid_iff

/--
info: Obelisk.verticalSetpoint_valid_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.InCone (Obelisk.verticalSetpoint p) ↔ 0 ≤ p.r ∧ p.r ≤ 1
-/
#guard_msgs in
#check Obelisk.verticalSetpoint_valid_iff

/--
info: 'Obelisk.isCell_iff_inCellDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.isCell_iff_inCellDomain

/--
info: Obelisk.isCell_iff_inCellDomain {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) : Obelisk.IsCell p ↔ Obelisk.InCellDomain p
-/
#guard_msgs in
#check Obelisk.isCell_iff_inCellDomain

/--
info: 'Obelisk.departure_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.departure_bounds

/--
info: Obelisk.departure_bounds {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) (hp : Obelisk.IsCell p) :
  0 ≤ Obelisk.departure p ∧ Obelisk.departure p ≤ p.h
-/
#guard_msgs in
#check Obelisk.departure_bounds

/--
info: 'Obelisk.inCellDomain_iff_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.inCellDomain_iff_split

/--
info: Obelisk.inCellDomain_iff_split {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.InCellDomain p ↔ Obelisk.OnLateralInterface p ∨ Obelisk.InStrictExterior p
-/
#guard_msgs in
#check Obelisk.inCellDomain_iff_split

/--
info: 'Obelisk.swap_exchanges_strict_domains' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.swap_exchanges_strict_domains

/--
info: Obelisk.swap_exchanges_strict_domains {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) :
  (Obelisk.OnLateralInterface p → Obelisk.swap p = p) ∧
    (Obelisk.InStrictExterior p ↔ Obelisk.InStrictInterior (Obelisk.swap p)) ∧
      (Obelisk.InStrictInterior p ↔ Obelisk.InStrictExterior (Obelisk.swap p))
-/
#guard_msgs in
#check Obelisk.swap_exchanges_strict_domains

/--
info: 'Obelisk.strict_exterior_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.strict_exterior_order

/--
info: Obelisk.strict_exterior_order {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) (hp : Obelisk.InStrictExterior p) :
  0 < 1 - p.h ∧ 1 - p.h < p.r
-/
#guard_msgs in
#check Obelisk.strict_exterior_order

/--
info: 'Obelisk.strictExterior_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.strictExterior_nonempty

/--
info: Obelisk.strictExterior_nonempty : ∃ (p : Obelisk.Pt Rat Unit), Obelisk.InStrictExterior p
-/
#guard_msgs in
#check Obelisk.strictExterior_nonempty

/--
info: 'Obelisk.cell_off_axis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.cell_off_axis

/--
info: Obelisk.cell_off_axis {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) (hp : Obelisk.IsCell p) : 0 < 1 - p.h ∧ 1 - p.h ≤ p.r ∧ 0 < p.r
-/
#guard_msgs in
#check Obelisk.cell_off_axis

/--
info: 'Obelisk.apex_in_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.apex_in_cone

/--
info: Obelisk.apex_in_cone {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (θ : Θ) : Obelisk.InCone (Obelisk.apex θ)
-/
#guard_msgs in
#check Obelisk.apex_in_cone

/--
info: 'Obelisk.interior_domain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.interior_domain

/--
info: Obelisk.interior_domain {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) :
  (Obelisk.InStrictInterior p → Obelisk.InInterior p) ∧
    (Obelisk.InInterior p → Obelisk.InCone p) ∧ (Obelisk.InInterior p → ¬Obelisk.IsExteriorSite p)
-/
#guard_msgs in
#check Obelisk.interior_domain

/--
info: 'Obelisk.axis_in_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.axis_in_interior

/--
info: Obelisk.axis_in_interior {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (θ : Θ) (h : α) (h0 : 0 ≤ h) (h1 : h < 1) : Obelisk.InInterior { r := 0, θ := θ, h := h }
-/
#guard_msgs in
#check Obelisk.axis_in_interior

/--
info: 'Obelisk.apex_in_neither_domain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.apex_in_neither_domain

/--
info: Obelisk.apex_in_neither_domain {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (θ : Θ) :
  ¬Obelisk.InInterior (Obelisk.apex θ) ∧ ¬Obelisk.IsExteriorSite (Obelisk.apex θ)
-/
#guard_msgs in
#check Obelisk.apex_in_neither_domain

/--
info: 'Obelisk.departure_after_moves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.departure_after_moves

/--
info: Obelisk.departure_after_moves {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) (a b : α) :
  Obelisk.departure { r := p.r - b, θ := p.θ, h := p.h - a } = Obelisk.departure p - (a + b)
-/
#guard_msgs in
#check Obelisk.departure_after_moves

/--
info: 'Obelisk.reaches_surface_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.reaches_surface_iff

/--
info: Obelisk.reaches_surface_iff {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) (a b : α) :
  Obelisk.departure { r := p.r - b, θ := p.θ, h := p.h - a } = 0 ↔ a + b = Obelisk.departure p
-/
#guard_msgs in
#check Obelisk.reaches_surface_iff
