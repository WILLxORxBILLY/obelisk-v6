import Obelisk.ImpliedBoundary

/-! # Guard entries for `Obelisk.ImpliedBoundary`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## The implied boundary: the cylinder r = 1 — `Obelisk/ImpliedBoundary.lean` -/

/--
info: 'Obelisk.ImpliedBoundary.radialSetpoint_inCone_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ImpliedBoundary.radialSetpoint_inCone_iff

/--
info: Obelisk.ImpliedBoundary.radialSetpoint_inCone_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.InCone (Obelisk.radialSetpoint p) ↔ 0 ≤ p.h ∧ p.h ≤ 1
-/
#guard_msgs in
#check Obelisk.ImpliedBoundary.radialSetpoint_inCone_iff

/--
info: 'Obelisk.ImpliedBoundary.verticalSetpoint_inCone_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ImpliedBoundary.verticalSetpoint_inCone_iff

/--
info: Obelisk.ImpliedBoundary.verticalSetpoint_inCone_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.InCone (Obelisk.verticalSetpoint p) ↔ 0 ≤ p.r ∧ p.r ≤ 1
-/
#guard_msgs in
#check Obelisk.ImpliedBoundary.verticalSetpoint_inCone_iff

/--
info: 'Obelisk.ImpliedBoundary.cell_r_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ImpliedBoundary.cell_r_le_one

/--
info: Obelisk.ImpliedBoundary.cell_r_le_one {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) (hp : Obelisk.IsCell p) : p.r ≤ 1
-/
#guard_msgs in
#check Obelisk.ImpliedBoundary.cell_r_le_one

/--
info: 'Obelisk.ImpliedBoundary.no_cell_beyond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ImpliedBoundary.no_cell_beyond

/--
info: Obelisk.ImpliedBoundary.no_cell_beyond {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) (hr : 1 < p.r) : ¬Obelisk.IsCell p
-/
#guard_msgs in
#check Obelisk.ImpliedBoundary.no_cell_beyond

/--
info: 'Obelisk.ImpliedBoundary.cylinder_is_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ImpliedBoundary.cylinder_is_cells

/--
info: Obelisk.ImpliedBoundary.cylinder_is_cells {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (θ : Θ) (h : α) :
  Obelisk.IsCell { r := 1, θ := θ, h := h } ↔ 0 ≤ h ∧ h < 1
-/
#guard_msgs in
#check Obelisk.ImpliedBoundary.cylinder_is_cells
