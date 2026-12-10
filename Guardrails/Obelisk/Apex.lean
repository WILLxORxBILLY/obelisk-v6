import Obelisk.Apex

/-! # Guard entries for `Obelisk.Apex`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## A is the one point of the cone in neither field — `Obelisk/Apex.lean` -/

/--
info: 'Obelisk.cone_outside_fields_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.cone_outside_fields_iff

/--
info: Obelisk.cone_outside_fields_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.InCone p ∧ ¬Obelisk.InInterior p ∧ ¬Obelisk.IsExteriorSite p ↔ p.r = 0 ∧ p.h = 1
-/
#guard_msgs in
#check Obelisk.cone_outside_fields_iff

/--
info: 'Obelisk.cone_outside_fields_eq_apex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.cone_outside_fields_eq_apex

/--
info: Obelisk.cone_outside_fields_eq_apex {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ)
  (h : Obelisk.InCone p ∧ ¬Obelisk.InInterior p ∧ ¬Obelisk.IsExteriorSite p) : p = Obelisk.apex p.θ
-/
#guard_msgs in
#check Obelisk.cone_outside_fields_eq_apex
