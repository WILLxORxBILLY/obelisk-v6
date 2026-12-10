import Obelisk.ThreeOrders

/-! # Guard entries for `Obelisk.ThreeOrders`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## The two fields and the boundary as three orders of two setpoints — `Obelisk/ThreeOrders.lean` -/

/--
info: def Obelisk.ThreeOrders.x : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → α :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) => (Obelisk.radialSetpoint p).r
-/
#guard_msgs in
#print Obelisk.ThreeOrders.x

/--
info: def Obelisk.ThreeOrders.y : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → α :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) => (Obelisk.verticalSetpoint p).r
-/
#guard_msgs in
#print Obelisk.ThreeOrders.y

/--
info: 'Obelisk.ThreeOrders.x_eq' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.ThreeOrders.x_eq

/--
info: Obelisk.ThreeOrders.x_eq {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) : Obelisk.ThreeOrders.x p = 1 - p.h
-/
#guard_msgs in
#check Obelisk.ThreeOrders.x_eq

/--
info: 'Obelisk.ThreeOrders.y_eq' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.ThreeOrders.y_eq

/--
info: Obelisk.ThreeOrders.y_eq {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) : Obelisk.ThreeOrders.y p = p.r
-/
#guard_msgs in
#check Obelisk.ThreeOrders.y_eq

/--
info: 'Obelisk.ThreeOrders.cell_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ThreeOrders.cell_iff

/--
info: Obelisk.ThreeOrders.cell_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.IsCell p ↔
    0 < Obelisk.ThreeOrders.x p ∧ Obelisk.ThreeOrders.x p ≤ Obelisk.ThreeOrders.y p ∧ Obelisk.ThreeOrders.y p ≤ 1
-/
#guard_msgs in
#check Obelisk.ThreeOrders.cell_iff

/--
info: 'Obelisk.ThreeOrders.interface_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ThreeOrders.interface_iff

/--
info: Obelisk.ThreeOrders.interface_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.OnLateralInterface p ↔
    0 < Obelisk.ThreeOrders.x p ∧ Obelisk.ThreeOrders.x p = Obelisk.ThreeOrders.y p ∧ Obelisk.ThreeOrders.x p ≤ 1
-/
#guard_msgs in
#check Obelisk.ThreeOrders.interface_iff

/--
info: 'Obelisk.ThreeOrders.interior_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ThreeOrders.interior_iff

/--
info: Obelisk.ThreeOrders.interior_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.InInterior p ↔
    0 ≤ Obelisk.ThreeOrders.y p ∧ Obelisk.ThreeOrders.y p < Obelisk.ThreeOrders.x p ∧ Obelisk.ThreeOrders.x p ≤ 1
-/
#guard_msgs in
#check Obelisk.ThreeOrders.interior_iff
