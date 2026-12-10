import Obelisk.SlopeOne

/-! # Guard entries for `Obelisk.SlopeOne`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## What singles out slope 1, and what does not — `Obelisk/SlopeOne.lean` -/

/--
info: def Obelisk.Slope.surface : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → [LT α] → α → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (m : α) (p : Obelisk.Pt α Θ) =>
  0 ≤ p.h ∧ p.h < 1 ∧ p.r = m * (1 - p.h)
-/
#guard_msgs in
#print Obelisk.Slope.surface

/--
info: 'Obelisk.Slope.swap_exchanges_setpoints_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.swap_exchanges_setpoints_iff

/--
info: Obelisk.Slope.swap_exchanges_setpoints_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m k : α) (inv : m * k = 1) (θ : Θ) :
  (∀ (p : Obelisk.Pt α Θ),
      Obelisk.Slope.radial m (Obelisk.swap p) = Obelisk.Slope.vertical k p ∧
        Obelisk.Slope.vertical k (Obelisk.swap p) = Obelisk.Slope.radial m p) ↔
    m = 1
-/
#guard_msgs in
#check Obelisk.Slope.swap_exchanges_setpoints_iff

/--
info: 'Obelisk.Slope.swap_fixes_surface_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.swap_fixes_surface_iff

/--
info: Obelisk.Slope.swap_fixes_surface_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m : α) (θ : Θ) :
  (∀ (p : Obelisk.Pt α Θ), Obelisk.Slope.surface m p → Obelisk.swap p = p) ↔ m = 1
-/
#guard_msgs in
#check Obelisk.Slope.swap_fixes_surface_iff

/--
info: 'Obelisk.Slope.swap_exchanges_domains_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.swap_exchanges_domains_iff

/--
info: Obelisk.Slope.swap_exchanges_domains_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m k : α) (hm : 0 < m) (hk : 0 < k) (inv : m * k = 1) (θ : Θ) :
  (∀ (p : Obelisk.Pt α Θ), Obelisk.Slope.strictOuter m k p ↔ Obelisk.Slope.strictInner m (Obelisk.swap p)) ↔ m = 1
-/
#guard_msgs in
#check Obelisk.Slope.swap_exchanges_domains_iff

/--
info: 'Obelisk.Slope.slope_one_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.slope_one_cells

/--
info: Obelisk.Slope.slope_one_cells {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (θ : Θ) (p : Obelisk.Pt α Θ) :
  Obelisk.Slope.cell 1 1 p ↔ Obelisk.IsCell p
-/
#guard_msgs in
#check Obelisk.Slope.slope_one_cells
