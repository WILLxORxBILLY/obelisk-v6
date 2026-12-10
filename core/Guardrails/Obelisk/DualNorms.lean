import Obelisk.DualNorms

/-! # Guard entries for `Obelisk.DualNorms`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/DualNorms.lean` -/

/--
info: def Obelisk.InClosedCylinder : {Θ : Type} → Obelisk.Pt Rat Θ → Prop :=
fun {Θ : Type} (p : Obelisk.Pt Rat Θ) => 0 ≤ p.h ∧ p.h ≤ 1 ∧ 0 ≤ p.r ∧ p.r ≤ 1
-/
#guard_msgs in
#print Obelisk.InClosedCylinder

/--
info: 'Obelisk.cone_unit_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.cone_unit_ball

/--
info: Obelisk.cone_unit_ball {Θ : Type} (p : Obelisk.Pt Rat Θ) : Obelisk.InCone p ↔ 0 ≤ p.r ∧ 0 ≤ p.h ∧ p.r + p.h ≤ 1
-/
#guard_msgs in
#check Obelisk.cone_unit_ball

/--
info: 'Obelisk.cylinder_unit_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.cylinder_unit_ball

/--
info: Obelisk.cylinder_unit_ball {Θ : Type} (p : Obelisk.Pt Rat Θ) :
  Obelisk.InClosedCylinder p ↔ 0 ≤ p.r ∧ 0 ≤ p.h ∧ max p.r p.h ≤ 1
-/
#guard_msgs in
#check Obelisk.cylinder_unit_ball

/--
info: 'Obelisk.sum_ball_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.sum_ball_support

/--
info: Obelisk.sum_ball_support {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] [Max α] [Std.LawfulOrderMax α] (a b : α) (ha : 0 ≤ a) (_hb : 0 ≤ b) (k : α) :
  (∀ (r h : α), 0 ≤ r → 0 ≤ h → r + h ≤ 1 → a * r + b * h ≤ k) ↔ max a b ≤ k
-/
#guard_msgs in
#check Obelisk.sum_ball_support

/--
info: 'Obelisk.max_ball_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.max_ball_support

/--
info: Obelisk.max_ball_support {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] [Max α] [Std.LawfulOrderMax α] (a b : α) (ha : 0 ≤ a) (hb : 0 ≤ b) (k : α) :
  (∀ (r h : α), 0 ≤ r → 0 ≤ h → max r h ≤ 1 → a * r + b * h ≤ k) ↔ a + b ≤ k
-/
#guard_msgs in
#check Obelisk.max_ball_support

/--
info: def Obelisk.spatialPair : {α : Type} → [Lean.Grind.CommRing α] → α → α → α → α → α → α → α → α → α → α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (a b u v e r h x y s : α) => a * r * (u * x + v * y) + b * h * (e * s)
-/
#guard_msgs in
#print Obelisk.spatialPair

/--
info: 'Obelisk.spatial_pair_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.spatial_pair_bound

/--
info: Obelisk.spatial_pair_bound {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (a b u v e r h x y s : α) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hh : 0 ≤ h)
  (cov : u ^ 2 + v ^ 2 = 1) (point : x ^ 2 + y ^ 2 = 1) (es : e ^ 2 = 1) (ss : s ^ 2 = 1) :
  Obelisk.spatialPair a b u v e r h x y s ≤ a * r + b * h
-/
#guard_msgs in
#check Obelisk.spatial_pair_bound

/--
info: 'Obelisk.spatial_support_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.spatial_support_iff

/--
info: Obelisk.spatial_support_iff {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (a b u v e k : α) (body : α → α → Prop) (ha : 0 ≤ a) (hb : 0 ≤ b) (cov : u ^ 2 + v ^ 2 = 1)
  (es : e ^ 2 = 1) :
  (∀ (r h x y s : α),
      0 ≤ r → 0 ≤ h → body r h → x ^ 2 + y ^ 2 = 1 → s ^ 2 = 1 → Obelisk.spatialPair a b u v e r h x y s ≤ k) ↔
    ∀ (r h : α), 0 ≤ r → 0 ≤ h → body r h → a * r + b * h ≤ k
-/
#guard_msgs in
#check Obelisk.spatial_support_iff

/--
info: 'Obelisk.spatial_dual_norms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.spatial_dual_norms

/--
info: Obelisk.spatial_dual_norms {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] [Max α] [Std.LawfulOrderMax α] (a b u v e k : α) (ha : 0 ≤ a) (hb : 0 ≤ b)
  (cov : u ^ 2 + v ^ 2 = 1) (es : e ^ 2 = 1) :
  ((∀ (r h x y s : α),
        0 ≤ r → 0 ≤ h → r + h ≤ 1 → x ^ 2 + y ^ 2 = 1 → s ^ 2 = 1 → Obelisk.spatialPair a b u v e r h x y s ≤ k) ↔
      max a b ≤ k) ∧
    ((∀ (r h x y s : α),
        0 ≤ r → 0 ≤ h → max r h ≤ 1 → x ^ 2 + y ^ 2 = 1 → s ^ 2 = 1 → Obelisk.spatialPair a b u v e r h x y s ≤ k) ↔
      a + b ≤ k)
-/
#guard_msgs in
#check Obelisk.spatial_dual_norms

/--
info: 'Obelisk.cylinder_below_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.cylinder_below_top

/--
info: Obelisk.cylinder_below_top {Θ : Type} (p : Obelisk.Pt Rat Θ) (below : p.h < 1) :
  Obelisk.InClosedCylinder p ↔ Obelisk.InCone p ∨ Obelisk.IsCell p
-/
#guard_msgs in
#check Obelisk.cylinder_below_top

/--
info: 'Obelisk.cylinder_from_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.cylinder_from_cells

/--
info: Obelisk.cylinder_from_cells {Θ : Type} (p : Obelisk.Pt Rat Θ) :
  Obelisk.InClosedCylinder p ↔ Obelisk.InCone p ∨ Obelisk.IsCell p ∨ p.h = 1 ∧ 0 ≤ p.r ∧ p.r ≤ 1
-/
#guard_msgs in
#check Obelisk.cylinder_from_cells

/--
info: 'Obelisk.top_disk_approached' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.top_disk_approached

/--
info: Obelisk.top_disk_approached {Θ : Type} (r : Rat) (θ : Θ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (ε : Rat) (hε : 0 < ε) :
  ∃ (q : Obelisk.Pt Rat Θ), q.r = r ∧ q.θ = θ ∧ (Obelisk.InCone q ∨ Obelisk.IsCell q) ∧ 0 < 1 - q.h ∧ 1 - q.h < ε
-/
#guard_msgs in
#check Obelisk.top_disk_approached
