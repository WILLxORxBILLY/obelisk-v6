import Obelisk.DomainBoundary

/-! # Guard entries for `Obelisk.DomainBoundary`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## The two domains and their boundary — `Obelisk/DomainBoundary.lean` -/

/--
info: def Obelisk.InGamma : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] (p : Obelisk.Pt α Θ) => p.r = 1 - p.h ∧ 0 ≤ p.h ∧ p.h ≤ 1
-/
#guard_msgs in
#print Obelisk.InGamma

/--
info: 'Obelisk.inCone_iff_interior_or_gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.inCone_iff_interior_or_gamma

/--
info: Obelisk.inCone_iff_interior_or_gamma {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.InCone p ↔ Obelisk.InInterior p ∨ Obelisk.InGamma p
-/
#guard_msgs in
#check Obelisk.inCone_iff_interior_or_gamma

/--
info: 'Obelisk.interior_gamma_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.interior_gamma_disjoint

/--
info: Obelisk.interior_gamma_disjoint {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) : ¬(Obelisk.InInterior p ∧ Obelisk.InGamma p)
-/
#guard_msgs in
#check Obelisk.interior_gamma_disjoint

/--
info: 'Obelisk.interior_cellDomain_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.interior_cellDomain_disjoint

/--
info: Obelisk.interior_cellDomain_disjoint {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) :
  ¬(Obelisk.InInterior p ∧ Obelisk.InCellDomain p)
-/
#guard_msgs in
#check Obelisk.interior_cellDomain_disjoint

/--
info: 'Obelisk.cellDomain_inter_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.cellDomain_inter_cone

/--
info: Obelisk.cellDomain_inter_cone {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.InCellDomain p ∧ Obelisk.InCone p ↔ Obelisk.OnLateralInterface p
-/
#guard_msgs in
#check Obelisk.cellDomain_inter_cone

/--
info: 'Obelisk.inGamma0_iff_cell_departure_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.inGamma0_iff_cell_departure_zero

/--
info: Obelisk.inGamma0_iff_cell_departure_zero {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.OnLateralInterface p ↔ Obelisk.InCellDomain p ∧ Obelisk.departure p = 0
-/
#guard_msgs in
#check Obelisk.inGamma0_iff_cell_departure_zero

/--
info: 'Obelisk.interior_points_near_gamma0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.interior_points_near_gamma0

/--
info: Obelisk.interior_points_near_gamma0 {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) (hp : Obelisk.OnLateralInterface p) (ε : α)
  (h0 : 0 < ε) (h1 : ε ≤ p.r) : Obelisk.InInterior { r := p.r - ε, θ := p.θ, h := p.h }
-/
#guard_msgs in
#check Obelisk.interior_points_near_gamma0

/--
info: 'Obelisk.apex_on_gamma_in_neither_domain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.apex_on_gamma_in_neither_domain

/--
info: Obelisk.apex_on_gamma_in_neither_domain {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) (hp : p.r = 0 ∧ p.h = 1) :
  Obelisk.InGamma p ∧ ¬Obelisk.InInterior p ∧ ¬Obelisk.InCellDomain p
-/
#guard_msgs in
#check Obelisk.apex_on_gamma_in_neither_domain

/--
info: 'Obelisk.interior_points_near_apex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.interior_points_near_apex

/--
info: Obelisk.interior_points_near_apex {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (θ : Θ) (ε : α) (h0 : 0 < ε) (h1 : ε ≤ 1) :
  Obelisk.InInterior { r := 0, θ := θ, h := 1 - ε }
-/
#guard_msgs in
#check Obelisk.interior_points_near_apex

/--
info: 'Obelisk.cells_near_apex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.cells_near_apex

/--
info: Obelisk.cells_near_apex {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (θ : Θ) (ε : α) (h0 : 0 < ε) (h1 : ε ≤ 1) :
  Obelisk.InCellDomain { r := ε, θ := θ, h := 1 - ε }
-/
#guard_msgs in
#check Obelisk.cells_near_apex

/--
info: 'Obelisk.no_interior_point_near_cell_off_gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.no_interior_point_near_cell_off_gamma

/--
info: Obelisk.no_interior_point_near_cell_off_gamma {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p q : Obelisk.Pt α Θ) (e₁ e₂ : α) (hr : p.r - e₁ < q.r)
  (hh : p.h - e₂ < q.h) (he : e₁ + e₂ ≤ Obelisk.departure p) : ¬Obelisk.InInterior q
-/
#guard_msgs in
#check Obelisk.no_interior_point_near_cell_off_gamma

/--
info: 'Obelisk.no_cell_near_interior_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.no_cell_near_interior_point

/--
info: Obelisk.no_cell_near_interior_point {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p q : Obelisk.Pt α Θ) (e₁ e₂ : α) (hr : q.r < p.r + e₁)
  (hh : q.h < p.h + e₂) (he : e₁ + e₂ ≤ 1 - p.h - p.r) : ¬Obelisk.InCellDomain q
-/
#guard_msgs in
#check Obelisk.no_cell_near_interior_point

/--
info: 'Obelisk.separation_margins_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.separation_margins_positive

/--
info: Obelisk.separation_margins_positive {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) :
  (Obelisk.InCellDomain p ∧ ¬Obelisk.OnLateralInterface p → 0 < Obelisk.departure p) ∧
    (Obelisk.InInterior p → 0 < 1 - p.h - p.r)
-/
#guard_msgs in
#check Obelisk.separation_margins_positive

/--
info: 'Obelisk.swap_centerline_leaves_domains' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.swap_centerline_leaves_domains

/--
info: Obelisk.swap_centerline_leaves_domains {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) (hr : p.r = 0) (h1 : p.h < 1) :
  0 < (Obelisk.swap p).r ∧
    (Obelisk.swap p).h = 1 ∧ ¬Obelisk.InCellDomain (Obelisk.swap p) ∧ ¬Obelisk.InInterior (Obelisk.swap p)
-/
#guard_msgs in
#check Obelisk.swap_centerline_leaves_domains

/--
info: 'Obelisk.centerline_in_no_domain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.centerline_in_no_domain

/--
info: Obelisk.centerline_in_no_domain {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) (hr : p.r = 0) (h1 : p.h < 1) :
  ¬Obelisk.InStrictExterior p ∧ ¬Obelisk.InStrictInterior p ∧ ¬Obelisk.OnLateralInterface p
-/
#guard_msgs in
#check Obelisk.centerline_in_no_domain
