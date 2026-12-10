import Obelisk.Contraction

/-! # Guard entries for `Obelisk.Contraction`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Contraction toward A — `Obelisk/Contraction.lean` -/

/--
info: def Obelisk.contract : {α Θ : Type} → [Lean.Grind.CommRing α] → α → Obelisk.Pt α Θ → Obelisk.Pt α Θ :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (p : Obelisk.Pt α Θ) =>
  { r := c * p.r, θ := p.θ, h := 1 - c * (1 - p.h) }
-/
#guard_msgs in
#print Obelisk.contract

/--
info: 'Obelisk.contract_keeps_θ' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.contract_keeps_θ

/--
info: Obelisk.contract_keeps_θ {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (p : Obelisk.Pt α Θ) :
  (Obelisk.contract c p).θ = p.θ
-/
#guard_msgs in
#check Obelisk.contract_keeps_θ

/--
info: 'Obelisk.contract_apex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_apex

/--
info: Obelisk.contract_apex {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (θ : Θ) :
  Obelisk.contract c { r := 0, θ := θ, h := 1 } = { r := 0, θ := θ, h := 1 }
-/
#guard_msgs in
#check Obelisk.contract_apex

/--
info: 'Obelisk.contract_D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_D

/--
info: Obelisk.contract_D {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (p : Obelisk.Pt α Θ) :
  1 - (Obelisk.contract c p).h = c * (1 - p.h)
-/
#guard_msgs in
#check Obelisk.contract_D

/--
info: 'Obelisk.contract_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_comp

/--
info: Obelisk.contract_comp {α Θ : Type} [Lean.Grind.CommRing α] (c c' : α) (p : Obelisk.Pt α Θ) :
  Obelisk.contract c (Obelisk.contract c' p) = Obelisk.contract (c * c') p
-/
#guard_msgs in
#check Obelisk.contract_comp

/--
info: 'Obelisk.contract_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_one

/--
info: Obelisk.contract_one {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) : Obelisk.contract 1 p = p
-/
#guard_msgs in
#check Obelisk.contract_one

/--
info: 'Obelisk.contract_departure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_departure

/--
info: Obelisk.contract_departure {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (p : Obelisk.Pt α Θ) :
  Obelisk.departure (Obelisk.contract c p) = c * Obelisk.departure p
-/
#guard_msgs in
#check Obelisk.contract_departure

/--
info: 'Obelisk.contract_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_inverse

/--
info: Obelisk.contract_inverse {α Θ : Type} [Lean.Grind.CommRing α] (c c' : α) (hc : c * c' = 1) (q : Obelisk.Pt α Θ) :
  Obelisk.contract c (Obelisk.contract c' q) = q
-/
#guard_msgs in
#check Obelisk.contract_inverse

/--
info: 'Obelisk.swap_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.swap_contract

/--
info: Obelisk.swap_contract {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (p : Obelisk.Pt α Θ) :
  Obelisk.swap (Obelisk.contract c p) = Obelisk.contract c (Obelisk.swap p)
-/
#guard_msgs in
#check Obelisk.swap_contract

/--
info: 'Obelisk.contract_depth_cross_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_depth_cross_product

/--
info: Obelisk.contract_depth_cross_product {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (p : Obelisk.Pt α Θ) :
  (1 - (Obelisk.contract c p).h) * p.r = (1 - p.h) * (Obelisk.contract c p).r
-/
#guard_msgs in
#check Obelisk.contract_depth_cross_product

/--
info: 'Obelisk.contract_depth_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_depth_ratio

/--
info: Obelisk.contract_depth_ratio {Θ : Type} (c : Rat) (p : Obelisk.Pt Rat Θ) (hc : c ≠ 0) :
  (1 - (Obelisk.contract c p).h) / (Obelisk.contract c p).r = (1 - p.h) / p.r
-/
#guard_msgs in
#check Obelisk.contract_depth_ratio

/--
info: 'Obelisk.scale_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.scale_le

/--
info: Obelisk.scale_le {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (c a b : α) (c0 : 0 ≤ c) (hab : a ≤ b) : c * a ≤ c * b
-/
#guard_msgs in
#check Obelisk.scale_le

/--
info: 'Obelisk.scale_lt' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.scale_lt

/--
info: Obelisk.scale_lt {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
  (c a b : α) (c0 : 0 < c) (hab : a < b) : c * a < c * b
-/
#guard_msgs in
#check Obelisk.scale_lt

/--
info: 'Obelisk.inverse_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.inverse_pos

/--
info: Obelisk.inverse_pos {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (c c' : α) (c0 : 0 < c) (hc : c * c' = 1) : 0 < c'
-/
#guard_msgs in
#check Obelisk.inverse_pos

/--
info: 'Obelisk.contract_maps_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_maps_cone

/--
info: Obelisk.contract_maps_cone {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) (c0 : 0 < c) (c1 : c ≤ 1) (p : Obelisk.Pt α Θ)
  (hp : Obelisk.InCone p) : Obelisk.InCone (Obelisk.contract c p) ∧ 1 - c ≤ (Obelisk.contract c p).h
-/
#guard_msgs in
#check Obelisk.contract_maps_cone

/--
info: 'Obelisk.contract_cone_onto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_cone_onto

/--
info: Obelisk.contract_cone_onto {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c c' : α) (c0 : 0 < c) (hc : c * c' = 1) (q : Obelisk.Pt α Θ)
  (hq : Obelisk.InCone q) (hh : 1 - c ≤ q.h) :
  Obelisk.InCone (Obelisk.contract c' q) ∧ Obelisk.contract c (Obelisk.contract c' q) = q
-/
#guard_msgs in
#check Obelisk.contract_cone_onto

/--
info: 'Obelisk.contract_height_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_height_lt_one

/--
info: Obelisk.contract_height_lt_one {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) (c0 : 0 < c) (p : Obelisk.Pt α Θ) (hp : p.h < 1) :
  (Obelisk.contract c p).h < 1
-/
#guard_msgs in
#check Obelisk.contract_height_lt_one

/--
info: 'Obelisk.contract_maps_gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_maps_gamma

/--
info: Obelisk.contract_maps_gamma {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) (c0 : 0 < c) (c1 : c ≤ 1) (p : Obelisk.Pt α Θ)
  (hp : Obelisk.InGamma p) : Obelisk.InGamma (Obelisk.contract c p)
-/
#guard_msgs in
#check Obelisk.contract_maps_gamma

/--
info: 'Obelisk.contract_maps_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_maps_interior

/--
info: Obelisk.contract_maps_interior {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) (c0 : 0 < c) (c1 : c ≤ 1) (p : Obelisk.Pt α Θ)
  (hp : Obelisk.InInterior p) : Obelisk.InInterior (Obelisk.contract c p)
-/
#guard_msgs in
#check Obelisk.contract_maps_interior

/--
info: 'Obelisk.contract_maps_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_maps_cells

/--
info: Obelisk.contract_maps_cells {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) (c0 : 0 < c) (c1 : c ≤ 1) (p : Obelisk.Pt α Θ)
  (hp : Obelisk.InCellDomain p) :
  Obelisk.InCellDomain (Obelisk.contract c p) ∧ 1 - c ≤ (Obelisk.contract c p).h ∧ (Obelisk.contract c p).r ≤ c
-/
#guard_msgs in
#check Obelisk.contract_maps_cells

/--
info: 'Obelisk.contract_misses_cells_beyond_c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_misses_cells_beyond_c

/--
info: Obelisk.contract_misses_cells_beyond_c {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) (c0 : 0 < c) (p q : Obelisk.Pt α Θ)
  (hp : Obelisk.InCellDomain p) (hq : c < q.r) : Obelisk.contract c p ≠ q
-/
#guard_msgs in
#check Obelisk.contract_misses_cells_beyond_c

/--
info: 'Obelisk.contract_proper_subregion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_proper_subregion

/--
info: Obelisk.contract_proper_subregion {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) (c0 : 0 < c) (c1 : c < 1) (θ : Θ) :
  Obelisk.InCellDomain { r := 1, θ := θ, h := 0 } ∧
    ∀ (p : Obelisk.Pt α Θ), Obelisk.InCellDomain p → Obelisk.contract c p ≠ { r := 1, θ := θ, h := 0 }
-/
#guard_msgs in
#check Obelisk.contract_proper_subregion

/--
info: 'Obelisk.contract_exteriorSite_cell_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_exteriorSite_cell_iff

/--
info: Obelisk.contract_exteriorSite_cell_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) (c0 : 0 < c) (c1 : c ≤ 1) (p : Obelisk.Pt α Θ)
  (hp : Obelisk.IsExteriorSite p) : Obelisk.InCellDomain (Obelisk.contract c p) ↔ c * p.r ≤ 1
-/
#guard_msgs in
#check Obelisk.contract_exteriorSite_cell_iff

/--
info: 'Obelisk.contract_noncell_to_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_noncell_to_cell

/--
info: Obelisk.contract_noncell_to_cell {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) (c0 : 0 < c) (c1 : c ≤ 1) (p : Obelisk.Pt α Θ)
  (hp : Obelisk.IsExteriorSite p) (hr : 1 < p.r) (hcr : c * p.r ≤ 1) :
  ¬Obelisk.IsCell p ∧ Obelisk.InCellDomain (Obelisk.contract c p)
-/
#guard_msgs in
#check Obelisk.contract_noncell_to_cell

/--
info: 'Obelisk.contract_maps_exteriorSites' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_maps_exteriorSites

/--
info: Obelisk.contract_maps_exteriorSites {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) (c0 : 0 < c) (c1 : c ≤ 1) (p : Obelisk.Pt α Θ)
  (hp : Obelisk.IsExteriorSite p) : Obelisk.IsExteriorSite (Obelisk.contract c p)
-/
#guard_msgs in
#check Obelisk.contract_maps_exteriorSites

/--
info: 'Obelisk.contract_fixed_iff_apex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_fixed_iff_apex

/--
info: Obelisk.contract_fixed_iff_apex {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) (hc : c < 1) (p : Obelisk.Pt α Θ) :
  Obelisk.contract c p = p ↔ p = Obelisk.apex p.θ
-/
#guard_msgs in
#check Obelisk.contract_fixed_iff_apex
