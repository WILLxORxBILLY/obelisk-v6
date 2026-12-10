import Obelisk.ScaleGauge

/-! # Guard entries for `Obelisk.ScaleGauge`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## A as the centre of a scale gauge: the cone, its slope and the cylinder — `Obelisk/ScaleGauge.lean` -/

/--
info: def Obelisk.ScaleGauge.bdryPt : {α Θ : Type} → [Lean.Grind.CommRing α] → (α → α) → Θ → α → Obelisk.Pt α Θ :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (φ : α → α) (θ : Θ) (d : α) => { r := φ d, θ := θ, h := 1 - d }
-/
#guard_msgs in
#print Obelisk.ScaleGauge.bdryPt

/--
info: def Obelisk.ScaleGauge.ContractionInvariant : {α : Type} → [Lean.Grind.CommRing α] → [LE α] → [LT α] → (α → α) → Prop :=
fun {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (φ : α → α) =>
  ∀ (c d : α), 0 < c → c ≤ 1 → 0 ≤ d → d ≤ 1 → φ (c * d) = c * φ d
-/
#guard_msgs in
#print Obelisk.ScaleGauge.ContractionInvariant

/--
info: 'Obelisk.ScaleGauge.contractionInvariant_iff_points' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ScaleGauge.contractionInvariant_iff_points

/--
info: Obelisk.ScaleGauge.contractionInvariant_iff_points {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (φ : α → α)
  (θ : Θ) :
  Obelisk.ScaleGauge.ContractionInvariant φ ↔
    ∀ (c d : α),
      0 < c →
        c ≤ 1 →
          0 ≤ d → d ≤ 1 → Obelisk.contract c (Obelisk.ScaleGauge.bdryPt φ θ d) = Obelisk.ScaleGauge.bdryPt φ θ (c * d)
-/
#guard_msgs in
#check Obelisk.ScaleGauge.contractionInvariant_iff_points

/--
info: 'Obelisk.ScaleGauge.contraction_invariant_is_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ScaleGauge.contraction_invariant_is_cone

/--
info: Obelisk.ScaleGauge.contraction_invariant_is_cone {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (φ : α → α) (h : Obelisk.ScaleGauge.ContractionInvariant φ) (d : α) :
  0 < d → d ≤ 1 → φ d = φ 1 * d
-/
#guard_msgs in
#check Obelisk.ScaleGauge.contraction_invariant_is_cone

/--
info: 'Obelisk.ScaleGauge.contraction_invariant_at_A' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ScaleGauge.contraction_invariant_at_A

/--
info: Obelisk.ScaleGauge.contraction_invariant_at_A {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (φ : α → α) (h : Obelisk.ScaleGauge.ContractionInvariant φ) (c : α)
  (c0 : 0 < c) (c1 : c < 1) : φ 0 = 0
-/
#guard_msgs in
#check Obelisk.ScaleGauge.contraction_invariant_at_A

/--
info: 'Obelisk.ScaleGauge.cone_is_contraction_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ScaleGauge.cone_is_contraction_invariant

/--
info: Obelisk.ScaleGauge.cone_is_contraction_invariant {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (m : α) :
  Obelisk.ScaleGauge.ContractionInvariant fun (d : α) => m * d
-/
#guard_msgs in
#check Obelisk.ScaleGauge.cone_is_contraction_invariant

/--
info: def Obelisk.ScaleGauge.unitChange : {α Θ : Type} → [Lean.Grind.CommRing α] → α → Obelisk.Pt α Θ → Obelisk.Pt α Θ :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (k : α) (p : Obelisk.Pt α Θ) => { r := k * p.r, θ := p.θ, h := p.h }
-/
#guard_msgs in
#print Obelisk.ScaleGauge.unitChange

/--
info: 'Obelisk.ScaleGauge.unitChange_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ScaleGauge.unitChange_cell

/--
info: Obelisk.ScaleGauge.unitChange_cell {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m k : α) (hm : 0 < m) (hk : 0 < k) (inv : m * k = 1)
  (p : Obelisk.Pt α Θ) : Obelisk.Slope.cell m k p ↔ Obelisk.IsCell (Obelisk.ScaleGauge.unitChange k p)
-/
#guard_msgs in
#check Obelisk.ScaleGauge.unitChange_cell

/--
info: 'Obelisk.ScaleGauge.unitChange_slopeSwap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ScaleGauge.unitChange_slopeSwap

/--
info: Obelisk.ScaleGauge.unitChange_slopeSwap {α Θ : Type} [Lean.Grind.CommRing α] (m k : α) (inv : m * k = 1)
  (p : Obelisk.Pt α Θ) :
  Obelisk.ScaleGauge.unitChange k (Obelisk.Slope.slopeSwap m k p) = Obelisk.swap (Obelisk.ScaleGauge.unitChange k p)
-/
#guard_msgs in
#check Obelisk.ScaleGauge.unitChange_slopeSwap

/--
info: 'Obelisk.ScaleGauge.contract_cell_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ScaleGauge.contract_cell_iff

/--
info: Obelisk.ScaleGauge.contract_cell_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c c' : α) (c0 : 0 < c) (c1 : c ≤ 1) (hc : c * c' = 1)
  (q : Obelisk.Pt α Θ) :
  (∃ (p : Obelisk.Pt α Θ), Obelisk.IsCell p ∧ Obelisk.contract c p = q) ↔ Obelisk.IsCell q ∧ Obelisk.ThreeOrders.y q ≤ c
-/
#guard_msgs in
#check Obelisk.ScaleGauge.contract_cell_iff
