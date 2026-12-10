import Obelisk.Readings.SlopeMetric

/-! # Guard entries for `Obelisk.Readings.SlopeMetric`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/SlopeMetric.lean` -/

/--
info: def Obelisk.Slope.distanceSq : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → Obelisk.Pt α Θ → α :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p q : Obelisk.Pt α Θ) => (p.r - q.r) ^ 2 + (p.h - q.h) ^ 2
-/
#guard_msgs in
#print Obelisk.Slope.distanceSq

/--
info: 'Obelisk.Slope.isometry_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.isometry_iff

/--
info: Obelisk.Slope.isometry_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m k : α) (hm : 0 < m) (inv : m * k = 1) (θ : Θ) :
  (∀ (p q : Obelisk.Pt α Θ),
      Obelisk.Slope.distanceSq (Obelisk.Slope.slopeSwap m k p) (Obelisk.Slope.slopeSwap m k q) =
        Obelisk.Slope.distanceSq p q) ↔
    m = 1
-/
#guard_msgs in
#check Obelisk.Slope.isometry_iff

/--
info: def Obelisk.Slope.reflected : {α Θ : Type} → [Lean.Grind.CommRing α] → α → Obelisk.Pt α Θ → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (m : α) (p q : Obelisk.Pt α Θ) =>
  q.θ = p.θ ∧ p.r + q.r = m * (2 - p.h - q.h) ∧ -m * (p.r - q.r) + (p.h - q.h) = 0
-/
#guard_msgs in
#print Obelisk.Slope.reflected

/--
info: 'Obelisk.Slope.reflection_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.reflection_iff

/--
info: Obelisk.Slope.reflection_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m k : α) (hm : 0 < m) (inv : m * k = 1) (θ : Θ) :
  (∀ (p : Obelisk.Pt α Θ), Obelisk.Slope.reflected m p (Obelisk.Slope.slopeSwap m k p)) ↔ m = 1
-/
#guard_msgs in
#check Obelisk.Slope.reflection_iff

/--
info: 'Obelisk.Slope.projections_on_one_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.projections_on_one_line

/--
info: Obelisk.Slope.projections_on_one_line {α Θ : Type} [Lean.Grind.CommRing α] (m k : α) (inv : m * k = 1)
  (p : Obelisk.Pt α Θ) :
  k * (Obelisk.Slope.radial m p).r + (Obelisk.Slope.radial m p).h = 1 ∧
    k * (Obelisk.Slope.vertical k p).r + (Obelisk.Slope.vertical k p).h = 1
-/
#guard_msgs in
#check Obelisk.Slope.projections_on_one_line

/--
info: 'Obelisk.Slope.arms_orthogonal_any_slope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.arms_orthogonal_any_slope

/--
info: Obelisk.Slope.arms_orthogonal_any_slope {α Θ : Type} [Lean.Grind.CommRing α] (m k : α) (p : Obelisk.Pt α Θ) :
  (p.r - (Obelisk.Slope.radial m p).r) * (p.r - (Obelisk.Slope.vertical k p).r) +
      (p.h - (Obelisk.Slope.radial m p).h) * (p.h - (Obelisk.Slope.vertical k p).h) =
    0
-/
#guard_msgs in
#check Obelisk.Slope.arms_orthogonal_any_slope

/--
info: 'Obelisk.Slope.projections_at_unit_slope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.projections_at_unit_slope

/--
info: Obelisk.Slope.projections_at_unit_slope {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.Slope.radial 1 p = Obelisk.radialSetpoint p ∧ Obelisk.Slope.vertical 1 p = Obelisk.verticalSetpoint p
-/
#guard_msgs in
#check Obelisk.Slope.projections_at_unit_slope

/--
info: 'Obelisk.Slope.one_fortyfive_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.one_fortyfive_rule

/--
info: Obelisk.Slope.one_fortyfive_rule {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m k : α) (hm : 0 < m) (hk : 0 < k) (inv : m * k = 1) (θ : Θ) :
  ((∀ (p : Obelisk.Pt α Θ),
        Obelisk.Slope.cell m k p → p.r - (Obelisk.Slope.radial m p).r = p.h - (Obelisk.Slope.vertical k p).h) ↔
      m = 1) ∧
    ((∀ (p : Obelisk.Pt α Θ), Obelisk.Slope.cell m k p ↔ Obelisk.IsCell p) ↔ m = 1) ∧
      ((∀ (p q : Obelisk.Pt α Θ),
            Obelisk.Slope.distanceSq (Obelisk.Slope.slopeSwap m k p) (Obelisk.Slope.slopeSwap m k q) =
              Obelisk.Slope.distanceSq p q) ↔
          m = 1) ∧
        ((∀ (p : Obelisk.Pt α Θ), Obelisk.Slope.reflected m p (Obelisk.Slope.slopeSwap m k p)) ↔ m = 1)
-/
#guard_msgs in
#check Obelisk.Slope.one_fortyfive_rule

/--
info: def Obelisk.Slope.foldedRatio : {Θ : Type} → Rat → Obelisk.Pt Rat Θ → Rat :=
fun {Θ : Type} (k : Rat) (p : Obelisk.Pt Rat Θ) => min (1 - p.h) (k * p.r) / max (1 - p.h) (k * p.r)
-/
#guard_msgs in
#print Obelisk.Slope.foldedRatio

/--
info: 'Obelisk.Slope.slopeSwap_preserves_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.slopeSwap_preserves_ratio

/--
info: Obelisk.Slope.slopeSwap_preserves_ratio {Θ : Type} (m k : Rat) (inv : m * k = 1) (p : Obelisk.Pt Rat Θ) :
  Obelisk.Slope.foldedRatio k (Obelisk.Slope.slopeSwap m k p) = Obelisk.Slope.foldedRatio k p
-/
#guard_msgs in
#check Obelisk.Slope.slopeSwap_preserves_ratio

/--
info: def Obelisk.Slope.reflectLine : {Θ : Type} → Rat → Obelisk.Pt Rat Θ → Obelisk.Pt Rat Θ :=
fun {Θ : Type} (m : Rat) (p : Obelisk.Pt Rat Θ) =>
  have δ := (p.r - m * (1 - p.h)) / (1 + m ^ 2);
  { r := p.r - 2 * δ, θ := p.θ, h := p.h - 2 * m * δ }
-/
#guard_msgs in
#print Obelisk.Slope.reflectLine

/--
info: 'Obelisk.Slope.reflected_iff_eq_reflectLine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.reflected_iff_eq_reflectLine

/--
info: Obelisk.Slope.reflected_iff_eq_reflectLine {Θ : Type} (m : Rat) (p q : Obelisk.Pt Rat Θ) :
  Obelisk.Slope.reflected m p q ↔ q = Obelisk.Slope.reflectLine m p
-/
#guard_msgs in
#check Obelisk.Slope.reflected_iff_eq_reflectLine

/--
info: 'Obelisk.Slope.slopeSwap_eq_reflectLine_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.slopeSwap_eq_reflectLine_iff

/--
info: Obelisk.Slope.slopeSwap_eq_reflectLine_iff {Θ : Type} (m k : Rat) (hm : 0 < m) (inv : m * k = 1) (θ : Θ) :
  (∀ (p : Obelisk.Pt Rat Θ), Obelisk.Slope.slopeSwap m k p = Obelisk.Slope.reflectLine m p) ↔ m = 1
-/
#guard_msgs in
#check Obelisk.Slope.slopeSwap_eq_reflectLine_iff

/--
info: def Obelisk.Slope.signedSlice : Rat → Rat → Rat → Prop :=
fun (m r D : Rat) => 0 ≤ D ∧ -(m * D) ≤ r ∧ r ≤ m * D
-/
#guard_msgs in
#print Obelisk.Slope.signedSlice

/--
info: def Obelisk.Slope.dualSlice : Rat → Rat → Rat → Rat → Prop :=
fun (c m s E : Rat) => ∀ (r D : Rat), Obelisk.Slope.signedSlice m r D → 0 ≤ r * s + c * D * E
-/
#guard_msgs in
#print Obelisk.Slope.dualSlice

/--
info: 'Obelisk.Slope.cone_iff_signedSlice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.cone_iff_signedSlice

/--
info: Obelisk.Slope.cone_iff_signedSlice {Θ : Type} (m : Rat) (hm : 0 < m) (p : Obelisk.Pt Rat Θ) (hr : 0 ≤ p.r) :
  Obelisk.Slope.cone m p ↔ 0 ≤ p.h ∧ Obelisk.Slope.signedSlice m p.r (1 - p.h)
-/
#guard_msgs in
#check Obelisk.Slope.cone_iff_signedSlice

/--
info: 'Obelisk.Slope.dual_signed_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.dual_signed_slice

/--
info: Obelisk.Slope.dual_signed_slice (c m : Rat) (hc : 0 < c) (hm : 0 < m) (s E : Rat) :
  Obelisk.Slope.dualSlice c m s E ↔ Obelisk.Slope.signedSlice (c / m) s E
-/
#guard_msgs in
#check Obelisk.Slope.dual_signed_slice

/--
info: 'Obelisk.Slope.signed_slice_self_dual_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.signed_slice_self_dual_iff

/--
info: Obelisk.Slope.signed_slice_self_dual_iff (c m : Rat) (hc : 0 < c) (hm : 0 < m) :
  (∀ (r D : Rat), Obelisk.Slope.dualSlice c m r D ↔ Obelisk.Slope.signedSlice m r D) ↔ m ^ 2 = c
-/
#guard_msgs in
#check Obelisk.Slope.signed_slice_self_dual_iff

/--
info: 'Obelisk.Slope.euclidean_slice_self_dual_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.euclidean_slice_self_dual_iff

/--
info: Obelisk.Slope.euclidean_slice_self_dual_iff (m : Rat) (hm : 0 < m) :
  (∀ (r D : Rat), Obelisk.Slope.dualSlice 1 m r D ↔ Obelisk.Slope.signedSlice m r D) ↔ m = 1
-/
#guard_msgs in
#check Obelisk.Slope.euclidean_slice_self_dual_iff

/--
info: 'Obelisk.Slope.one_fortyfive_rule_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.one_fortyfive_rule_rat

/--
info: Obelisk.Slope.one_fortyfive_rule_rat {Θ : Type} (m : Rat) (hm : 0 < m) (θ : Θ) :
  ((∀ (p : Obelisk.Pt Rat Θ),
        Obelisk.Slope.cell m m⁻¹ p → p.r - (Obelisk.Slope.radial m p).r = p.h - (Obelisk.Slope.vertical m⁻¹ p).h) ↔
      m = 1) ∧
    ((∀ (p : Obelisk.Pt Rat Θ), Obelisk.Slope.slopeSwap m m⁻¹ p = Obelisk.Slope.reflectLine m p) ↔ m = 1) ∧
      ((∀ (r D : Rat), Obelisk.Slope.dualSlice 1 m r D ↔ Obelisk.Slope.signedSlice m r D) ↔ m = 1)
-/
#guard_msgs in
#check Obelisk.Slope.one_fortyfive_rule_rat
