import Obelisk.Readings.Hierarchy

/-! # Guard entries for `Obelisk.Readings.Hierarchy`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/Hierarchy.lean` -/

/--
info: def Obelisk.RingWeighted : (H : Type) →
  {α : Type} → [inst : Lean.Grind.CommRing α] → [inst_1 : LE α] → [Obelisk.WeightedHost H α] → Prop :=
fun (H : Type) {α : Type} [Lean.Grind.CommRing α] [LE α] [Obelisk.WeightedHost H α] =>
  ∀ (p : H), Obelisk.WeightedHost.weight p = Obelisk.PairSpace.depthY p
-/
#guard_msgs in
#print Obelisk.RingWeighted

/--
info: def Obelisk.UniformWeighted : (H : Type) →
  {α : Type} → [inst : Lean.Grind.CommRing α] → [inst_1 : LE α] → [Obelisk.WeightedHost H α] → Prop :=
fun (H : Type) {α : Type} [Lean.Grind.CommRing α] [LE α] [Obelisk.WeightedHost H α] =>
  ∀ (p q : H), Obelisk.WeightedHost.weight p = Obelisk.WeightedHost.weight q
-/
#guard_msgs in
#print Obelisk.UniformWeighted

/--
info: def Obelisk.pairDeparture : {H α : Type} →
  [inst : Lean.Grind.CommRing α] → [inst_1 : LE α] → [Obelisk.PairSpace H α] → H → α :=
fun {H α : Type} [Lean.Grind.CommRing α] [LE α] [Obelisk.PairSpace H α] (p : H) =>
  Obelisk.PairSpace.depthY p - Obelisk.PairSpace.depthX p
-/
#guard_msgs in
#print Obelisk.pairDeparture

/--
info: 'Obelisk.meridional_partner_departure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.meridional_partner_departure

/--
info: Obelisk.meridional_partner_departure {H α : Type} [Lean.Grind.CommRing α] [LE α] [Obelisk.Meridional2D H α] (p : H) :
  Obelisk.pairDeparture (Obelisk.Meridional2D.partner p) = -Obelisk.pairDeparture p
-/
#guard_msgs in
#check Obelisk.meridional_partner_departure

/--
info: 'Obelisk.pairDeparture_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.pairDeparture_nonneg

/--
info: Obelisk.pairDeparture_nonneg {H α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] [Obelisk.PairSpace H α] (p : H)
  (hp : Obelisk.PairSpace.Admissible p) : 0 ≤ Obelisk.pairDeparture p
-/
#guard_msgs in
#check Obelisk.pairDeparture_nonneg

/--
info: 'Obelisk.pt_ringWeighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.pt_ringWeighted

/--
info: Obelisk.pt_ringWeighted {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] : Obelisk.RingWeighted (Obelisk.Pt α Θ)
-/
#guard_msgs in
#check Obelisk.pt_ringWeighted

/--
info: 'Obelisk.flat_uniformWeighted' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.flat_uniformWeighted

/--
info: Obelisk.flat_uniformWeighted {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] :
  Obelisk.UniformWeighted (Obelisk.FlatMeridianPt α)
-/
#guard_msgs in
#check Obelisk.flat_uniformWeighted

/--
info: 'Obelisk.flat_not_ringWeighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.flat_not_ringWeighted

/--
info: Obelisk.flat_not_ringWeighted : ¬Obelisk.RingWeighted (Obelisk.FlatMeridianPt Rat)
-/
#guard_msgs in
#check Obelisk.flat_not_ringWeighted

/-! ## Obelisk.Readings.Hierarchy — `Obelisk/Readings/Hierarchy.lean` -/

/--
info: class Obelisk.PairSpace (H : Type) (α : outParam Type) [Lean.Grind.CommRing α] [LE α] : Type
number of parameters: 4
fields:
  Obelisk.PairSpace.depthX : H → α
  Obelisk.PairSpace.depthY : H → α
  Obelisk.PairSpace.Admissible : H → Prop
  Obelisk.PairSpace.admissible_ordered : ∀ (p : H),
      Obelisk.PairSpace.Admissible p → Obelisk.PairSpace.depthX p ≤ Obelisk.PairSpace.depthY p
constructor:
  Obelisk.PairSpace.mk {H : Type} {α : outParam Type} [Lean.Grind.CommRing α] [LE α] (depthX depthY : H → α)
    (Admissible : H → Prop) (admissible_ordered : ∀ (p : H), Admissible p → depthX p ≤ depthY p) : Obelisk.PairSpace H α
-/
#guard_msgs in
#print Obelisk.PairSpace

/--
info: class Obelisk.Meridional2D (H : Type) (α : outParam Type) [Lean.Grind.CommRing α] [LE α] : Type
number of parameters: 4
parents:
  Obelisk.Meridional2D.toPairSpace : Obelisk.PairSpace H α
fields:
  Obelisk.PairSpace.depthX : H → α
  Obelisk.PairSpace.depthY : H → α
  Obelisk.PairSpace.Admissible : H → Prop
  Obelisk.PairSpace.admissible_ordered : ∀ (p : H),
      Obelisk.PairSpace.Admissible p → Obelisk.PairSpace.depthX p ≤ Obelisk.PairSpace.depthY p
  Obelisk.Meridional2D.partner : H → H
  Obelisk.Meridional2D.partner_involutive : ∀ (p : H), Obelisk.Meridional2D.partner (Obelisk.Meridional2D.partner p) = p
  Obelisk.Meridional2D.partner_swaps_depths : ∀ (p : H),
      Obelisk.PairSpace.depthX (Obelisk.Meridional2D.partner p) = Obelisk.PairSpace.depthY p ∧
        Obelisk.PairSpace.depthY (Obelisk.Meridional2D.partner p) = Obelisk.PairSpace.depthX p
constructor:
  Obelisk.Meridional2D.mk {H : Type} {α : outParam Type} [Lean.Grind.CommRing α] [LE α]
    [toPairSpace : Obelisk.PairSpace H α] (partner : H → H) (partner_involutive : ∀ (p : H), partner (partner p) = p)
    (partner_swaps_depths :
      ∀ (p : H),
        Obelisk.PairSpace.depthX (partner p) = Obelisk.PairSpace.depthY p ∧
          Obelisk.PairSpace.depthY (partner p) = Obelisk.PairSpace.depthX p) :
    Obelisk.Meridional2D H α
field notation resolution order:
  Obelisk.Meridional2D, Obelisk.PairSpace
-/
#guard_msgs in
#print Obelisk.Meridional2D

/--
info: class Obelisk.WeightedHost (H : Type) (α : outParam Type) [Lean.Grind.CommRing α] [LE α] : Type
number of parameters: 4
parents:
  Obelisk.WeightedHost.toMeridional2D : Obelisk.Meridional2D H α
fields:
  Obelisk.PairSpace.depthX : H → α
  Obelisk.PairSpace.depthY : H → α
  Obelisk.PairSpace.Admissible : H → Prop
  Obelisk.PairSpace.admissible_ordered : ∀ (p : H),
      Obelisk.PairSpace.Admissible p → Obelisk.PairSpace.depthX p ≤ Obelisk.PairSpace.depthY p
  Obelisk.Meridional2D.partner : H → H
  Obelisk.Meridional2D.partner_involutive : ∀ (p : H), Obelisk.Meridional2D.partner (Obelisk.Meridional2D.partner p) = p
  Obelisk.Meridional2D.partner_swaps_depths : ∀ (p : H),
      Obelisk.PairSpace.depthX (Obelisk.Meridional2D.partner p) = Obelisk.PairSpace.depthY p ∧
        Obelisk.PairSpace.depthY (Obelisk.Meridional2D.partner p) = Obelisk.PairSpace.depthX p
  Obelisk.WeightedHost.weight : H → α
constructor:
  Obelisk.WeightedHost.mk {H : Type} {α : outParam Type} [Lean.Grind.CommRing α] [LE α]
    [toMeridional2D : Obelisk.Meridional2D H α] (weight : H → α) : Obelisk.WeightedHost H α
field notation resolution order:
  Obelisk.WeightedHost, Obelisk.Meridional2D, Obelisk.PairSpace
-/
#guard_msgs in
#print Obelisk.WeightedHost

/--
info: structure Obelisk.FlatMeridianPt (α : Type) : Type
number of parameters: 1
fields:
  Obelisk.FlatMeridianPt.x : α
  Obelisk.FlatMeridianPt.y : α
constructor:
  Obelisk.FlatMeridianPt.mk {α : Type} (x y : α) : Obelisk.FlatMeridianPt α
-/
#guard_msgs in
#print Obelisk.FlatMeridianPt
