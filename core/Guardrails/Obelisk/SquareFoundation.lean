import Obelisk.SquareFoundation

/-! # Guard entries for `Obelisk.SquareFoundation`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.SquareFoundation — `core/Obelisk/SquareFoundation.lean` -/

/--
info: def Obelisk.SquareFoundation.IsSquare : {α : Type} → [Lean.Grind.CommRing α] → α → Prop :=
fun {α : Type} [Lean.Grind.CommRing α] (a : α) => ∃ (s : α), a = s * s
-/
#guard_msgs in
#print Obelisk.SquareFoundation.IsSquare

/--
info: def Obelisk.SquareFoundation.disc : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → α :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) =>
  Obelisk.ThreeOrders.y p * Obelisk.ThreeOrders.y p - Obelisk.ThreeOrders.x p * Obelisk.ThreeOrders.x p
-/
#guard_msgs in
#print Obelisk.SquareFoundation.disc

/--
info: def Obelisk.SquareFoundation.meridianForm : {α Θ : Type} →
  [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → Obelisk.ExteriorField.Port α → α :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) (w : Obelisk.ExteriorField.Port α) =>
  (Obelisk.ThreeOrders.y p + Obelisk.ThreeOrders.x p) * (w.u * w.u) -
    (Obelisk.ThreeOrders.y p - Obelisk.ThreeOrders.x p) * (w.v * w.v)
-/
#guard_msgs in
#print Obelisk.SquareFoundation.meridianForm

/--
info: def Obelisk.SquareFoundation.HasMeridianPort : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) =>
  ∃ (w : Obelisk.ExteriorField.Port α),
    Obelisk.ExteriorField.IsDirection w ∧ Obelisk.SquareFoundation.meridianForm p w = 0
-/
#guard_msgs in
#print Obelisk.SquareFoundation.HasMeridianPort

/--
info: def Obelisk.SquareFoundation.OnNullLocus : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) => Obelisk.SquareFoundation.disc p = 0
-/
#guard_msgs in
#print Obelisk.SquareFoundation.OnNullLocus

/--
info: def Obelisk.SquareFoundation.flipNappe : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → Obelisk.Pt α Θ :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) => { r := -p.r, θ := p.θ, h := 2 - p.h }
-/
#guard_msgs in
#print Obelisk.SquareFoundation.flipNappe

/--
info: @[reducible] def Obelisk.SquareFoundation.GradedPt : Type → Type → Type :=
fun (α Θ : Type) => Obelisk.Pt α Θ × Bool
-/
#guard_msgs in
#print Obelisk.SquareFoundation.GradedPt

/--
info: def Obelisk.SquareFoundation.flipGraded : {α Θ : Type} →
  [Lean.Grind.CommRing α] → Obelisk.SquareFoundation.GradedPt α Θ → Obelisk.SquareFoundation.GradedPt α Θ :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (q : Obelisk.SquareFoundation.GradedPt α Θ) =>
  (Obelisk.SquareFoundation.flipNappe q.fst, !q.snd)
-/
#guard_msgs in
#print Obelisk.SquareFoundation.flipGraded

/--
info: 'Obelisk.SquareFoundation.disc_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.disc_factor

/--
info: Obelisk.SquareFoundation.disc_factor {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.SquareFoundation.disc p =
    (Obelisk.ThreeOrders.y p - Obelisk.ThreeOrders.x p) * (Obelisk.ThreeOrders.y p + Obelisk.ThreeOrders.x p)
-/
#guard_msgs in
#check Obelisk.SquareFoundation.disc_factor

/--
info: 'Obelisk.SquareFoundation.disc_eq_coords' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.disc_eq_coords

/--
info: Obelisk.SquareFoundation.disc_eq_coords {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.SquareFoundation.disc p = p.r * p.r - (1 - p.h) * (1 - p.h)
-/
#guard_msgs in
#check Obelisk.SquareFoundation.disc_eq_coords

/--
info: 'Obelisk.SquareFoundation.disc_apex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.disc_apex

/--
info: Obelisk.SquareFoundation.disc_apex {α Θ : Type} [Lean.Grind.CommRing α] (θ : Θ) :
  Obelisk.ThreeOrders.x (Obelisk.apex θ) = 0 ∧
    Obelisk.ThreeOrders.y (Obelisk.apex θ) = 0 ∧ Obelisk.SquareFoundation.disc (Obelisk.apex θ) = 0
-/
#guard_msgs in
#check Obelisk.SquareFoundation.disc_apex

/--
info: 'Obelisk.SquareFoundation.setpoints_on_nullLocus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.setpoints_on_nullLocus

/--
info: Obelisk.SquareFoundation.setpoints_on_nullLocus {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.SquareFoundation.OnNullLocus (Obelisk.radialSetpoint p) ∧
    Obelisk.SquareFoundation.OnNullLocus (Obelisk.verticalSetpoint p)
-/
#guard_msgs in
#check Obelisk.SquareFoundation.setpoints_on_nullLocus

/--
info: 'Obelisk.SquareFoundation.disc_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.disc_contract

/--
info: Obelisk.SquareFoundation.disc_contract {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (p : Obelisk.Pt α Θ) :
  Obelisk.SquareFoundation.disc (Obelisk.contract c p) = c * c * Obelisk.SquareFoundation.disc p ∧
    (Obelisk.SquareFoundation.IsSquare (Obelisk.SquareFoundation.disc p) →
      Obelisk.SquareFoundation.IsSquare (Obelisk.SquareFoundation.disc (Obelisk.contract c p)))
-/
#guard_msgs in
#check Obelisk.SquareFoundation.disc_contract

/--
info: 'Obelisk.SquareFoundation.flipNappe_arms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.flipNappe_arms

/--
info: Obelisk.SquareFoundation.flipNappe_arms {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.ThreeOrders.x (Obelisk.SquareFoundation.flipNappe p) = -Obelisk.ThreeOrders.x p ∧
    Obelisk.ThreeOrders.y (Obelisk.SquareFoundation.flipNappe p) = -Obelisk.ThreeOrders.y p ∧
      Obelisk.SquareFoundation.flipNappe (Obelisk.SquareFoundation.flipNappe p) = p
-/
#guard_msgs in
#check Obelisk.SquareFoundation.flipNappe_arms

/--
info: 'Obelisk.SquareFoundation.nappe_invisible_rung0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.nappe_invisible_rung0

/--
info: Obelisk.SquareFoundation.nappe_invisible_rung0 {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.SquareFoundation.disc (Obelisk.SquareFoundation.flipNappe p) = Obelisk.SquareFoundation.disc p ∧
    (∀ (w : Obelisk.ExteriorField.Port α),
        Obelisk.SquareFoundation.meridianForm (Obelisk.SquareFoundation.flipNappe p) w =
          -Obelisk.SquareFoundation.meridianForm p w) ∧
      (Obelisk.SquareFoundation.HasMeridianPort (Obelisk.SquareFoundation.flipNappe p) ↔
          Obelisk.SquareFoundation.HasMeridianPort p) ∧
        ∀ (b : Bool), Obelisk.SquareFoundation.flipGraded (p, b) ≠ (p, b)
-/
#guard_msgs in
#check Obelisk.SquareFoundation.nappe_invisible_rung0

/--
info: 'Obelisk.SquareFoundation.hasMeridianPort_iff_isSquare' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.hasMeridianPort_iff_isSquare

/--
info: Obelisk.SquareFoundation.hasMeridianPort_iff_isSquare {F Θ : Type} [Lean.Grind.Field F] (p : Obelisk.Pt F Θ) :
  Obelisk.SquareFoundation.HasMeridianPort p ↔ Obelisk.SquareFoundation.IsSquare (Obelisk.SquareFoundation.disc p)
-/
#guard_msgs in
#check Obelisk.SquareFoundation.hasMeridianPort_iff_isSquare

/--
info: 'Obelisk.SquareFoundation.squares_sub_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.squares_sub_nonneg

/--
info: Obelisk.SquareFoundation.squares_sub_nonneg {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (a : α) (ha : Obelisk.SquareFoundation.IsSquare a) : 0 ≤ a
-/
#guard_msgs in
#check Obelisk.SquareFoundation.squares_sub_nonneg

/--
info: 'Obelisk.SquareFoundation.inInterior_iff_disc_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.inInterior_iff_disc_neg

/--
info: Obelisk.SquareFoundation.inInterior_iff_disc_neg {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.InInterior p ↔
    0 < Obelisk.ThreeOrders.x p ∧
      Obelisk.ThreeOrders.x p ≤ 1 ∧ 0 ≤ Obelisk.ThreeOrders.y p ∧ Obelisk.SquareFoundation.disc p < 0
-/
#guard_msgs in
#check Obelisk.SquareFoundation.inInterior_iff_disc_neg

/--
info: 'Obelisk.SquareFoundation.onLateralInterface_iff_disc_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.onLateralInterface_iff_disc_zero

/--
info: Obelisk.SquareFoundation.onLateralInterface_iff_disc_zero {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.OnLateralInterface p ↔
    0 < Obelisk.ThreeOrders.x p ∧
      Obelisk.ThreeOrders.x p ≤ 1 ∧ 0 ≤ Obelisk.ThreeOrders.y p ∧ Obelisk.SquareFoundation.disc p = 0
-/
#guard_msgs in
#check Obelisk.SquareFoundation.onLateralInterface_iff_disc_zero

/--
info: 'Obelisk.SquareFoundation.isExteriorSite_iff_disc_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.isExteriorSite_iff_disc_nonneg

/--
info: Obelisk.SquareFoundation.isExteriorSite_iff_disc_nonneg {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.IsExteriorSite p ↔
    0 < Obelisk.ThreeOrders.x p ∧
      Obelisk.ThreeOrders.x p ≤ 1 ∧ 0 ≤ Obelisk.ThreeOrders.y p ∧ 0 ≤ Obelisk.SquareFoundation.disc p
-/
#guard_msgs in
#check Obelisk.SquareFoundation.isExteriorSite_iff_disc_nonneg

/--
info: 'Obelisk.SquareFoundation.isCell_iff_disc_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.isCell_iff_disc_nonneg

/--
info: Obelisk.SquareFoundation.isCell_iff_disc_nonneg {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.IsCell p ↔
    0 < Obelisk.ThreeOrders.x p ∧
      0 ≤ Obelisk.ThreeOrders.y p ∧ Obelisk.ThreeOrders.y p ≤ 1 ∧ 0 ≤ Obelisk.SquareFoundation.disc p
-/
#guard_msgs in
#check Obelisk.SquareFoundation.isCell_iff_disc_nonneg

/--
info: 'Obelisk.SquareFoundation.interior_not_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.interior_not_square

/--
info: Obelisk.SquareFoundation.interior_not_square {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) (hi : Obelisk.InInterior p) :
  ¬Obelisk.SquareFoundation.IsSquare (Obelisk.SquareFoundation.disc p)
-/
#guard_msgs in
#check Obelisk.SquareFoundation.interior_not_square

/--
info: 'Obelisk.SquareFoundation.order_separates_nappes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.order_separates_nappes

/--
info: Obelisk.SquareFoundation.order_separates_nappes {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) (hc : Obelisk.InCone p)
  (hne : p ≠ Obelisk.apex p.θ) : ¬Obelisk.InCone (Obelisk.SquareFoundation.flipNappe p)
-/
#guard_msgs in
#check Obelisk.SquareFoundation.order_separates_nappes

/--
info: 'Obelisk.SquareFoundation.no_order_when_neg_one_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.no_order_when_neg_one_square

/--
info: Obelisk.SquareFoundation.no_order_when_neg_one_square {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (h10 : 1 ≠ 0)
  (hm1 : Obelisk.SquareFoundation.IsSquare (-1)) : False
-/
#guard_msgs in
#check Obelisk.SquareFoundation.no_order_when_neg_one_square

/--
info: 'Obelisk.SquareFoundation.interior_no_meridianPort' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.interior_no_meridianPort

/--
info: Obelisk.SquareFoundation.interior_no_meridianPort {F Θ : Type} [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F] (p : Obelisk.Pt F Θ) (hi : Obelisk.InInterior p) :
  ¬Obelisk.SquareFoundation.HasMeridianPort p
-/
#guard_msgs in
#check Obelisk.SquareFoundation.interior_no_meridianPort

/--
info: 'Obelisk.SquareFoundation.euclidean_cell_has_port' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.euclidean_cell_has_port

/--
info: Obelisk.SquareFoundation.euclidean_cell_has_port {F Θ : Type} [Lean.Grind.Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F] (hE : ∀ (a : F), 0 ≤ a → Obelisk.SquareFoundation.IsSquare a)
  (p : Obelisk.Pt F Θ) (hc : Obelisk.IsCell p) : Obelisk.SquareFoundation.HasMeridianPort p
-/
#guard_msgs in
#check Obelisk.SquareFoundation.euclidean_cell_has_port

/--
info: 'Obelisk.SquareFoundation.euclidean_exterior_iff_port' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.euclidean_exterior_iff_port

/--
info: Obelisk.SquareFoundation.euclidean_exterior_iff_port {F Θ : Type} [Lean.Grind.Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
  (hE : ∀ (a : F), 0 ≤ a → Obelisk.SquareFoundation.IsSquare a) (p : Obelisk.Pt F Θ) :
  Obelisk.IsExteriorSite p ↔
    0 < Obelisk.ThreeOrders.x p ∧
      Obelisk.ThreeOrders.x p ≤ 1 ∧ 0 ≤ Obelisk.ThreeOrders.y p ∧ Obelisk.SquareFoundation.HasMeridianPort p
-/
#guard_msgs in
#check Obelisk.SquareFoundation.euclidean_exterior_iff_port

/--
info: def Obelisk.SquareFoundation.pythagoreanCell : Obelisk.Pt Rat Unit :=
{ r := 5 / 6, θ := (), h := 1 / 2 }
-/
#guard_msgs in
#print Obelisk.SquareFoundation.pythagoreanCell

/--
info: 'Obelisk.SquareFoundation.rat_cell_port_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.rat_cell_port_split

/--
info: Obelisk.SquareFoundation.rat_cell_port_split :
  Obelisk.IsCell Obelisk.sampleCell ∧
    0 < Obelisk.SquareFoundation.disc Obelisk.sampleCell ∧
      ¬Obelisk.SquareFoundation.HasMeridianPort Obelisk.sampleCell ∧
        Obelisk.IsCell Obelisk.SquareFoundation.pythagoreanCell ∧
          0 < Obelisk.SquareFoundation.disc Obelisk.SquareFoundation.pythagoreanCell ∧
            Obelisk.SquareFoundation.HasMeridianPort Obelisk.SquareFoundation.pythagoreanCell
-/
#guard_msgs in
#check Obelisk.SquareFoundation.rat_cell_port_split

/--
info: structure Obelisk.SquareFoundation.RingZi : Type
number of parameters: 0
fields:
  Obelisk.SquareFoundation.RingZi.re : Int
  Obelisk.SquareFoundation.RingZi.im : Int
constructor:
  Obelisk.SquareFoundation.RingZi.mk (re im : Int) : Obelisk.SquareFoundation.RingZi
-/
#guard_msgs in
#print Obelisk.SquareFoundation.RingZi

/--
info: def Obelisk.SquareFoundation.RingZi.iUnit : Obelisk.SquareFoundation.RingZi :=
{ re := 0, im := 1 }
-/
#guard_msgs in
#print Obelisk.SquareFoundation.RingZi.iUnit

/--
info: def Obelisk.SquareFoundation.RingZi.powZi : Nat → Obelisk.SquareFoundation.RingZi → Obelisk.SquareFoundation.RingZi :=
fun (x : Nat) (x_1 : Obelisk.SquareFoundation.RingZi) =>
  Nat.brecOn (motive := fun (x : Nat) => Obelisk.SquareFoundation.RingZi → Obelisk.SquareFoundation.RingZi) x
    Obelisk.SquareFoundation.RingZi.powZi._f x_1
-/
#guard_msgs in
#print Obelisk.SquareFoundation.RingZi.powZi

/--
info: 'Obelisk.SquareFoundation.RingZi.add_re' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.RingZi.add_re

/--
info: Obelisk.SquareFoundation.RingZi.add_re (a b : Obelisk.SquareFoundation.RingZi) : (a + b).re = a.re + b.re
-/
#guard_msgs in
#check Obelisk.SquareFoundation.RingZi.add_re

/--
info: 'Obelisk.SquareFoundation.RingZi.add_im' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.RingZi.add_im

/--
info: Obelisk.SquareFoundation.RingZi.add_im (a b : Obelisk.SquareFoundation.RingZi) : (a + b).im = a.im + b.im
-/
#guard_msgs in
#check Obelisk.SquareFoundation.RingZi.add_im

/--
info: 'Obelisk.SquareFoundation.RingZi.sub_re' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.RingZi.sub_re

/--
info: Obelisk.SquareFoundation.RingZi.sub_re (a b : Obelisk.SquareFoundation.RingZi) : (a - b).re = a.re - b.re
-/
#guard_msgs in
#check Obelisk.SquareFoundation.RingZi.sub_re

/--
info: 'Obelisk.SquareFoundation.RingZi.sub_im' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.RingZi.sub_im

/--
info: Obelisk.SquareFoundation.RingZi.sub_im (a b : Obelisk.SquareFoundation.RingZi) : (a - b).im = a.im - b.im
-/
#guard_msgs in
#check Obelisk.SquareFoundation.RingZi.sub_im

/--
info: 'Obelisk.SquareFoundation.RingZi.neg_re' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.RingZi.neg_re

/--
info: Obelisk.SquareFoundation.RingZi.neg_re (a : Obelisk.SquareFoundation.RingZi) : (-a).re = -a.re
-/
#guard_msgs in
#check Obelisk.SquareFoundation.RingZi.neg_re

/--
info: 'Obelisk.SquareFoundation.RingZi.neg_im' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.RingZi.neg_im

/--
info: Obelisk.SquareFoundation.RingZi.neg_im (a : Obelisk.SquareFoundation.RingZi) : (-a).im = -a.im
-/
#guard_msgs in
#check Obelisk.SquareFoundation.RingZi.neg_im

/--
info: 'Obelisk.SquareFoundation.RingZi.mul_re' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.RingZi.mul_re

/--
info: Obelisk.SquareFoundation.RingZi.mul_re (a b : Obelisk.SquareFoundation.RingZi) : (a * b).re = a.re * b.re - a.im * b.im
-/
#guard_msgs in
#check Obelisk.SquareFoundation.RingZi.mul_re

/--
info: 'Obelisk.SquareFoundation.RingZi.mul_im' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.RingZi.mul_im

/--
info: Obelisk.SquareFoundation.RingZi.mul_im (a b : Obelisk.SquareFoundation.RingZi) : (a * b).im = a.re * b.im + a.im * b.re
-/
#guard_msgs in
#check Obelisk.SquareFoundation.RingZi.mul_im

/--
info: 'Obelisk.SquareFoundation.RingZi.ofNat_re' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.RingZi.ofNat_re

/--
info: Obelisk.SquareFoundation.RingZi.ofNat_re (n : Nat) : Obelisk.SquareFoundation.RingZi.re (OfNat.ofNat n) = (↑n : Int)
-/
#guard_msgs in
#check Obelisk.SquareFoundation.RingZi.ofNat_re

/--
info: 'Obelisk.SquareFoundation.RingZi.ofNat_im' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.RingZi.ofNat_im

/--
info: Obelisk.SquareFoundation.RingZi.ofNat_im (n : Nat) : Obelisk.SquareFoundation.RingZi.im (OfNat.ofNat n) = 0
-/
#guard_msgs in
#check Obelisk.SquareFoundation.RingZi.ofNat_im

/--
info: 'Obelisk.SquareFoundation.RingZi.zero_re' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.RingZi.zero_re

/--
info: Obelisk.SquareFoundation.RingZi.zero_re : Obelisk.SquareFoundation.RingZi.re 0 = 0
-/
#guard_msgs in
#check Obelisk.SquareFoundation.RingZi.zero_re

/--
info: 'Obelisk.SquareFoundation.RingZi.zero_im' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.RingZi.zero_im

/--
info: Obelisk.SquareFoundation.RingZi.zero_im : Obelisk.SquareFoundation.RingZi.im 0 = 0
-/
#guard_msgs in
#check Obelisk.SquareFoundation.RingZi.zero_im

/--
info: 'Obelisk.SquareFoundation.RingZi.one_re' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.RingZi.one_re

/--
info: Obelisk.SquareFoundation.RingZi.one_re : Obelisk.SquareFoundation.RingZi.re 1 = 1
-/
#guard_msgs in
#check Obelisk.SquareFoundation.RingZi.one_re

/--
info: 'Obelisk.SquareFoundation.RingZi.one_im' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.RingZi.one_im

/--
info: Obelisk.SquareFoundation.RingZi.one_im : Obelisk.SquareFoundation.RingZi.im 1 = 0
-/
#guard_msgs in
#check Obelisk.SquareFoundation.RingZi.one_im

/--
info: 'Obelisk.SquareFoundation.RingZi.natCast_re' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.RingZi.natCast_re

/--
info: Obelisk.SquareFoundation.RingZi.natCast_re (n : Nat) : (↑n : Obelisk.SquareFoundation.RingZi).re = (↑n : Int)
-/
#guard_msgs in
#check Obelisk.SquareFoundation.RingZi.natCast_re

/--
info: 'Obelisk.SquareFoundation.RingZi.natCast_im' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.RingZi.natCast_im

/--
info: Obelisk.SquareFoundation.RingZi.natCast_im (n : Nat) : (↑n : Obelisk.SquareFoundation.RingZi).im = 0
-/
#guard_msgs in
#check Obelisk.SquareFoundation.RingZi.natCast_im

/--
info: 'Obelisk.SquareFoundation.RingZi.intCast_re' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.RingZi.intCast_re

/--
info: Obelisk.SquareFoundation.RingZi.intCast_re (z : Int) : (↑z : Obelisk.SquareFoundation.RingZi).re = z
-/
#guard_msgs in
#check Obelisk.SquareFoundation.RingZi.intCast_re

/--
info: 'Obelisk.SquareFoundation.RingZi.intCast_im' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.RingZi.intCast_im

/--
info: Obelisk.SquareFoundation.RingZi.intCast_im (z : Int) : (↑z : Obelisk.SquareFoundation.RingZi).im = 0
-/
#guard_msgs in
#check Obelisk.SquareFoundation.RingZi.intCast_im

/--
info: def Obelisk.SquareFoundation.ziAxisPt : Obelisk.Pt Obelisk.SquareFoundation.RingZi Unit :=
{ r := 0, θ := (), h := 0 }
-/
#guard_msgs in
#print Obelisk.SquareFoundation.ziAxisPt

/--
info: 'Obelisk.SquareFoundation.zi_rung0_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SquareFoundation.zi_rung0_witness

/--
info: Obelisk.SquareFoundation.zi_rung0_witness :
  Obelisk.SquareFoundation.IsSquare (-1) ∧
    1 ≠ 0 ∧
      Obelisk.SquareFoundation.OnNullLocus (Obelisk.radialSetpoint Obelisk.SquareFoundation.ziAxisPt) ∧
        Obelisk.SquareFoundation.disc Obelisk.SquareFoundation.ziAxisPt = -1 ∧
          Obelisk.SquareFoundation.HasMeridianPort Obelisk.SquareFoundation.ziAxisPt
-/
#guard_msgs in
#check Obelisk.SquareFoundation.zi_rung0_witness
