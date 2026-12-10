import Obelisk.Readings.Games.Swap

/-! # Guard entries for `Obelisk.Readings.Games.Swap`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Games.Swap — `Obelisk/Readings/Games/Swap.lean` -/

/--
info: def Obelisk.Games.verticalPayoff : {α Θ β : Type} →
  [Lean.Grind.CommRing α] → Obelisk.SwapFields.Field α Θ β → Obelisk.SwapFields.Field α Θ β :=
fun {α Θ β : Type} [Lean.Grind.CommRing α] (F : Obelisk.SwapFields.Field α Θ β) (p : Obelisk.Pt α Θ) =>
  F (Obelisk.swap p)
-/
#guard_msgs in
#print Obelisk.Games.verticalPayoff

/--
info: def Obelisk.Games.FieldZeroSum : {α Θ β : Type} →
  [Lean.Grind.CommRing α] → [Lean.Grind.CommRing β] → Obelisk.SwapFields.Field α Θ β → Prop :=
fun {α Θ β : Type} [Lean.Grind.CommRing α] [Lean.Grind.CommRing β] (F : Obelisk.SwapFields.Field α Θ β) =>
  ∀ (p : Obelisk.Pt α Θ), F p + Obelisk.Games.verticalPayoff F p = 0
-/
#guard_msgs in
#print Obelisk.Games.FieldZeroSum

/--
info: def Obelisk.Games.FieldCommonInterest : {α Θ β : Type} →
  [Lean.Grind.CommRing α] → Obelisk.SwapFields.Field α Θ β → Prop :=
fun {α Θ β : Type} [Lean.Grind.CommRing α] (F : Obelisk.SwapFields.Field α Θ β) =>
  ∀ (p : Obelisk.Pt α Θ), F p = Obelisk.Games.verticalPayoff F p
-/
#guard_msgs in
#print Obelisk.Games.FieldCommonInterest

/--
info: 'Obelisk.Games.zeroSum_iff_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.zeroSum_iff_odd

/--
info: Obelisk.Games.zeroSum_iff_odd {α Θ β : Type} [Lean.Grind.CommRing α] [Lean.Grind.CommRing β]
  (F : Obelisk.SwapFields.Field α Θ β) : Obelisk.Games.FieldZeroSum F ↔ Obelisk.SwapFields.Odd F
-/
#guard_msgs in
#check Obelisk.Games.zeroSum_iff_odd

/--
info: 'Obelisk.Games.commonInterest_iff_even' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Games.commonInterest_iff_even

/--
info: Obelisk.Games.commonInterest_iff_even {α Θ β : Type} [Lean.Grind.CommRing α] (F : Obelisk.SwapFields.Field α Θ β) :
  Obelisk.Games.FieldCommonInterest F ↔ Obelisk.SwapFields.Even F
-/
#guard_msgs in
#check Obelisk.Games.commonInterest_iff_even

/--
info: 'Obelisk.Games.split_game' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.split_game

/--
info: Obelisk.Games.split_game {α Θ β : Type} [Lean.Grind.CommRing α] [Lean.Grind.CommRing β]
  (F : Obelisk.SwapFields.Field α Θ β) :
  Obelisk.Games.FieldCommonInterest (Obelisk.SwapFields.evenPart F) ∧
    Obelisk.Games.FieldZeroSum (Obelisk.SwapFields.oddPart F) ∧
      ∀ (p : Obelisk.Pt α Θ), 2 * F p = Obelisk.SwapFields.evenPart F p + Obelisk.SwapFields.oddPart F p
-/
#guard_msgs in
#check Obelisk.Games.split_game

/--
info: 'Obelisk.Games.split_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.split_unique

/--
info: Obelisk.Games.split_unique {α Θ β : Type} [Lean.Grind.CommRing α] [Lean.Grind.CommRing β]
  [Lean.Grind.NoNatZeroDivisors β] (F E O : Obelisk.SwapFields.Field α Θ β) (hE : Obelisk.Games.FieldCommonInterest E)
  (hO : Obelisk.Games.FieldZeroSum O) (h : ∀ (p : Obelisk.Pt α Θ), 2 * F p = E p + O p) (p : Obelisk.Pt α Θ) :
  E p = Obelisk.SwapFields.evenPart F p ∧ O p = Obelisk.SwapFields.oddPart F p
-/
#guard_msgs in
#check Obelisk.Games.split_unique

/--
info: 'Obelisk.Games.zeroSum_draw_on_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.zeroSum_draw_on_boundary

/--
info: Obelisk.Games.zeroSum_draw_on_boundary {α Θ β : Type} [Lean.Grind.CommRing α] [Lean.Grind.CommRing β]
  [Lean.Grind.NoNatZeroDivisors β] (F : Obelisk.SwapFields.Field α Θ β) (h : Obelisk.Games.FieldZeroSum F)
  (p : Obelisk.Pt α Θ) (hp : Obelisk.ThreeOrders.x p = Obelisk.ThreeOrders.y p) : F p = 0
-/
#guard_msgs in
#check Obelisk.Games.zeroSum_draw_on_boundary

/--
info: def Obelisk.Games.ofTable : {α Θ β : Type} →
  [Lean.Grind.CommRing α] → Obelisk.Games.Table α β → Obelisk.SwapFields.Field α Θ β :=
fun {α Θ β : Type} [Lean.Grind.CommRing α] (G : Obelisk.Games.Table α β) (p : Obelisk.Pt α Θ) =>
  G (Obelisk.ThreeOrders.x p) (Obelisk.ThreeOrders.y p)
-/
#guard_msgs in
#print Obelisk.Games.ofTable

/--
info: 'Obelisk.Games.x_ofPair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.x_ofPair

/--
info: Obelisk.Games.x_ofPair {α Θ : Type} [Lean.Grind.CommRing α] (a b : α) (θ : Θ) :
  Obelisk.ThreeOrders.x (Obelisk.ofPair a b θ) = a
-/
#guard_msgs in
#check Obelisk.Games.x_ofPair

/--
info: 'Obelisk.Games.y_ofPair' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Games.y_ofPair

/--
info: Obelisk.Games.y_ofPair {α Θ : Type} [Lean.Grind.CommRing α] (a b : α) (θ : Θ) :
  Obelisk.ThreeOrders.y (Obelisk.ofPair a b θ) = b
-/
#guard_msgs in
#check Obelisk.Games.y_ofPair

/--
info: 'Obelisk.Games.odd_iff_zeroSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.odd_iff_zeroSum

/--
info: Obelisk.Games.odd_iff_zeroSum {α Θ β : Type} [Lean.Grind.CommRing α] [Lean.Grind.CommRing β]
  (G : Obelisk.Games.Table α β) (θ : Θ) : Obelisk.SwapFields.Odd (Obelisk.Games.ofTable G) ↔ Obelisk.Games.ZeroSum G
-/
#guard_msgs in
#check Obelisk.Games.odd_iff_zeroSum

/--
info: 'Obelisk.Games.even_iff_commonInterest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.even_iff_commonInterest

/--
info: Obelisk.Games.even_iff_commonInterest {α Θ β : Type} [Lean.Grind.CommRing α] (G : Obelisk.Games.Table α β) (θ : Θ) :
  Obelisk.SwapFields.Even (Obelisk.Games.ofTable G) ↔ Obelisk.Games.CommonInterest G
-/
#guard_msgs in
#check Obelisk.Games.even_iff_commonInterest

/--
info: 'Obelisk.Games.endpoint_sees_gradient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.endpoint_sees_gradient

/--
info: Obelisk.Games.endpoint_sees_gradient (n : Nat) (G : Obelisk.EndpointKernel.Grid)
  (h : ∀ (i j : Nat), G i j + G j i = 0) :
  Obelisk.EndpointKernel.determined n G ↔ ∃ (r : Nat → Rat), ∀ (i j : Nat), i < n → j < n → G i j = r i - r j
-/
#guard_msgs in
#check Obelisk.Games.endpoint_sees_gradient
