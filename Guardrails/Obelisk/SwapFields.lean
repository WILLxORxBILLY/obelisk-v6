import Obelisk.SwapFields

/-! # Guard entries for `Obelisk.SwapFields`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Fields under the swap of the two setpoints — `Obelisk/SwapFields.lean` -/

/--
info: @[reducible] def Obelisk.SwapFields.Field : Type → Type → Type → Type :=
fun (α Θ β : Type) => Obelisk.Pt α Θ → β
-/
#guard_msgs in
#print Obelisk.SwapFields.Field

/--
info: 'Obelisk.SwapFields.x_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SwapFields.x_swap

/--
info: Obelisk.SwapFields.x_swap {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.ThreeOrders.x (Obelisk.swap p) = Obelisk.ThreeOrders.y p
-/
#guard_msgs in
#check Obelisk.SwapFields.x_swap

/--
info: 'Obelisk.SwapFields.y_swap' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.SwapFields.y_swap

/--
info: Obelisk.SwapFields.y_swap {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.ThreeOrders.y (Obelisk.swap p) = Obelisk.ThreeOrders.x p
-/
#guard_msgs in
#check Obelisk.SwapFields.y_swap

/--
info: 'Obelisk.SwapFields.swap_fixed_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SwapFields.swap_fixed_iff

/--
info: Obelisk.SwapFields.swap_fixed_iff {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.swap p = p ↔ Obelisk.ThreeOrders.x p = Obelisk.ThreeOrders.y p
-/
#guard_msgs in
#check Obelisk.SwapFields.swap_fixed_iff

/--
info: def Obelisk.SwapFields.Even : {α Θ β : Type} → [Lean.Grind.CommRing α] → Obelisk.SwapFields.Field α Θ β → Prop :=
fun {α Θ β : Type} [Lean.Grind.CommRing α] (F : Obelisk.SwapFields.Field α Θ β) =>
  ∀ (p : Obelisk.Pt α Θ), F (Obelisk.swap p) = F p
-/
#guard_msgs in
#print Obelisk.SwapFields.Even

/--
info: def Obelisk.SwapFields.Odd : {α Θ β : Type} →
  [Lean.Grind.CommRing α] → [Lean.Grind.CommRing β] → Obelisk.SwapFields.Field α Θ β → Prop :=
fun {α Θ β : Type} [Lean.Grind.CommRing α] [Lean.Grind.CommRing β] (F : Obelisk.SwapFields.Field α Θ β) =>
  ∀ (p : Obelisk.Pt α Θ), F (Obelisk.swap p) = -F p
-/
#guard_msgs in
#print Obelisk.SwapFields.Odd

/--
info: def Obelisk.SwapFields.evenPart : {α Θ β : Type} →
  [Lean.Grind.CommRing α] → [Lean.Grind.CommRing β] → Obelisk.SwapFields.Field α Θ β → Obelisk.SwapFields.Field α Θ β :=
fun {α Θ β : Type} [Lean.Grind.CommRing α] [Lean.Grind.CommRing β] (F : Obelisk.SwapFields.Field α Θ β)
    (p : Obelisk.Pt α Θ) =>
  F p + F (Obelisk.swap p)
-/
#guard_msgs in
#print Obelisk.SwapFields.evenPart

/--
info: def Obelisk.SwapFields.oddPart : {α Θ β : Type} →
  [Lean.Grind.CommRing α] → [Lean.Grind.CommRing β] → Obelisk.SwapFields.Field α Θ β → Obelisk.SwapFields.Field α Θ β :=
fun {α Θ β : Type} [Lean.Grind.CommRing α] [Lean.Grind.CommRing β] (F : Obelisk.SwapFields.Field α Θ β)
    (p : Obelisk.Pt α Θ) =>
  F p - F (Obelisk.swap p)
-/
#guard_msgs in
#print Obelisk.SwapFields.oddPart

/--
info: 'Obelisk.SwapFields.evenPart_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SwapFields.evenPart_even

/--
info: Obelisk.SwapFields.evenPart_even {α Θ β : Type} [Lean.Grind.CommRing α] [Lean.Grind.CommRing β]
  (F : Obelisk.SwapFields.Field α Θ β) : Obelisk.SwapFields.Even (Obelisk.SwapFields.evenPart F)
-/
#guard_msgs in
#check Obelisk.SwapFields.evenPart_even

/--
info: 'Obelisk.SwapFields.oddPart_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SwapFields.oddPart_odd

/--
info: Obelisk.SwapFields.oddPart_odd {α Θ β : Type} [Lean.Grind.CommRing α] [Lean.Grind.CommRing β]
  (F : Obelisk.SwapFields.Field α Θ β) : Obelisk.SwapFields.Odd (Obelisk.SwapFields.oddPart F)
-/
#guard_msgs in
#check Obelisk.SwapFields.oddPart_odd

/--
info: 'Obelisk.SwapFields.split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SwapFields.split

/--
info: Obelisk.SwapFields.split {α Θ β : Type} [Lean.Grind.CommRing α] [Lean.Grind.CommRing β]
  (F : Obelisk.SwapFields.Field α Θ β) (p : Obelisk.Pt α Θ) :
  2 * F p = Obelisk.SwapFields.evenPart F p + Obelisk.SwapFields.oddPart F p
-/
#guard_msgs in
#check Obelisk.SwapFields.split

/--
info: 'Obelisk.SwapFields.odd_vanishes_on_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SwapFields.odd_vanishes_on_boundary

/--
info: Obelisk.SwapFields.odd_vanishes_on_boundary {α Θ β : Type} [Lean.Grind.CommRing α] [Lean.Grind.CommRing β]
  [Lean.Grind.NoNatZeroDivisors β] (F : Obelisk.SwapFields.Field α Θ β) (ho : Obelisk.SwapFields.Odd F)
  (p : Obelisk.Pt α Θ) (hp : Obelisk.ThreeOrders.x p = Obelisk.ThreeOrders.y p) : F p = 0
-/
#guard_msgs in
#check Obelisk.SwapFields.odd_vanishes_on_boundary

/--
info: 'Obelisk.SwapFields.even_and_odd_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SwapFields.even_and_odd_zero

/--
info: Obelisk.SwapFields.even_and_odd_zero {α Θ β : Type} [Lean.Grind.CommRing α] [Lean.Grind.CommRing β]
  [Lean.Grind.NoNatZeroDivisors β] (F : Obelisk.SwapFields.Field α Θ β) (he : Obelisk.SwapFields.Even F)
  (ho : Obelisk.SwapFields.Odd F) (p : Obelisk.Pt α Θ) : F p = 0
-/
#guard_msgs in
#check Obelisk.SwapFields.even_and_odd_zero

/--
info: def Obelisk.SwapFields.join : {α Θ β : Type} →
  [Lean.Grind.CommRing α] →
    [LE α] → Obelisk.SwapFields.Field α Θ β → Obelisk.SwapFields.Field α Θ β → Obelisk.SwapFields.Field α Θ β :=
fun {α Θ β : Type} [Lean.Grind.CommRing α] [LE α] (g k : Obelisk.SwapFields.Field α Θ β) (p : Obelisk.Pt α Θ) =>
  if Obelisk.ThreeOrders.x p ≤ Obelisk.ThreeOrders.y p then g p else k p
-/
#guard_msgs in
#print Obelisk.SwapFields.join

/--
info: 'Obelisk.SwapFields.two_fields_free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SwapFields.two_fields_free

/--
info: Obelisk.SwapFields.two_fields_free {α Θ β : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (g k : Obelisk.SwapFields.Field α Θ β) :
  (∀ (p : Obelisk.Pt α Θ), Obelisk.ThreeOrders.x p ≤ Obelisk.ThreeOrders.y p → Obelisk.SwapFields.join g k p = g p) ∧
    ∀ (p : Obelisk.Pt α Θ), Obelisk.ThreeOrders.y p < Obelisk.ThreeOrders.x p → Obelisk.SwapFields.join g k p = k p
-/
#guard_msgs in
#check Obelisk.SwapFields.two_fields_free

/--
info: def Obelisk.SwapFields.foldExt : {α Θ β : Type} →
  [Lean.Grind.CommRing α] → [LE α] → Obelisk.SwapFields.Field α Θ β → Obelisk.SwapFields.Field α Θ β :=
fun {α Θ β : Type} [Lean.Grind.CommRing α] [LE α] (g : Obelisk.SwapFields.Field α Θ β) (p : Obelisk.Pt α Θ) =>
  if Obelisk.ThreeOrders.x p ≤ Obelisk.ThreeOrders.y p then g p else g (Obelisk.swap p)
-/
#guard_msgs in
#print Obelisk.SwapFields.foldExt

/--
info: 'Obelisk.SwapFields.foldExt_agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SwapFields.foldExt_agrees

/--
info: Obelisk.SwapFields.foldExt_agrees {α Θ β : Type} [Lean.Grind.CommRing α] [LE α] (g : Obelisk.SwapFields.Field α Θ β)
  (p : Obelisk.Pt α Θ) (hp : Obelisk.ThreeOrders.x p ≤ Obelisk.ThreeOrders.y p) : Obelisk.SwapFields.foldExt g p = g p
-/
#guard_msgs in
#check Obelisk.SwapFields.foldExt_agrees

/--
info: 'Obelisk.SwapFields.foldExt_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SwapFields.foldExt_even

/--
info: Obelisk.SwapFields.foldExt_even {α Θ β : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (g : Obelisk.SwapFields.Field α Θ β) :
  Obelisk.SwapFields.Even (Obelisk.SwapFields.foldExt g)
-/
#guard_msgs in
#check Obelisk.SwapFields.foldExt_even

/--
info: 'Obelisk.SwapFields.even_determined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SwapFields.even_determined

/--
info: Obelisk.SwapFields.even_determined {α Θ β : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (F G : Obelisk.SwapFields.Field α Θ β)
  (hF : Obelisk.SwapFields.Even F) (hG : Obelisk.SwapFields.Even G)
  (h : ∀ (p : Obelisk.Pt α Θ), Obelisk.ThreeOrders.x p ≤ Obelisk.ThreeOrders.y p → F p = G p) (p : Obelisk.Pt α Θ) :
  F p = G p
-/
#guard_msgs in
#check Obelisk.SwapFields.even_determined

/--
info: def Obelisk.SwapFields.oddExt : {α Θ β : Type} →
  [Lean.Grind.CommRing α] →
    [Lean.Grind.CommRing β] → [LE α] → Obelisk.SwapFields.Field α Θ β → Obelisk.SwapFields.Field α Θ β :=
fun {α Θ β : Type} [Lean.Grind.CommRing α] [Lean.Grind.CommRing β] [LE α] (g : Obelisk.SwapFields.Field α Θ β)
    (p : Obelisk.Pt α Θ) =>
  if Obelisk.ThreeOrders.x p ≤ Obelisk.ThreeOrders.y p then g p else -g (Obelisk.swap p)
-/
#guard_msgs in
#print Obelisk.SwapFields.oddExt

/--
info: 'Obelisk.SwapFields.oddExt_agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SwapFields.oddExt_agrees

/--
info: Obelisk.SwapFields.oddExt_agrees {α Θ β : Type} [Lean.Grind.CommRing α] [Lean.Grind.CommRing β] [LE α]
  (g : Obelisk.SwapFields.Field α Θ β) (p : Obelisk.Pt α Θ) (hp : Obelisk.ThreeOrders.x p ≤ Obelisk.ThreeOrders.y p) :
  Obelisk.SwapFields.oddExt g p = g p
-/
#guard_msgs in
#check Obelisk.SwapFields.oddExt_agrees

/--
info: 'Obelisk.SwapFields.oddExt_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SwapFields.oddExt_odd

/--
info: Obelisk.SwapFields.oddExt_odd {α Θ β : Type} [Lean.Grind.CommRing α] [Lean.Grind.CommRing β] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (g : Obelisk.SwapFields.Field α Θ β)
  (hg : ∀ (p : Obelisk.Pt α Θ), Obelisk.ThreeOrders.x p = Obelisk.ThreeOrders.y p → g p = 0) :
  Obelisk.SwapFields.Odd (Obelisk.SwapFields.oddExt g)
-/
#guard_msgs in
#check Obelisk.SwapFields.oddExt_odd

/--
info: 'Obelisk.SwapFields.odd_determined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SwapFields.odd_determined

/--
info: Obelisk.SwapFields.odd_determined {α Θ β : Type} [Lean.Grind.CommRing α] [Lean.Grind.CommRing β] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (F G : Obelisk.SwapFields.Field α Θ β)
  (hF : Obelisk.SwapFields.Odd F) (hG : Obelisk.SwapFields.Odd G)
  (h : ∀ (p : Obelisk.Pt α Θ), Obelisk.ThreeOrders.x p ≤ Obelisk.ThreeOrders.y p → F p = G p) (p : Obelisk.Pt α Θ) :
  F p = G p
-/
#guard_msgs in
#check Obelisk.SwapFields.odd_determined

/--
info: 'Obelisk.SwapFields.odd_needs_zero_on_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SwapFields.odd_needs_zero_on_boundary

/--
info: Obelisk.SwapFields.odd_needs_zero_on_boundary {α Θ β : Type} [Lean.Grind.CommRing α] [Lean.Grind.CommRing β] [LE α]
  [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] [Lean.Grind.NoNatZeroDivisors β]
  (g : Obelisk.SwapFields.Field α Θ β) (p : Obelisk.Pt α Θ) (hp : Obelisk.ThreeOrders.x p = Obelisk.ThreeOrders.y p)
  (hg : g p ≠ 0) :
  ¬∃ (F : Obelisk.SwapFields.Field α Θ β),
      Obelisk.SwapFields.Odd F ∧ ∀ (q : Obelisk.Pt α Θ), Obelisk.ThreeOrders.x q ≤ Obelisk.ThreeOrders.y q → F q = g q
-/
#guard_msgs in
#check Obelisk.SwapFields.odd_needs_zero_on_boundary
