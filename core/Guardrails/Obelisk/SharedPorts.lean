import Obelisk.SharedPorts

/-! # Guard entries for `Obelisk.SharedPorts`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.SharedPorts — `Obelisk/SharedPorts.lean` -/

/--
info: def Obelisk.SharedPorts.resultant : {α : Type} →
  [Lean.Grind.CommRing α] → Obelisk.ExteriorField.Excitation α → Obelisk.ExteriorField.Excitation α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (E F : Obelisk.ExteriorField.Excitation α) =>
  Obelisk.ExteriorField.form F E.p * Obelisk.ExteriorField.form F E.q
-/
#guard_msgs in
#print Obelisk.SharedPorts.resultant

/--
info: def Obelisk.SharedPorts.Shares : {α : Type} →
  [Lean.Grind.CommRing α] → Obelisk.ExteriorField.Excitation α → Obelisk.ExteriorField.Excitation α → Prop :=
fun {α : Type} [Lean.Grind.CommRing α] (E F : Obelisk.ExteriorField.Excitation α) =>
  Obelisk.ExteriorField.Wired F E.p ∨ Obelisk.ExteriorField.Wired F E.q
-/
#guard_msgs in
#print Obelisk.SharedPorts.Shares

/--
info: def Obelisk.SharedPorts.cross : {α : Type} →
  [Lean.Grind.CommRing α] →
    Obelisk.ExteriorField.Excitation α → Obelisk.ExteriorField.Excitation α → Obelisk.ExteriorField.Port α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (E F : Obelisk.ExteriorField.Excitation α) (w : Obelisk.ExteriorField.Port α) =>
  Obelisk.ExteriorField.bracket E.p F.p * (Obelisk.ExteriorField.bracket E.q w * Obelisk.ExteriorField.bracket F.q w) +
        Obelisk.ExteriorField.bracket E.p F.q *
          (Obelisk.ExteriorField.bracket E.q w * Obelisk.ExteriorField.bracket F.p w) +
      Obelisk.ExteriorField.bracket E.q F.p *
        (Obelisk.ExteriorField.bracket E.p w * Obelisk.ExteriorField.bracket F.q w) +
    Obelisk.ExteriorField.bracket E.q F.q * (Obelisk.ExteriorField.bracket E.p w * Obelisk.ExteriorField.bracket F.p w)
-/
#guard_msgs in
#print Obelisk.SharedPorts.cross

/--
info: def Obelisk.SharedPorts.crossA : {α : Type} →
  [Lean.Grind.CommRing α] → Obelisk.ExteriorField.Excitation α → Obelisk.ExteriorField.Excitation α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (E F : Obelisk.ExteriorField.Excitation α) =>
  2 * (Obelisk.ExteriorField.a E * Obelisk.ExteriorField.h F - Obelisk.ExteriorField.h E * Obelisk.ExteriorField.a F)
-/
#guard_msgs in
#print Obelisk.SharedPorts.crossA

/--
info: def Obelisk.SharedPorts.crossH : {α : Type} →
  [Lean.Grind.CommRing α] → Obelisk.ExteriorField.Excitation α → Obelisk.ExteriorField.Excitation α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (E F : Obelisk.ExteriorField.Excitation α) =>
  4 * (Obelisk.ExteriorField.a E * Obelisk.ExteriorField.c F - Obelisk.ExteriorField.c E * Obelisk.ExteriorField.a F)
-/
#guard_msgs in
#print Obelisk.SharedPorts.crossH

/--
info: def Obelisk.SharedPorts.crossC : {α : Type} →
  [Lean.Grind.CommRing α] → Obelisk.ExteriorField.Excitation α → Obelisk.ExteriorField.Excitation α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (E F : Obelisk.ExteriorField.Excitation α) =>
  2 * (Obelisk.ExteriorField.h E * Obelisk.ExteriorField.c F - Obelisk.ExteriorField.c E * Obelisk.ExteriorField.h F)
-/
#guard_msgs in
#print Obelisk.SharedPorts.crossC

/--
info: 'Obelisk.SharedPorts.resultant_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SharedPorts.resultant_symm

/--
info: Obelisk.SharedPorts.resultant_symm {α : Type} [Lean.Grind.CommRing α] (E F : Obelisk.ExteriorField.Excitation α) :
  Obelisk.SharedPorts.resultant F E = Obelisk.SharedPorts.resultant E F
-/
#guard_msgs in
#check Obelisk.SharedPorts.resultant_symm

/--
info: 'Obelisk.SharedPorts.cross_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SharedPorts.cross_swap

/--
info: Obelisk.SharedPorts.cross_swap {α : Type} [Lean.Grind.CommRing α] (E F : Obelisk.ExteriorField.Excitation α)
  (w : Obelisk.ExteriorField.Port α) : Obelisk.SharedPorts.cross F E w = -Obelisk.SharedPorts.cross E F w
-/
#guard_msgs in
#check Obelisk.SharedPorts.cross_swap

/--
info: 'Obelisk.SharedPorts.cross_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SharedPorts.cross_self

/--
info: Obelisk.SharedPorts.cross_self {α : Type} [Lean.Grind.CommRing α] (E : Obelisk.ExteriorField.Excitation α)
  (w : Obelisk.ExteriorField.Port α) : Obelisk.SharedPorts.cross E E w = 0
-/
#guard_msgs in
#check Obelisk.SharedPorts.cross_self

/--
info: 'Obelisk.SharedPorts.cross_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SharedPorts.cross_flip

/--
info: Obelisk.SharedPorts.cross_flip {α : Type} [Lean.Grind.CommRing α] (E F : Obelisk.ExteriorField.Excitation α)
  (w : Obelisk.ExteriorField.Port α) :
  Obelisk.SharedPorts.cross { p := E.q, q := E.p } F w = Obelisk.SharedPorts.cross E F w
-/
#guard_msgs in
#check Obelisk.SharedPorts.cross_flip

/--
info: 'Obelisk.SharedPorts.cross_shared' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SharedPorts.cross_shared

/--
info: Obelisk.SharedPorts.cross_shared {α : Type} [Lean.Grind.CommRing α] (p q s w : Obelisk.ExteriorField.Port α) :
  Obelisk.SharedPorts.cross { p := p, q := q } { p := q, q := s } w =
    2 * Obelisk.ExteriorField.bracket p s * (Obelisk.ExteriorField.bracket q w * Obelisk.ExteriorField.bracket q w)
-/
#guard_msgs in
#check Obelisk.SharedPorts.cross_shared

/--
info: 'Obelisk.SharedPorts.cross_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SharedPorts.cross_eq

/--
info: Obelisk.SharedPorts.cross_eq {α : Type} [Lean.Grind.CommRing α] (E F : Obelisk.ExteriorField.Excitation α)
  (w : Obelisk.ExteriorField.Port α) :
  Obelisk.SharedPorts.cross E F w =
    Obelisk.SharedPorts.crossA E F * (w.u * w.u) + Obelisk.SharedPorts.crossH E F * (w.u * w.v) +
      Obelisk.SharedPorts.crossC E F * (w.v * w.v)
-/
#guard_msgs in
#check Obelisk.SharedPorts.cross_eq

/--
info: 'Obelisk.SharedPorts.cross_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SharedPorts.cross_norm

/--
info: Obelisk.SharedPorts.cross_norm {α : Type} [Lean.Grind.CommRing α] (E F : Obelisk.ExteriorField.Excitation α) :
  4 * Obelisk.SharedPorts.crossA E F * Obelisk.SharedPorts.crossC E F -
      Obelisk.SharedPorts.crossH E F * Obelisk.SharedPorts.crossH E F =
    -(16 * Obelisk.SharedPorts.resultant E F)
-/
#guard_msgs in
#check Obelisk.SharedPorts.cross_norm

/--
info: 'Obelisk.SharedPorts.cross_distinctions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SharedPorts.cross_distinctions

/--
info: Obelisk.SharedPorts.cross_distinctions {α : Type} [Lean.Grind.CommRing α] (w : Obelisk.ExteriorField.Port α) :
  Obelisk.SharedPorts.cross Obelisk.Distinctions.isPair Obelisk.Distinctions.bothPair w =
    -(2 * Obelisk.Distinctions.unit w)
-/
#guard_msgs in
#check Obelisk.SharedPorts.cross_distinctions

/--
info: def Obelisk.SharedPorts.Linked : {α : Type} →
  [Lean.Grind.CommRing α] → [LT α] → Obelisk.ExteriorField.Excitation α → Obelisk.ExteriorField.Excitation α → Prop :=
fun {α : Type} [Lean.Grind.CommRing α] [LT α] (E F : Obelisk.ExteriorField.Excitation α) =>
  Obelisk.SharedPorts.resultant E F < 0
-/
#guard_msgs in
#print Obelisk.SharedPorts.Linked

/--
info: 'Obelisk.SharedPorts.shares_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SharedPorts.shares_iff

/--
info: Obelisk.SharedPorts.shares_iff {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (E F : Obelisk.ExteriorField.Excitation α) :
  Obelisk.SharedPorts.Shares E F ↔ Obelisk.SharedPorts.resultant E F = 0
-/
#guard_msgs in
#check Obelisk.SharedPorts.shares_iff

/--
info: 'Obelisk.SharedPorts.shares_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SharedPorts.shares_symm

/--
info: Obelisk.SharedPorts.shares_symm {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (E F : Obelisk.ExteriorField.Excitation α) :
  Obelisk.SharedPorts.Shares E F ↔ Obelisk.SharedPorts.Shares F E
-/
#guard_msgs in
#check Obelisk.SharedPorts.shares_symm

/--
info: 'Obelisk.SharedPorts.shares_of_common' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SharedPorts.shares_of_common

/--
info: Obelisk.SharedPorts.shares_of_common {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (E F : Obelisk.ExteriorField.Excitation α)
  (w : Obelisk.ExteriorField.Port α) (hw : Obelisk.ExteriorField.IsDirection w) (hE : Obelisk.ExteriorField.Wired E w)
  (hF : Obelisk.ExteriorField.Wired F w) : Obelisk.SharedPorts.Shares E F
-/
#guard_msgs in
#check Obelisk.SharedPorts.shares_of_common

/--
info: 'Obelisk.SharedPorts.cross_boundary_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SharedPorts.cross_boundary_iff

/--
info: Obelisk.SharedPorts.cross_boundary_iff {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (E F : Obelisk.ExteriorField.Excitation α) :
  4 * Obelisk.SharedPorts.crossA E F * Obelisk.SharedPorts.crossC E F -
        Obelisk.SharedPorts.crossH E F * Obelisk.SharedPorts.crossH E F =
      0 ↔
    Obelisk.SharedPorts.Shares E F
-/
#guard_msgs in
#check Obelisk.SharedPorts.cross_boundary_iff

/--
info: 'Obelisk.SharedPorts.cross_interior_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SharedPorts.cross_interior_iff

/--
info: Obelisk.SharedPorts.cross_interior_iff {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (E F : Obelisk.ExteriorField.Excitation α) :
  0 <
      4 * Obelisk.SharedPorts.crossA E F * Obelisk.SharedPorts.crossC E F -
        Obelisk.SharedPorts.crossH E F * Obelisk.SharedPorts.crossH E F ↔
    Obelisk.SharedPorts.Linked E F
-/
#guard_msgs in
#check Obelisk.SharedPorts.cross_interior_iff

/--
info: 'Obelisk.SharedPorts.cross_exterior_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SharedPorts.cross_exterior_iff

/--
info: Obelisk.SharedPorts.cross_exterior_iff {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (E F : Obelisk.ExteriorField.Excitation α) :
  4 * Obelisk.SharedPorts.crossA E F * Obelisk.SharedPorts.crossC E F -
        Obelisk.SharedPorts.crossH E F * Obelisk.SharedPorts.crossH E F <
      0 ↔
    0 < Obelisk.SharedPorts.resultant E F
-/
#guard_msgs in
#check Obelisk.SharedPorts.cross_exterior_iff

/--
info: 'Obelisk.SharedPorts.linked_cross_no_port' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SharedPorts.linked_cross_no_port

/--
info: Obelisk.SharedPorts.linked_cross_no_port {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (E F : Obelisk.ExteriorField.Excitation α)
  (hL : Obelisk.SharedPorts.Linked E F) (w : Obelisk.ExteriorField.Port α) (hw : Obelisk.ExteriorField.IsDirection w) :
  Obelisk.SharedPorts.cross E F w ≠ 0
-/
#guard_msgs in
#check Obelisk.SharedPorts.linked_cross_no_port

/--
info: 'Obelisk.SharedPorts.distinctions_linked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SharedPorts.distinctions_linked

/--
info: Obelisk.SharedPorts.distinctions_linked {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] :
  Obelisk.SharedPorts.Linked Obelisk.Distinctions.isPair Obelisk.Distinctions.bothPair
-/
#guard_msgs in
#check Obelisk.SharedPorts.distinctions_linked
