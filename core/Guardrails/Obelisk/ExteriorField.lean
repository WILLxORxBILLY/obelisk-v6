import Obelisk.ExteriorField

/-! # Guard entries for `Obelisk.ExteriorField`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.ExteriorField — `Obelisk/ExteriorField.lean` -/

/--
info: structure Obelisk.ExteriorField.Port (α : Type) : Type
number of parameters: 1
fields:
  Obelisk.ExteriorField.Port.u : α
  Obelisk.ExteriorField.Port.v : α
constructor:
  Obelisk.ExteriorField.Port.mk {α : Type} (u v : α) : Obelisk.ExteriorField.Port α
-/
#guard_msgs in
#print Obelisk.ExteriorField.Port

/--
info: structure Obelisk.ExteriorField.Excitation (α : Type) : Type
number of parameters: 1
fields:
  Obelisk.ExteriorField.Excitation.p : Obelisk.ExteriorField.Port α
  Obelisk.ExteriorField.Excitation.q : Obelisk.ExteriorField.Port α
constructor:
  Obelisk.ExteriorField.Excitation.mk {α : Type} (p q : Obelisk.ExteriorField.Port α) :
    Obelisk.ExteriorField.Excitation α
-/
#guard_msgs in
#print Obelisk.ExteriorField.Excitation

/--
info: def Obelisk.ExteriorField.bracket : {α : Type} →
  [Lean.Grind.CommRing α] → Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (p q : Obelisk.ExteriorField.Port α) => p.u * q.v - p.v * q.u
-/
#guard_msgs in
#print Obelisk.ExteriorField.bracket

/--
info: def Obelisk.ExteriorField.Coincide : {α : Type} →
  [Lean.Grind.CommRing α] → Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α → Prop :=
fun {α : Type} [Lean.Grind.CommRing α] (p q : Obelisk.ExteriorField.Port α) => Obelisk.ExteriorField.bracket p q = 0
-/
#guard_msgs in
#print Obelisk.ExteriorField.Coincide

/--
info: def Obelisk.ExteriorField.IsDirection : {α : Type} → [Lean.Grind.CommRing α] → Obelisk.ExteriorField.Port α → Prop :=
fun {α : Type} [Lean.Grind.CommRing α] (p : Obelisk.ExteriorField.Port α) => p.u ≠ 0 ∨ p.v ≠ 0
-/
#guard_msgs in
#print Obelisk.ExteriorField.IsDirection

/--
info: 'Obelisk.ExteriorField.bracket_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ExteriorField.bracket_swap

/--
info: Obelisk.ExteriorField.bracket_swap {α : Type} [Lean.Grind.CommRing α] (p q : Obelisk.ExteriorField.Port α) :
  Obelisk.ExteriorField.bracket q p = -Obelisk.ExteriorField.bracket p q
-/
#guard_msgs in
#check Obelisk.ExteriorField.bracket_swap

/--
info: 'Obelisk.ExteriorField.bracket_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ExteriorField.bracket_self

/--
info: Obelisk.ExteriorField.bracket_self {α : Type} [Lean.Grind.CommRing α] (p : Obelisk.ExteriorField.Port α) :
  Obelisk.ExteriorField.bracket p p = 0
-/
#guard_msgs in
#check Obelisk.ExteriorField.bracket_self

/--
info: 'Obelisk.ExteriorField.three_term' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ExteriorField.three_term

/--
info: Obelisk.ExteriorField.three_term {α : Type} [Lean.Grind.CommRing α] (p q r s : Obelisk.ExteriorField.Port α) :
  Obelisk.ExteriorField.bracket p q * Obelisk.ExteriorField.bracket r s +
        Obelisk.ExteriorField.bracket q r * Obelisk.ExteriorField.bracket p s +
      Obelisk.ExteriorField.bracket r p * Obelisk.ExteriorField.bracket q s =
    0
-/
#guard_msgs in
#check Obelisk.ExteriorField.three_term

/--
info: def Obelisk.ExteriorField.form : {α : Type} →
  [Lean.Grind.CommRing α] → Obelisk.ExteriorField.Excitation α → Obelisk.ExteriorField.Port α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (E : Obelisk.ExteriorField.Excitation α) (w : Obelisk.ExteriorField.Port α) =>
  Obelisk.ExteriorField.bracket E.p w * Obelisk.ExteriorField.bracket E.q w
-/
#guard_msgs in
#print Obelisk.ExteriorField.form

/--
info: def Obelisk.ExteriorField.Wired : {α : Type} →
  [Lean.Grind.CommRing α] → Obelisk.ExteriorField.Excitation α → Obelisk.ExteriorField.Port α → Prop :=
fun {α : Type} [Lean.Grind.CommRing α] (E : Obelisk.ExteriorField.Excitation α) (w : Obelisk.ExteriorField.Port α) =>
  Obelisk.ExteriorField.form E w = 0
-/
#guard_msgs in
#print Obelisk.ExteriorField.Wired

/--
info: 'Obelisk.ExteriorField.form_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ExteriorField.form_flip

/--
info: Obelisk.ExteriorField.form_flip {α : Type} [Lean.Grind.CommRing α] (E : Obelisk.ExteriorField.Excitation α)
  (w : Obelisk.ExteriorField.Port α) :
  Obelisk.ExteriorField.form { p := E.q, q := E.p } w = Obelisk.ExteriorField.form E w
-/
#guard_msgs in
#check Obelisk.ExteriorField.form_flip

/--
info: 'Obelisk.ExteriorField.wired_p' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ExteriorField.wired_p

/--
info: Obelisk.ExteriorField.wired_p {α : Type} [Lean.Grind.CommRing α] (E : Obelisk.ExteriorField.Excitation α) :
  Obelisk.ExteriorField.Wired E E.p
-/
#guard_msgs in
#check Obelisk.ExteriorField.wired_p

/--
info: 'Obelisk.ExteriorField.wired_q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ExteriorField.wired_q

/--
info: Obelisk.ExteriorField.wired_q {α : Type} [Lean.Grind.CommRing α] (E : Obelisk.ExteriorField.Excitation α) :
  Obelisk.ExteriorField.Wired E E.q
-/
#guard_msgs in
#check Obelisk.ExteriorField.wired_q

/--
info: def Obelisk.ExteriorField.a : {α : Type} → [Lean.Grind.CommRing α] → Obelisk.ExteriorField.Excitation α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (E : Obelisk.ExteriorField.Excitation α) => E.p.v * E.q.v
-/
#guard_msgs in
#print Obelisk.ExteriorField.a

/--
info: def Obelisk.ExteriorField.h : {α : Type} → [Lean.Grind.CommRing α] → Obelisk.ExteriorField.Excitation α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (E : Obelisk.ExteriorField.Excitation α) => -(E.p.u * E.q.v + E.p.v * E.q.u)
-/
#guard_msgs in
#print Obelisk.ExteriorField.h

/--
info: def Obelisk.ExteriorField.c : {α : Type} → [Lean.Grind.CommRing α] → Obelisk.ExteriorField.Excitation α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (E : Obelisk.ExteriorField.Excitation α) => E.p.u * E.q.u
-/
#guard_msgs in
#print Obelisk.ExteriorField.c

/--
info: def Obelisk.ExteriorField.norm : {α : Type} → [Lean.Grind.CommRing α] → Obelisk.ExteriorField.Excitation α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (E : Obelisk.ExteriorField.Excitation α) =>
  4 * Obelisk.ExteriorField.a E * Obelisk.ExteriorField.c E - Obelisk.ExteriorField.h E * Obelisk.ExteriorField.h E
-/
#guard_msgs in
#print Obelisk.ExteriorField.norm

/--
info: 'Obelisk.ExteriorField.form_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ExteriorField.form_eq

/--
info: Obelisk.ExteriorField.form_eq {α : Type} [Lean.Grind.CommRing α] (E : Obelisk.ExteriorField.Excitation α)
  (w : Obelisk.ExteriorField.Port α) :
  Obelisk.ExteriorField.form E w =
    Obelisk.ExteriorField.a E * (w.u * w.u) + Obelisk.ExteriorField.h E * (w.u * w.v) +
      Obelisk.ExteriorField.c E * (w.v * w.v)
-/
#guard_msgs in
#check Obelisk.ExteriorField.form_eq

/--
info: 'Obelisk.ExteriorField.norm_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ExteriorField.norm_eq

/--
info: Obelisk.ExteriorField.norm_eq {α : Type} [Lean.Grind.CommRing α] (E : Obelisk.ExteriorField.Excitation α) :
  Obelisk.ExteriorField.norm E = -(Obelisk.ExteriorField.bracket E.p E.q * Obelisk.ExteriorField.bracket E.p E.q)
-/
#guard_msgs in
#check Obelisk.ExteriorField.norm_eq

/--
info: 'Obelisk.ExteriorField.mul_self_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ExteriorField.mul_self_pos

/--
info: Obelisk.ExteriorField.mul_self_pos {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {x : α} (hx : x ≠ 0) : 0 < x * x
-/
#guard_msgs in
#check Obelisk.ExteriorField.mul_self_pos

/--
info: 'Obelisk.ExteriorField.mul_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ExteriorField.mul_eq_zero

/--
info: Obelisk.ExteriorField.mul_eq_zero {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {x y : α} (hxy : x * y = 0) : x = 0 ∨ y = 0
-/
#guard_msgs in
#check Obelisk.ExteriorField.mul_eq_zero

/--
info: 'Obelisk.ExteriorField.coincide_trans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ExteriorField.coincide_trans

/--
info: Obelisk.ExteriorField.coincide_trans {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {p q r : Obelisk.ExteriorField.Port α}
  (hq : Obelisk.ExteriorField.IsDirection q) (hpq : Obelisk.ExteriorField.Coincide p q)
  (hqr : Obelisk.ExteriorField.Coincide q r) : Obelisk.ExteriorField.Coincide p r
-/
#guard_msgs in
#check Obelisk.ExteriorField.coincide_trans

/--
info: 'Obelisk.ExteriorField.wired_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ExteriorField.wired_iff

/--
info: Obelisk.ExteriorField.wired_iff {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (E : Obelisk.ExteriorField.Excitation α)
  (w : Obelisk.ExteriorField.Port α) :
  Obelisk.ExteriorField.Wired E w ↔ Obelisk.ExteriorField.Coincide E.p w ∨ Obelisk.ExteriorField.Coincide E.q w
-/
#guard_msgs in
#check Obelisk.ExteriorField.wired_iff

/--
info: 'Obelisk.ExteriorField.norm_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ExteriorField.norm_nonpos

/--
info: Obelisk.ExteriorField.norm_nonpos {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (E : Obelisk.ExteriorField.Excitation α) :
  Obelisk.ExteriorField.norm E ≤ 0
-/
#guard_msgs in
#check Obelisk.ExteriorField.norm_nonpos

/--
info: 'Obelisk.ExteriorField.norm_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ExteriorField.norm_eq_zero_iff

/--
info: Obelisk.ExteriorField.norm_eq_zero_iff {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (E : Obelisk.ExteriorField.Excitation α) :
  Obelisk.ExteriorField.norm E = 0 ↔ Obelisk.ExteriorField.Coincide E.p E.q
-/
#guard_msgs in
#check Obelisk.ExteriorField.norm_eq_zero_iff

/--
info: 'Obelisk.ExteriorField.interior_has_no_port' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ExteriorField.interior_has_no_port

/--
info: Obelisk.ExteriorField.interior_has_no_port {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (a h c : α) (w : Obelisk.ExteriorField.Port α)
  (hw : Obelisk.ExteriorField.IsDirection w) (pos : 0 < 4 * a * c - h * h) :
  a * (w.u * w.u) + h * (w.u * w.v) + c * (w.v * w.v) ≠ 0
-/
#guard_msgs in
#check Obelisk.ExteriorField.interior_has_no_port

/--
info: def Obelisk.ExteriorField.sampleExcitation : Obelisk.ExteriorField.Excitation Int :=
{ p := { u := 1, v := 0 }, q := { u := 0, v := 1 } }
-/
#guard_msgs in
#print Obelisk.ExteriorField.sampleExcitation

/--
info: 'Obelisk.ExteriorField.excitation_nonempty' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.ExteriorField.excitation_nonempty

/--
info: Obelisk.ExteriorField.excitation_nonempty :
  ∃ (E : Obelisk.ExteriorField.Excitation Int),
    ¬Obelisk.ExteriorField.Coincide E.p E.q ∧ Obelisk.ExteriorField.norm E = -1
-/
#guard_msgs in
#check Obelisk.ExteriorField.excitation_nonempty

/--
info: 'Obelisk.ExteriorField.boundary_nonempty' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.ExteriorField.boundary_nonempty

/--
info: Obelisk.ExteriorField.boundary_nonempty :
  ∃ (E : Obelisk.ExteriorField.Excitation Int),
    Obelisk.ExteriorField.Coincide E.p E.q ∧ Obelisk.ExteriorField.norm E = 0
-/
#guard_msgs in
#check Obelisk.ExteriorField.boundary_nonempty
