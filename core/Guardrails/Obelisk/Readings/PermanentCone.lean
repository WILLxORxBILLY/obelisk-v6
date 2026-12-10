import Obelisk.Readings.PermanentCone

/-! # Guard entries for `Obelisk.Readings.PermanentCone`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Reading: the 2 × 2 permanent puts the two fields on either side of the cone — `Obelisk/Readings/PermanentCone.lean` -/

/--
info: def Obelisk.Readings.PermanentCone.perm2 : {α : Type} → [Lean.Grind.CommRing α] → α → α → α → α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (a b c d : α) => a * d + b * c
-/
#guard_msgs in
#print Obelisk.Readings.PermanentCone.perm2

/--
info: def Obelisk.Readings.PermanentCone.table2 : {α : Type} → [Lean.Grind.CommRing α] → α → α → α → α × α × α × α :=
fun {α : Type} [Lean.Grind.CommRing α] (s p q : α) => (s + p + q, -s + p - q, -s - p + q, s - p - q)
-/
#guard_msgs in
#print Obelisk.Readings.PermanentCone.table2

/--
info: 'Obelisk.Readings.PermanentCone.perm_table2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.PermanentCone.perm_table2

/--
info: Obelisk.Readings.PermanentCone.perm_table2 {α : Type} [Lean.Grind.CommRing α] (s p q : α) :
  Obelisk.Readings.PermanentCone.perm2 (1 + (Obelisk.Readings.PermanentCone.table2 s p q).fst)
      (1 + (Obelisk.Readings.PermanentCone.table2 s p q).snd.fst)
      (1 + (Obelisk.Readings.PermanentCone.table2 s p q).snd.snd.fst)
      (1 + (Obelisk.Readings.PermanentCone.table2 s p q).snd.snd.snd) =
    2 + 2 * (s ^ 2 - p ^ 2 - q ^ 2)
-/
#guard_msgs in
#check Obelisk.Readings.PermanentCone.perm_table2

/--
info: 'Obelisk.Readings.PermanentCone.perm_axis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.PermanentCone.perm_axis

/--
info: Obelisk.Readings.PermanentCone.perm_axis {α : Type} [Lean.Grind.CommRing α] (s : α) :
  Obelisk.Readings.PermanentCone.perm2 (1 + (Obelisk.Readings.PermanentCone.table2 s 0 0).fst)
      (1 + (Obelisk.Readings.PermanentCone.table2 s 0 0).snd.fst)
      (1 + (Obelisk.Readings.PermanentCone.table2 s 0 0).snd.snd.fst)
      (1 + (Obelisk.Readings.PermanentCone.table2 s 0 0).snd.snd.snd) =
    2 + 2 * s ^ 2
-/
#guard_msgs in
#check Obelisk.Readings.PermanentCone.perm_axis

/--
info: def Obelisk.Readings.PermanentCone.permAt : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → α :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (pt : Obelisk.Pt α Θ) => 2 + 2 * ((1 - pt.h) ^ 2 - pt.r ^ 2)
-/
#guard_msgs in
#print Obelisk.Readings.PermanentCone.permAt

/--
info: 'Obelisk.Readings.PermanentCone.perm_eq_permAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.PermanentCone.perm_eq_permAt

/--
info: Obelisk.Readings.PermanentCone.perm_eq_permAt {α Θ : Type} [Lean.Grind.CommRing α] (pt : Obelisk.Pt α Θ) (p q : α)
  (hr : p ^ 2 + q ^ 2 = pt.r ^ 2) :
  Obelisk.Readings.PermanentCone.perm2 (1 + (Obelisk.Readings.PermanentCone.table2 (1 - pt.h) p q).fst)
      (1 + (Obelisk.Readings.PermanentCone.table2 (1 - pt.h) p q).snd.fst)
      (1 + (Obelisk.Readings.PermanentCone.table2 (1 - pt.h) p q).snd.snd.fst)
      (1 + (Obelisk.Readings.PermanentCone.table2 (1 - pt.h) p q).snd.snd.snd) =
    Obelisk.Readings.PermanentCone.permAt pt
-/
#guard_msgs in
#check Obelisk.Readings.PermanentCone.perm_eq_permAt

/--
info: 'Obelisk.Readings.PermanentCone.permAt_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.PermanentCone.permAt_swap

/--
info: Obelisk.Readings.PermanentCone.permAt_swap {α Θ : Type} [Lean.Grind.CommRing α] (pt : Obelisk.Pt α Θ) :
  Obelisk.Readings.PermanentCone.permAt (Obelisk.swap pt) - 2 = -(Obelisk.Readings.PermanentCone.permAt pt - 2)
-/
#guard_msgs in
#check Obelisk.Readings.PermanentCone.permAt_swap

/--
info: 'Obelisk.Readings.PermanentCone.permAt_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.PermanentCone.permAt_odd

/--
info: Obelisk.Readings.PermanentCone.permAt_odd {α Θ : Type} [Lean.Grind.CommRing α] :
  Obelisk.SwapFields.Odd fun (pt : Obelisk.Pt α Θ) => Obelisk.Readings.PermanentCone.permAt pt - 2
-/
#guard_msgs in
#check Obelisk.Readings.PermanentCone.permAt_odd

/--
info: 'Obelisk.Readings.PermanentCone.perm_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.PermanentCone.perm_interior

/--
info: Obelisk.Readings.PermanentCone.perm_interior {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (pt : Obelisk.Pt α Θ) (hr : 0 ≤ pt.r) (hh : pt.h ≤ 1) :
  2 < Obelisk.Readings.PermanentCone.permAt pt ↔ pt.r < 1 - pt.h
-/
#guard_msgs in
#check Obelisk.Readings.PermanentCone.perm_interior

/--
info: 'Obelisk.Readings.PermanentCone.perm_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.PermanentCone.perm_exterior

/--
info: Obelisk.Readings.PermanentCone.perm_exterior {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (pt : Obelisk.Pt α Θ) (hr : 0 ≤ pt.r) (hh : pt.h ≤ 1) :
  Obelisk.Readings.PermanentCone.permAt pt < 2 ↔ 1 - pt.h < pt.r
-/
#guard_msgs in
#check Obelisk.Readings.PermanentCone.perm_exterior

/--
info: 'Obelisk.Readings.PermanentCone.perm_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.PermanentCone.perm_boundary

/--
info: Obelisk.Readings.PermanentCone.perm_boundary {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (pt : Obelisk.Pt α Θ) (hr : 0 ≤ pt.r) (hh : pt.h ≤ 1) :
  Obelisk.Readings.PermanentCone.permAt pt = 2 ↔ pt.r = 1 - pt.h
-/
#guard_msgs in
#check Obelisk.Readings.PermanentCone.perm_boundary
