import Obelisk.Readings.MatrixChart

/-! # Guard entries for `Obelisk.Readings.MatrixChart`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Reading: the matrix chart, where the cone is `det M ≥ 0` and the swap negates `det M` — `Obelisk/Readings/MatrixChart.lean` -/

/--
info: def Obelisk.Readings.MatrixChart.det2 : {α : Type} → [Lean.Grind.CommRing α] → α → α → α → α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (a b c d : α) => a * d - b * c
-/
#guard_msgs in
#print Obelisk.Readings.MatrixChart.det2

/--
info: def Obelisk.Readings.MatrixChart.chart : {α : Type} → [Lean.Grind.CommRing α] → α → α → α → α × α × α × α :=
fun {α : Type} [Lean.Grind.CommRing α] (t x y : α) => (t + x, y, y, t - x)
-/
#guard_msgs in
#print Obelisk.Readings.MatrixChart.chart

/--
info: 'Obelisk.Readings.MatrixChart.det_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.MatrixChart.det_chart

/--
info: Obelisk.Readings.MatrixChart.det_chart {α : Type} [Lean.Grind.CommRing α] (t x y : α) :
  Obelisk.Readings.MatrixChart.det2 (Obelisk.Readings.MatrixChart.chart t x y).fst
      (Obelisk.Readings.MatrixChart.chart t x y).snd.fst (Obelisk.Readings.MatrixChart.chart t x y).snd.snd.fst
      (Obelisk.Readings.MatrixChart.chart t x y).snd.snd.snd =
    t ^ 2 - x ^ 2 - y ^ 2
-/
#guard_msgs in
#check Obelisk.Readings.MatrixChart.det_chart

/--
info: 'Obelisk.Readings.MatrixChart.perm_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.MatrixChart.perm_chart

/--
info: Obelisk.Readings.MatrixChart.perm_chart {α : Type} [Lean.Grind.CommRing α] (t x y : α) :
  Obelisk.Readings.PermanentCone.perm2 (Obelisk.Readings.MatrixChart.chart t x y).fst
      (Obelisk.Readings.MatrixChart.chart t x y).snd.fst (Obelisk.Readings.MatrixChart.chart t x y).snd.snd.fst
      (Obelisk.Readings.MatrixChart.chart t x y).snd.snd.snd =
    t ^ 2 - x ^ 2 + y ^ 2
-/
#guard_msgs in
#check Obelisk.Readings.MatrixChart.perm_chart

/--
info: 'Obelisk.Readings.MatrixChart.trace_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.MatrixChart.trace_chart

/--
info: Obelisk.Readings.MatrixChart.trace_chart {α : Type} [Lean.Grind.CommRing α] (t x y : α) :
  (Obelisk.Readings.MatrixChart.chart t x y).fst + (Obelisk.Readings.MatrixChart.chart t x y).snd.snd.snd = 2 * t
-/
#guard_msgs in
#check Obelisk.Readings.MatrixChart.trace_chart

/--
info: def Obelisk.Readings.MatrixChart.detAt : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → α :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (pt : Obelisk.Pt α Θ) => (1 - pt.h) ^ 2 - pt.r ^ 2
-/
#guard_msgs in
#print Obelisk.Readings.MatrixChart.detAt

/--
info: 'Obelisk.Readings.MatrixChart.det_eq_detAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.MatrixChart.det_eq_detAt

/--
info: Obelisk.Readings.MatrixChart.det_eq_detAt {α Θ : Type} [Lean.Grind.CommRing α] (pt : Obelisk.Pt α Θ) (x y : α)
  (hr : x ^ 2 + y ^ 2 = pt.r ^ 2) :
  Obelisk.Readings.MatrixChart.det2 (Obelisk.Readings.MatrixChart.chart (1 - pt.h) x y).fst
      (Obelisk.Readings.MatrixChart.chart (1 - pt.h) x y).snd.fst
      (Obelisk.Readings.MatrixChart.chart (1 - pt.h) x y).snd.snd.fst
      (Obelisk.Readings.MatrixChart.chart (1 - pt.h) x y).snd.snd.snd =
    Obelisk.Readings.MatrixChart.detAt pt
-/
#guard_msgs in
#check Obelisk.Readings.MatrixChart.det_eq_detAt

/--
info: 'Obelisk.Readings.MatrixChart.permAt_eq_detAt' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.MatrixChart.permAt_eq_detAt

/--
info: Obelisk.Readings.MatrixChart.permAt_eq_detAt {α Θ : Type} [Lean.Grind.CommRing α] (pt : Obelisk.Pt α Θ) :
  Obelisk.Readings.PermanentCone.permAt pt = 2 + 2 * Obelisk.Readings.MatrixChart.detAt pt
-/
#guard_msgs in
#check Obelisk.Readings.MatrixChart.permAt_eq_detAt

/--
info: 'Obelisk.Readings.MatrixChart.detAt_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.MatrixChart.detAt_swap

/--
info: Obelisk.Readings.MatrixChart.detAt_swap {α Θ : Type} [Lean.Grind.CommRing α] (pt : Obelisk.Pt α Θ) :
  Obelisk.Readings.MatrixChart.detAt (Obelisk.swap pt) = -Obelisk.Readings.MatrixChart.detAt pt
-/
#guard_msgs in
#check Obelisk.Readings.MatrixChart.detAt_swap

/--
info: 'Obelisk.Readings.MatrixChart.detAt_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.MatrixChart.detAt_odd

/--
info: Obelisk.Readings.MatrixChart.detAt_odd {α Θ : Type} [Lean.Grind.CommRing α] :
  Obelisk.SwapFields.Odd fun (pt : Obelisk.Pt α Θ) => Obelisk.Readings.MatrixChart.detAt pt
-/
#guard_msgs in
#check Obelisk.Readings.MatrixChart.detAt_odd

/--
info: 'Obelisk.Readings.MatrixChart.det_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.MatrixChart.det_interior

/--
info: Obelisk.Readings.MatrixChart.det_interior {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (pt : Obelisk.Pt α Θ) (hr : 0 ≤ pt.r) (hh : pt.h ≤ 1) :
  0 < Obelisk.Readings.MatrixChart.detAt pt ↔ pt.r < 1 - pt.h
-/
#guard_msgs in
#check Obelisk.Readings.MatrixChart.det_interior

/--
info: 'Obelisk.Readings.MatrixChart.det_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.MatrixChart.det_exterior

/--
info: Obelisk.Readings.MatrixChart.det_exterior {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (pt : Obelisk.Pt α Θ) (hr : 0 ≤ pt.r) (hh : pt.h ≤ 1) :
  Obelisk.Readings.MatrixChart.detAt pt < 0 ↔ 1 - pt.h < pt.r
-/
#guard_msgs in
#check Obelisk.Readings.MatrixChart.det_exterior

/--
info: 'Obelisk.Readings.MatrixChart.det_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.MatrixChart.det_boundary

/--
info: Obelisk.Readings.MatrixChart.det_boundary {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (pt : Obelisk.Pt α Θ) (hr : 0 ≤ pt.r) (hh : pt.h ≤ 1) :
  Obelisk.Readings.MatrixChart.detAt pt = 0 ↔ pt.r = 1 - pt.h
-/
#guard_msgs in
#check Obelisk.Readings.MatrixChart.det_boundary

/--
info: 'Obelisk.Readings.MatrixChart.chart_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.MatrixChart.chart_zero_iff

/--
info: Obelisk.Readings.MatrixChart.chart_zero_iff {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (t x y : α) :
  Obelisk.Readings.MatrixChart.chart t x y = (0, 0, 0, 0) ↔ t = 0 ∧ x = 0 ∧ y = 0
-/
#guard_msgs in
#check Obelisk.Readings.MatrixChart.chart_zero_iff
