import Obelisk.Readings.Block

/-! # Guard entries for `Obelisk.Readings.Block`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Reading: the block [[1 − h, r], [r, 1 − h]] of a point, its permanent and Bethe value — `Obelisk/Readings/Block.lean` -/

/--
info: def Obelisk.Readings.Block.det2 : {α : Type} → [Lean.Grind.CommRing α] → α → α → α → α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (a b c d : α) => a * d - b * c
-/
#guard_msgs in
#print Obelisk.Readings.Block.det2

/--
info: def Obelisk.Readings.Block.block : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → α × α × α × α :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (pt : Obelisk.Pt α Θ) => (1 - pt.h, pt.r, pt.r, 1 - pt.h)
-/
#guard_msgs in
#print Obelisk.Readings.Block.block

/--
info: def Obelisk.Readings.Block.colSwap : {α : Type} → α × α × α × α → α × α × α × α :=
fun {α : Type} (m : α × α × α × α) => (m.snd.fst, m.fst, m.snd.snd.snd, m.snd.snd.fst)
-/
#guard_msgs in
#print Obelisk.Readings.Block.colSwap

/--
info: def Obelisk.Readings.Block.perm : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → α :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (pt : Obelisk.Pt α Θ) =>
  Obelisk.Readings.PermanentCone.perm2 (Obelisk.Readings.Block.block pt).fst (Obelisk.Readings.Block.block pt).snd.fst
    (Obelisk.Readings.Block.block pt).snd.snd.fst (Obelisk.Readings.Block.block pt).snd.snd.snd
-/
#guard_msgs in
#print Obelisk.Readings.Block.perm

/--
info: def Obelisk.Readings.Block.det : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → α :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (pt : Obelisk.Pt α Θ) =>
  Obelisk.Readings.Block.det2 (Obelisk.Readings.Block.block pt).fst (Obelisk.Readings.Block.block pt).snd.fst
    (Obelisk.Readings.Block.block pt).snd.snd.fst (Obelisk.Readings.Block.block pt).snd.snd.snd
-/
#guard_msgs in
#print Obelisk.Readings.Block.det

/--
info: 'Obelisk.Readings.Block.perm_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.perm_eq

/--
info: Obelisk.Readings.Block.perm_eq {α Θ : Type} [Lean.Grind.CommRing α] (pt : Obelisk.Pt α Θ) :
  Obelisk.Readings.Block.perm pt = (1 - pt.h) ^ 2 + pt.r ^ 2
-/
#guard_msgs in
#check Obelisk.Readings.Block.perm_eq

/--
info: 'Obelisk.Readings.Block.det_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.det_eq

/--
info: Obelisk.Readings.Block.det_eq {α Θ : Type} [Lean.Grind.CommRing α] (pt : Obelisk.Pt α Θ) :
  Obelisk.Readings.Block.det pt = (1 - pt.h) ^ 2 - pt.r ^ 2
-/
#guard_msgs in
#check Obelisk.Readings.Block.det_eq

/--
info: 'Obelisk.Readings.Block.two_det_eq_permAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.two_det_eq_permAt

/--
info: Obelisk.Readings.Block.two_det_eq_permAt {α Θ : Type} [Lean.Grind.CommRing α] (pt : Obelisk.Pt α Θ) :
  2 * Obelisk.Readings.Block.det pt = Obelisk.Readings.PermanentCone.permAt pt - 2
-/
#guard_msgs in
#check Obelisk.Readings.Block.two_det_eq_permAt

/--
info: 'Obelisk.Readings.Block.block_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.block_swap

/--
info: Obelisk.Readings.Block.block_swap {α Θ : Type} [Lean.Grind.CommRing α] (pt : Obelisk.Pt α Θ) :
  Obelisk.Readings.Block.block (Obelisk.swap pt) = Obelisk.Readings.Block.colSwap (Obelisk.Readings.Block.block pt)
-/
#guard_msgs in
#check Obelisk.Readings.Block.block_swap

/--
info: 'Obelisk.Readings.Block.perm2_colSwap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.perm2_colSwap

/--
info: Obelisk.Readings.Block.perm2_colSwap {α : Type} [Lean.Grind.CommRing α] (a b c d : α) :
  Obelisk.Readings.PermanentCone.perm2 b a d c = Obelisk.Readings.PermanentCone.perm2 a b c d
-/
#guard_msgs in
#check Obelisk.Readings.Block.perm2_colSwap

/--
info: 'Obelisk.Readings.Block.det2_colSwap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.det2_colSwap

/--
info: Obelisk.Readings.Block.det2_colSwap {α : Type} [Lean.Grind.CommRing α] (a b c d : α) :
  Obelisk.Readings.Block.det2 b a d c = -Obelisk.Readings.Block.det2 a b c d
-/
#guard_msgs in
#check Obelisk.Readings.Block.det2_colSwap

/--
info: 'Obelisk.Readings.Block.perm_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.perm_swap

/--
info: Obelisk.Readings.Block.perm_swap {α Θ : Type} [Lean.Grind.CommRing α] (pt : Obelisk.Pt α Θ) :
  Obelisk.Readings.Block.perm (Obelisk.swap pt) = Obelisk.Readings.Block.perm pt
-/
#guard_msgs in
#check Obelisk.Readings.Block.perm_swap

/--
info: 'Obelisk.Readings.Block.det_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.det_swap

/--
info: Obelisk.Readings.Block.det_swap {α Θ : Type} [Lean.Grind.CommRing α] (pt : Obelisk.Pt α Θ) :
  Obelisk.Readings.Block.det (Obelisk.swap pt) = -Obelisk.Readings.Block.det pt
-/
#guard_msgs in
#check Obelisk.Readings.Block.det_swap

/--
info: 'Obelisk.Readings.Block.perm_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.perm_contract

/--
info: Obelisk.Readings.Block.perm_contract {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (pt : Obelisk.Pt α Θ) :
  Obelisk.Readings.Block.perm (Obelisk.contract c pt) = c ^ 2 * Obelisk.Readings.Block.perm pt
-/
#guard_msgs in
#check Obelisk.Readings.Block.perm_contract

/--
info: 'Obelisk.Readings.Block.det_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.det_contract

/--
info: Obelisk.Readings.Block.det_contract {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (pt : Obelisk.Pt α Θ) :
  Obelisk.Readings.Block.det (Obelisk.contract c pt) = c ^ 2 * Obelisk.Readings.Block.det pt
-/
#guard_msgs in
#check Obelisk.Readings.Block.det_contract

/--
info: def Obelisk.Readings.Block.bethe2 : {α : Type} → [Lean.Grind.CommRing α] → [LE α] → α → α → α → α → α :=
fun {α : Type} [Lean.Grind.CommRing α] [LE α] (a b c d : α) => if a * d ≤ b * c then b * c else a * d
-/
#guard_msgs in
#print Obelisk.Readings.Block.bethe2

/--
info: def Obelisk.Readings.Block.bethe : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → Obelisk.Pt α Θ → α :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] (pt : Obelisk.Pt α Θ) =>
  Obelisk.Readings.Block.bethe2 (Obelisk.Readings.Block.block pt).fst (Obelisk.Readings.Block.block pt).snd.fst
    (Obelisk.Readings.Block.block pt).snd.snd.fst (Obelisk.Readings.Block.block pt).snd.snd.snd
-/
#guard_msgs in
#print Obelisk.Readings.Block.bethe

/--
info: 'Obelisk.Readings.Block.bethe2_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.bethe2_comm

/--
info: Obelisk.Readings.Block.bethe2_comm {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (a b c d : α) :
  Obelisk.Readings.Block.bethe2 b a d c = Obelisk.Readings.Block.bethe2 a b c d
-/
#guard_msgs in
#check Obelisk.Readings.Block.bethe2_comm

/--
info: 'Obelisk.Readings.Block.bethe_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.bethe_swap

/--
info: Obelisk.Readings.Block.bethe_swap {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (pt : Obelisk.Pt α Θ) :
  Obelisk.Readings.Block.bethe (Obelisk.swap pt) = Obelisk.Readings.Block.bethe pt
-/
#guard_msgs in
#check Obelisk.Readings.Block.bethe_swap

/--
info: 'Obelisk.Readings.Block.bethe_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.bethe_eq

/--
info: Obelisk.Readings.Block.bethe_eq {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (pt : Obelisk.Pt α Θ) :
  Obelisk.Readings.Block.bethe pt = if (1 - pt.h) ^ 2 ≤ pt.r ^ 2 then pt.r ^ 2 else (1 - pt.h) ^ 2
-/
#guard_msgs in
#check Obelisk.Readings.Block.bethe_eq

/--
info: 'Obelisk.Readings.Block.sq_lt_sq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.sq_lt_sq_iff

/--
info: Obelisk.Readings.Block.sq_lt_sq_iff {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (u v : α) (hu : 0 ≤ u) (hv : 0 ≤ v) : v ^ 2 < u ^ 2 ↔ v < u
-/
#guard_msgs in
#check Obelisk.Readings.Block.sq_lt_sq_iff

/--
info: 'Obelisk.Readings.Block.sq_eq_sq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.sq_eq_sq_iff

/--
info: Obelisk.Readings.Block.sq_eq_sq_iff {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (u v : α) (hu : 0 ≤ u) (hv : 0 ≤ v) : v ^ 2 = u ^ 2 ↔ v = u
-/
#guard_msgs in
#check Obelisk.Readings.Block.sq_eq_sq_iff

/--
info: 'Obelisk.Readings.Block.bethe_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.bethe_interior

/--
info: Obelisk.Readings.Block.bethe_interior {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (pt : Obelisk.Pt α Θ) (hr : 0 ≤ pt.r) (hi : pt.r < 1 - pt.h) :
  Obelisk.Readings.Block.bethe pt = (1 - pt.h) ^ 2
-/
#guard_msgs in
#check Obelisk.Readings.Block.bethe_interior

/--
info: 'Obelisk.Readings.Block.sq_le_sq_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.sq_le_sq_cell

/--
info: Obelisk.Readings.Block.sq_le_sq_cell {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (pt : Obelisk.Pt α Θ) (hc : Obelisk.IsCell pt) :
  (1 - pt.h) ^ 2 ≤ pt.r ^ 2
-/
#guard_msgs in
#check Obelisk.Readings.Block.sq_le_sq_cell

/--
info: 'Obelisk.Readings.Block.bethe_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.bethe_cell

/--
info: Obelisk.Readings.Block.bethe_cell {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (pt : Obelisk.Pt α Θ) (hc : Obelisk.IsCell pt) :
  Obelisk.Readings.Block.bethe pt = pt.r ^ 2
-/
#guard_msgs in
#check Obelisk.Readings.Block.bethe_cell

/--
info: 'Obelisk.Readings.Block.tie_iff_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.tie_iff_boundary

/--
info: Obelisk.Readings.Block.tie_iff_boundary {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (pt : Obelisk.Pt α Θ) (hr : 0 ≤ pt.r) (hh : pt.h ≤ 1) :
  Obelisk.Readings.Block.perm pt = 2 * Obelisk.Readings.Block.bethe pt ↔ pt.r = 1 - pt.h
-/
#guard_msgs in
#check Obelisk.Readings.Block.tie_iff_boundary

/--
info: 'Obelisk.Readings.Block.perm_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.perm_cell

/--
info: Obelisk.Readings.Block.perm_cell {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (pt : Obelisk.Pt α Θ) (hc : Obelisk.IsCell pt) :
  Obelisk.Readings.Block.perm pt = Obelisk.Readings.Block.bethe pt + (1 - pt.h) ^ 2
-/
#guard_msgs in
#check Obelisk.Readings.Block.perm_cell

/--
info: 'Obelisk.Readings.Block.sq_mul_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.sq_mul_le_iff

/--
info: Obelisk.Readings.Block.sq_mul_le_iff {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c u v : α) (hc : c ≠ 0) : c ^ 2 * u ≤ c ^ 2 * v ↔ u ≤ v
-/
#guard_msgs in
#check Obelisk.Readings.Block.sq_mul_le_iff

/--
info: 'Obelisk.Readings.Block.bethe_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.bethe_contract

/--
info: Obelisk.Readings.Block.bethe_contract {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) (pt : Obelisk.Pt α Θ) :
  Obelisk.Readings.Block.bethe (Obelisk.contract c pt) = c ^ 2 * Obelisk.Readings.Block.bethe pt
-/
#guard_msgs in
#check Obelisk.Readings.Block.bethe_contract

/--
info: 'Obelisk.Readings.Block.pair_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.pair_contract

/--
info: Obelisk.Readings.Block.pair_contract {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) (pt : Obelisk.Pt α Θ) :
  Obelisk.Readings.Block.perm (Obelisk.contract c pt) * Obelisk.Readings.Block.bethe pt =
    Obelisk.Readings.Block.perm pt * Obelisk.Readings.Block.bethe (Obelisk.contract c pt)
-/
#guard_msgs in
#check Obelisk.Readings.Block.pair_contract

/--
info: 'Obelisk.Readings.Block.bethe2_le_perm2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.bethe2_le_perm2

/--
info: Obelisk.Readings.Block.bethe2_le_perm2 {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (a b c d : α) (h1 : 0 ≤ a * d) (h2 : 0 ≤ b * c) :
  Obelisk.Readings.Block.bethe2 a b c d ≤ Obelisk.Readings.PermanentCone.perm2 a b c d
-/
#guard_msgs in
#check Obelisk.Readings.Block.bethe2_le_perm2

/--
info: 'Obelisk.Readings.Block.perm2_le_two_bethe2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.perm2_le_two_bethe2

/--
info: Obelisk.Readings.Block.perm2_le_two_bethe2 {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (a b c d : α) :
  Obelisk.Readings.PermanentCone.perm2 a b c d ≤ 2 * Obelisk.Readings.Block.bethe2 a b c d
-/
#guard_msgs in
#check Obelisk.Readings.Block.perm2_le_two_bethe2

/--
info: 'Obelisk.Readings.Block.tie_iff_det_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.tie_iff_det_zero

/--
info: Obelisk.Readings.Block.tie_iff_det_zero {α : Type} [Lean.Grind.CommRing α] [LE α] (a b c d : α) :
  Obelisk.Readings.PermanentCone.perm2 a b c d = 2 * Obelisk.Readings.Block.bethe2 a b c d ↔
    Obelisk.Readings.Block.det2 a b c d = 0
-/
#guard_msgs in
#check Obelisk.Readings.Block.tie_iff_det_zero

/--
info: 'Obelisk.Readings.Block.sq_le_sq_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.sq_le_sq_of_le

/--
info: Obelisk.Readings.Block.sq_le_sq_of_le {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (x y : α) (hx : 0 ≤ x) (h : x ≤ y) : x ^ 2 ≤ y ^ 2
-/
#guard_msgs in
#check Obelisk.Readings.Block.sq_le_sq_of_le

/--
info: 'Obelisk.Readings.Block.bethe_interior_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.bethe_interior_le

/--
info: Obelisk.Readings.Block.bethe_interior_le {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (pt : Obelisk.Pt α Θ) (hr : 0 ≤ pt.r) (hi : pt.r ≤ 1 - pt.h) :
  Obelisk.Readings.Block.bethe pt = (1 - pt.h) ^ 2
-/
#guard_msgs in
#check Obelisk.Readings.Block.bethe_interior_le

/--
info: 'Obelisk.Readings.Block.bethe_swapSide' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.bethe_swapSide

/--
info: Obelisk.Readings.Block.bethe_swapSide {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (pt : Obelisk.Pt α Θ) (hD : 0 ≤ 1 - pt.h) (h : 1 - pt.h ≤ pt.r) :
  Obelisk.Readings.Block.bethe pt = pt.r ^ 2
-/
#guard_msgs in
#check Obelisk.Readings.Block.bethe_swapSide

/--
info: 'Obelisk.Readings.Block.perm_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.perm_gap

/--
info: Obelisk.Readings.Block.perm_gap {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (pt : Obelisk.Pt α Θ) (hD : 0 ≤ 1 - pt.h) (h : 1 - pt.h ≤ pt.r) :
  Obelisk.Readings.Block.perm pt = Obelisk.Readings.Block.bethe pt + (1 - pt.h) ^ 2
-/
#guard_msgs in
#check Obelisk.Readings.Block.perm_gap

/--
info: 'Obelisk.Readings.Block.perm_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.perm_form

/--
info: Obelisk.Readings.Block.perm_form {α : Type} [Lean.Grind.CommRing α] (al be ga de : α) :
  Obelisk.Readings.PermanentCone.perm2 (al + ga) (be - de) (be + de) (al - ga) = al * al + be * be - ga * ga - de * de
-/
#guard_msgs in
#check Obelisk.Readings.Block.perm_form

/--
info: 'Obelisk.Readings.Block.det_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.det_form

/--
info: Obelisk.Readings.Block.det_form {α : Type} [Lean.Grind.CommRing α] (al be ga de : α) :
  Obelisk.Readings.Block.det2 (al + ga) (be - de) (be + de) (al - ga) = al * al - be * be - ga * ga + de * de
-/
#guard_msgs in
#check Obelisk.Readings.Block.det_form

/--
info: 'Obelisk.Readings.Block.det_is_perm_flipped' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.det_is_perm_flipped

/--
info: Obelisk.Readings.Block.det_is_perm_flipped {α : Type} [Lean.Grind.CommRing α] (a b c d : α) :
  Obelisk.Readings.Block.det2 a b c d = Obelisk.Readings.PermanentCone.perm2 a (-b) c d
-/
#guard_msgs in
#check Obelisk.Readings.Block.det_is_perm_flipped

/--
info: 'Obelisk.Readings.Block.block_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.block_form

/--
info: Obelisk.Readings.Block.block_form {α Θ : Type} [Lean.Grind.CommRing α] (pt : Obelisk.Pt α Θ) :
  Obelisk.Readings.Block.block pt = (1 - pt.h + 0, pt.r - 0, pt.r + 0, 1 - pt.h - 0)
-/
#guard_msgs in
#check Obelisk.Readings.Block.block_form

/--
info: 'Obelisk.Readings.Block.unit_square_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.unit_square_perm

/--
info: Obelisk.Readings.Block.unit_square_perm {α : Type} [Lean.Grind.CommRing α] (m s p q : α) :
  Obelisk.Readings.PermanentCone.perm2 (m + s + p + q) (m - s + p - q) (m - s - p + q) (m + s - p - q) =
    2 * (m * m + s * s - p * p - q * q)
-/
#guard_msgs in
#check Obelisk.Readings.Block.unit_square_perm

/--
info: 'Obelisk.Readings.Block.unit_square_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.unit_square_det

/--
info: Obelisk.Readings.Block.unit_square_det {α : Type} [Lean.Grind.CommRing α] (m s p q : α) :
  Obelisk.Readings.Block.det2 (m + s + p + q) (m - s + p - q) (m - s - p + q) (m + s - p - q) = 4 * m * s - 4 * p * q
-/
#guard_msgs in
#check Obelisk.Readings.Block.unit_square_det

/--
info: 'Obelisk.Readings.Block.det_table2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.det_table2

/--
info: Obelisk.Readings.Block.det_table2 {α : Type} [Lean.Grind.CommRing α] (s p q : α) :
  Obelisk.Readings.Block.det2 (1 + (Obelisk.Readings.PermanentCone.table2 s p q).fst)
      (1 + (Obelisk.Readings.PermanentCone.table2 s p q).snd.fst)
      (1 + (Obelisk.Readings.PermanentCone.table2 s p q).snd.snd.fst)
      (1 + (Obelisk.Readings.PermanentCone.table2 s p q).snd.snd.snd) =
    4 * (s - p * q)
-/
#guard_msgs in
#check Obelisk.Readings.Block.det_table2

/--
info: def Obelisk.Readings.Block.om : {α : Type} → [Lean.Grind.CommRing α] → α → α → α → α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (a al b be : α) => a * be - al * b
-/
#guard_msgs in
#print Obelisk.Readings.Block.om

/--
info: 'Obelisk.Readings.Block.signed_swap_keeps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.signed_swap_keeps

/--
info: Obelisk.Readings.Block.signed_swap_keeps {α : Type} [Lean.Grind.CommRing α] (a al b be : α) :
  Obelisk.Readings.Block.om al (-a) be (-b) = Obelisk.Readings.Block.om a al b be
-/
#guard_msgs in
#check Obelisk.Readings.Block.signed_swap_keeps

/--
info: 'Obelisk.Readings.Block.plain_swap_negates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.plain_swap_negates

/--
info: Obelisk.Readings.Block.plain_swap_negates {α : Type} [Lean.Grind.CommRing α] (a al b be : α) :
  Obelisk.Readings.Block.om al a be b = -Obelisk.Readings.Block.om a al b be
-/
#guard_msgs in
#check Obelisk.Readings.Block.plain_swap_negates

/--
info: def Obelisk.Readings.Block.mul2 : {α : Type} →
  [Lean.Grind.CommRing α] → α × α × α × α → α × α × α × α → α × α × α × α :=
fun {α : Type} [Lean.Grind.CommRing α] (m n : α × α × α × α) =>
  (m.fst * n.fst + m.snd.fst * n.snd.snd.fst, m.fst * n.snd.fst + m.snd.fst * n.snd.snd.snd,
    m.snd.snd.fst * n.fst + m.snd.snd.snd * n.snd.snd.fst, m.snd.snd.fst * n.snd.fst + m.snd.snd.snd * n.snd.snd.snd)
-/
#guard_msgs in
#print Obelisk.Readings.Block.mul2

/--
info: 'Obelisk.Readings.Block.clifford_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.clifford_square

/--
info: Obelisk.Readings.Block.clifford_square {α : Type} [Lean.Grind.CommRing α] (a b : α) :
  Obelisk.Readings.Block.mul2 (a, b, b, -a) (a, b, b, -a) = (a * a + b * b, 0, 0, a * a + b * b)
-/
#guard_msgs in
#check Obelisk.Readings.Block.clifford_square

/--
info: 'Obelisk.Readings.Block.block_clifford' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.block_clifford

/--
info: Obelisk.Readings.Block.block_clifford {α Θ : Type} [Lean.Grind.CommRing α] (pt : Obelisk.Pt α Θ) :
  Obelisk.Readings.Block.block pt = (1 - pt.h + 0, pt.r, pt.r, 1 - pt.h - 0)
-/
#guard_msgs in
#check Obelisk.Readings.Block.block_clifford

/--
info: 'Obelisk.Readings.Block.plain_swap_keeps_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.plain_swap_keeps_iff

/--
info: Obelisk.Readings.Block.plain_swap_keeps_iff (n : Int) :
  (∀ (a al b be : Int), n ∣ Obelisk.Readings.Block.om al a be b - Obelisk.Readings.Block.om a al b be) ↔ n ∣ 2
-/
#guard_msgs in
#check Obelisk.Readings.Block.plain_swap_keeps_iff

/--
info: def Obelisk.Readings.Block.Psd2 : {α : Type} → [Lean.Grind.CommRing α] → [LE α] → α → α → α → Prop :=
fun {α : Type} [Lean.Grind.CommRing α] [LE α] (p q s : α) => 0 ≤ p ∧ 0 ≤ s ∧ 0 ≤ p * s - q * q
-/
#guard_msgs in
#print Obelisk.Readings.Block.Psd2

/--
info: 'Obelisk.Readings.Block.clifford_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.clifford_cone

/--
info: Obelisk.Readings.Block.clifford_cone {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (t a b : α) :
  Obelisk.Readings.Block.Psd2 (t + a) b (t - a) ↔ 0 ≤ t ∧ a * a + b * b ≤ t * t
-/
#guard_msgs in
#check Obelisk.Readings.Block.clifford_cone

/--
info: 'Obelisk.Readings.Block.block_psd_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.block_psd_iff

/--
info: Obelisk.Readings.Block.block_psd_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (pt : Obelisk.Pt α Θ) (hr : 0 ≤ pt.r) :
  Obelisk.Readings.Block.Psd2 (Obelisk.Readings.Block.block pt).fst (Obelisk.Readings.Block.block pt).snd.fst
      (Obelisk.Readings.Block.block pt).snd.snd.snd ↔
    pt.r ≤ 1 - pt.h
-/
#guard_msgs in
#check Obelisk.Readings.Block.block_psd_iff
