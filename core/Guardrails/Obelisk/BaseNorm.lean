import Obelisk.BaseNorm

/-! # Guard entries for `Obelisk.BaseNorm`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## The cone's own norm — `Obelisk/BaseNorm.lean` -/

/--
info: def Obelisk.BaseNorm.absA : {α : Type} → [Lean.Grind.CommRing α] → [LE α] → α → α :=
fun {α : Type} [Lean.Grind.CommRing α] [LE α] (x : α) => if 0 ≤ x then x else -x
-/
#guard_msgs in
#print Obelisk.BaseNorm.absA

/--
info: def Obelisk.BaseNorm.maxA : {α : Type} → [LE α] → α → α → α :=
fun {α : Type} [LE α] (x y : α) => if x ≤ y then y else x
-/
#guard_msgs in
#print Obelisk.BaseNorm.maxA

/--
info: def Obelisk.BaseNorm.InK : {α : Type} → [Lean.Grind.CommRing α] → [LE α] → α → α → α → Prop :=
fun {α : Type} [Lean.Grind.CommRing α] [LE α] (m D v : α) => -(m * D) ≤ v ∧ v ≤ m * D
-/
#guard_msgs in
#print Obelisk.BaseNorm.InK

/--
info: def Obelisk.BaseNorm.baseNorm : {α : Type} → [Lean.Grind.CommRing α] → [LE α] → α → α → α → α :=
fun {α : Type} [Lean.Grind.CommRing α] [LE α] (k D v : α) =>
  Obelisk.BaseNorm.maxA (Obelisk.BaseNorm.absA D) (k * Obelisk.BaseNorm.absA v)
-/
#guard_msgs in
#print Obelisk.BaseNorm.baseNorm

/--
info: 'Obelisk.BaseNorm.absA_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.BaseNorm.absA_nonneg

/--
info: Obelisk.BaseNorm.absA_nonneg {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (x : α) : 0 ≤ Obelisk.BaseNorm.absA x
-/
#guard_msgs in
#check Obelisk.BaseNorm.absA_nonneg

/--
info: 'Obelisk.BaseNorm.le_absA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.BaseNorm.le_absA

/--
info: Obelisk.BaseNorm.le_absA {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (x : α) : x ≤ Obelisk.BaseNorm.absA x ∧ -x ≤ Obelisk.BaseNorm.absA x
-/
#guard_msgs in
#check Obelisk.BaseNorm.le_absA

/--
info: 'Obelisk.BaseNorm.absA_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.BaseNorm.absA_le_iff

/--
info: Obelisk.BaseNorm.absA_le_iff {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (x c : α) : Obelisk.BaseNorm.absA x ≤ c ↔ x ≤ c ∧ -x ≤ c
-/
#guard_msgs in
#check Obelisk.BaseNorm.absA_le_iff

/--
info: 'Obelisk.BaseNorm.maxA_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.BaseNorm.maxA_le_iff

/--
info: Obelisk.BaseNorm.maxA_le_iff {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (x y c : α) : Obelisk.BaseNorm.maxA x y ≤ c ↔ x ≤ c ∧ y ≤ c
-/
#guard_msgs in
#check Obelisk.BaseNorm.maxA_le_iff

/--
info: 'Obelisk.BaseNorm.maxA_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.BaseNorm.maxA_comm

/--
info: Obelisk.BaseNorm.maxA_comm {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (x y : α) : Obelisk.BaseNorm.maxA x y = Obelisk.BaseNorm.maxA y x
-/
#guard_msgs in
#check Obelisk.BaseNorm.maxA_comm

/--
info: 'Obelisk.BaseNorm.mul_absA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.BaseNorm.mul_absA

/--
info: Obelisk.BaseNorm.mul_absA {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (k x : α) (hk : 0 ≤ k) : k * Obelisk.BaseNorm.absA x = Obelisk.BaseNorm.absA (k * x)
-/
#guard_msgs in
#check Obelisk.BaseNorm.mul_absA

/--
info: 'Obelisk.BaseNorm.baseNorm_le_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.BaseNorm.baseNorm_le_split

/--
info: Obelisk.BaseNorm.baseNorm_le_split {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m k : α) (hm : 0 < m) (hk : 0 < k) (inv : m * k = 1)
  (Da va Db vb : α) (ha : Obelisk.BaseNorm.InK m Da va) (hb : Obelisk.BaseNorm.InK m Db vb) :
  Obelisk.BaseNorm.baseNorm k (Da - Db) (va - vb) ≤ Da + Db
-/
#guard_msgs in
#check Obelisk.BaseNorm.baseNorm_le_split

/--
info: 'Obelisk.BaseNorm.edge_inK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.BaseNorm.edge_inK

/--
info: Obelisk.BaseNorm.edge_inK (m a : Rat) (hm : 0 < m) (ha : 0 ≤ a) :
  Obelisk.BaseNorm.InK m a (m * a) ∧ Obelisk.BaseNorm.InK m a (-(m * a))
-/
#guard_msgs in
#check Obelisk.BaseNorm.edge_inK

/--
info: 'Obelisk.BaseNorm.baseNorm_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.BaseNorm.baseNorm_attained

/--
info: Obelisk.BaseNorm.baseNorm_attained (m k : Rat) (hm : 0 < m) (inv : m * k = 1) (D v : Rat) :
  ∃ (Da : Rat),
    ∃ (va : Rat),
      ∃ (Db : Rat),
        ∃ (vb : Rat),
          Obelisk.BaseNorm.InK m Da va ∧
            Obelisk.BaseNorm.InK m Db vb ∧ Da - Db = D ∧ va - vb = v ∧ Da + Db = Obelisk.BaseNorm.baseNorm k D v
-/
#guard_msgs in
#check Obelisk.BaseNorm.baseNorm_attained

/--
info: 'Obelisk.BaseNorm.setpoints_land_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.BaseNorm.setpoints_land_iff

/--
info: Obelisk.BaseNorm.setpoints_land_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m k : α) (hm : 0 < m) (hk : 0 < k) (inv : m * k = 1)
  (p : Obelisk.Pt α Θ) :
  Obelisk.Slope.cone m (Obelisk.Slope.radial m p) ∧ Obelisk.Slope.cone m (Obelisk.Slope.vertical k p) ↔
    0 ≤ 1 - p.h ∧ 0 ≤ p.r ∧ Obelisk.BaseNorm.baseNorm k (1 - p.h) p.r ≤ 1
-/
#guard_msgs in
#check Obelisk.BaseNorm.setpoints_land_iff

/--
info: 'Obelisk.BaseNorm.arms_equal_baseNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.BaseNorm.arms_equal_baseNorm

/--
info: Obelisk.BaseNorm.arms_equal_baseNorm {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m k : α) (hk : 0 < k) (inv : m * k = 1) (p : Obelisk.Pt α Θ) :
  Obelisk.BaseNorm.baseNorm k 0 (p.r - (Obelisk.Slope.radial m p).r) =
    Obelisk.BaseNorm.baseNorm k (1 - p.h - (1 - (Obelisk.Slope.vertical k p).h)) 0
-/
#guard_msgs in
#check Obelisk.BaseNorm.arms_equal_baseNorm

/--
info: 'Obelisk.BaseNorm.slopeSwap_isometry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.BaseNorm.slopeSwap_isometry

/--
info: Obelisk.BaseNorm.slopeSwap_isometry {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m k : α) (hk : 0 < k) (inv : m * k = 1) (p q : Obelisk.Pt α Θ) :
  Obelisk.BaseNorm.baseNorm k (1 - (Obelisk.Slope.slopeSwap m k p).h - (1 - (Obelisk.Slope.slopeSwap m k q).h))
      ((Obelisk.Slope.slopeSwap m k p).r - (Obelisk.Slope.slopeSwap m k q).r) =
    Obelisk.BaseNorm.baseNorm k (1 - p.h - (1 - q.h)) (p.r - q.r)
-/
#guard_msgs in
#check Obelisk.BaseNorm.slopeSwap_isometry
