import ObeliskV6.Forms.SquareOrder

/-! # Guard entries for `ObeliskV6.Forms.SquareOrder`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.SquareOrder — `core/ObeliskV6/Forms/SquareOrder.lean` -/

/--
info: structure ObeliskV6.Forms.SquareOrder.SquareRules (F : Type) [Lean.Grind.Field F] : Prop
number of parameters: 2
fields:
  ObeliskV6.Forms.SquareOrder.SquareRules.add : ∀ (x y : F),
      ObeliskV6.Forms.SquareClass.IsSquare x →
        ObeliskV6.Forms.SquareClass.IsSquare y → ObeliskV6.Forms.SquareClass.IsSquare (x + y)
  ObeliskV6.Forms.SquareOrder.SquareRules.total : ∀ (x : F),
      ObeliskV6.Forms.SquareClass.IsSquare x ∨ ObeliskV6.Forms.SquareClass.IsSquare (-x)
  ObeliskV6.Forms.SquareOrder.SquareRules.neg_one : ¬ObeliskV6.Forms.SquareClass.IsSquare (-1)
constructor:
  ObeliskV6.Forms.SquareOrder.SquareRules.mk {F : Type} [Lean.Grind.Field F]
    (add :
      ∀ (x y : F),
        ObeliskV6.Forms.SquareClass.IsSquare x →
          ObeliskV6.Forms.SquareClass.IsSquare y → ObeliskV6.Forms.SquareClass.IsSquare (x + y))
    (total : ∀ (x : F), ObeliskV6.Forms.SquareClass.IsSquare x ∨ ObeliskV6.Forms.SquareClass.IsSquare (-x))
    (neg_one : ¬ObeliskV6.Forms.SquareClass.IsSquare (-1)) : ObeliskV6.Forms.SquareOrder.SquareRules F
-/
#guard_msgs in
#print ObeliskV6.Forms.SquareOrder.SquareRules

/--
info: def ObeliskV6.Forms.SquareOrder.Le : {F : Type} → [Lean.Grind.Field F] → F → F → Prop :=
fun {F : Type} [Lean.Grind.Field F] (x y : F) => ObeliskV6.Forms.SquareClass.IsSquare (y - x)
-/
#guard_msgs in
#print ObeliskV6.Forms.SquareOrder.Le

/--
info: def ObeliskV6.Forms.SquareOrder.Lt : {F : Type} → [Lean.Grind.Field F] → F → F → Prop :=
fun {F : Type} [Lean.Grind.Field F] (x y : F) => ObeliskV6.Forms.SquareOrder.Le x y ∧ x ≠ y
-/
#guard_msgs in
#print ObeliskV6.Forms.SquareOrder.Lt

/--
info: 'ObeliskV6.Forms.SquareOrder.two_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SquareOrder.two_ne_zero

/--
info: ObeliskV6.Forms.SquareOrder.two_ne_zero {F : Type} [Lean.Grind.Field F]
  (R : ObeliskV6.Forms.SquareOrder.SquareRules F) : 2 ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Forms.SquareOrder.two_ne_zero

/--
info: 'ObeliskV6.Forms.SquareOrder.square_antisymm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SquareOrder.square_antisymm

/--
info: ObeliskV6.Forms.SquareOrder.square_antisymm {F : Type} [Lean.Grind.Field F]
  (R : ObeliskV6.Forms.SquareOrder.SquareRules F) (x : F) (h1 : ObeliskV6.Forms.SquareClass.IsSquare x)
  (h2 : ObeliskV6.Forms.SquareClass.IsSquare (-x)) : x = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.SquareOrder.square_antisymm

/--
info: 'ObeliskV6.Forms.SquareOrder.le_refl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SquareOrder.le_refl

/--
info: ObeliskV6.Forms.SquareOrder.le_refl {F : Type} [Lean.Grind.Field F] (x : F) : ObeliskV6.Forms.SquareOrder.Le x x
-/
#guard_msgs in
#check ObeliskV6.Forms.SquareOrder.le_refl

/--
info: 'ObeliskV6.Forms.SquareOrder.le_trans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SquareOrder.le_trans

/--
info: ObeliskV6.Forms.SquareOrder.le_trans {F : Type} [Lean.Grind.Field F] (R : ObeliskV6.Forms.SquareOrder.SquareRules F)
  {x y z : F} (h1 : ObeliskV6.Forms.SquareOrder.Le x y) (h2 : ObeliskV6.Forms.SquareOrder.Le y z) :
  ObeliskV6.Forms.SquareOrder.Le x z
-/
#guard_msgs in
#check ObeliskV6.Forms.SquareOrder.le_trans

/--
info: 'ObeliskV6.Forms.SquareOrder.le_antisymm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SquareOrder.le_antisymm

/--
info: ObeliskV6.Forms.SquareOrder.le_antisymm {F : Type} [Lean.Grind.Field F] (R : ObeliskV6.Forms.SquareOrder.SquareRules F)
  {x y : F} (h1 : ObeliskV6.Forms.SquareOrder.Le x y) (h2 : ObeliskV6.Forms.SquareOrder.Le y x) : x = y
-/
#guard_msgs in
#check ObeliskV6.Forms.SquareOrder.le_antisymm

/--
info: 'ObeliskV6.Forms.SquareOrder.le_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SquareOrder.le_total

/--
info: ObeliskV6.Forms.SquareOrder.le_total {F : Type} [Lean.Grind.Field F] (R : ObeliskV6.Forms.SquareOrder.SquareRules F)
  (x y : F) : ObeliskV6.Forms.SquareOrder.Le x y ∨ ObeliskV6.Forms.SquareOrder.Le y x
-/
#guard_msgs in
#check ObeliskV6.Forms.SquareOrder.le_total

/--
info: 'ObeliskV6.Forms.SquareOrder.add_le_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SquareOrder.add_le_add_right

/--
info: ObeliskV6.Forms.SquareOrder.add_le_add_right {F : Type} [Lean.Grind.Field F] {x y : F}
  (h : ObeliskV6.Forms.SquareOrder.Le x y) (z : F) : ObeliskV6.Forms.SquareOrder.Le (x + z) (y + z)
-/
#guard_msgs in
#check ObeliskV6.Forms.SquareOrder.add_le_add_right

/--
info: 'ObeliskV6.Forms.SquareOrder.mul_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SquareOrder.mul_nonneg

/--
info: ObeliskV6.Forms.SquareOrder.mul_nonneg {F : Type} [Lean.Grind.Field F] {x y : F}
  (hx : ObeliskV6.Forms.SquareOrder.Le 0 x) (hy : ObeliskV6.Forms.SquareOrder.Le 0 y) :
  ObeliskV6.Forms.SquareOrder.Le 0 (x * y)
-/
#guard_msgs in
#check ObeliskV6.Forms.SquareOrder.mul_nonneg

/--
info: 'ObeliskV6.Forms.SquareOrder.port_iff_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SquareOrder.port_iff_nonneg

/--
info: ObeliskV6.Forms.SquareOrder.port_iff_nonneg {F : Type} [Lean.Grind.Field F]
  (R : ObeliskV6.Forms.SquareOrder.SquareRules F) (A : ObeliskV6.Forms.SquareClass.T F) :
  (∃ (u : F), ∃ (w : F), ObeliskV6.Forms.SquareClass.IsPort A u w) ↔ ObeliskV6.Forms.SquareOrder.Le 0 A.sq
-/
#guard_msgs in
#check ObeliskV6.Forms.SquareOrder.port_iff_nonneg

/--
info: 'ObeliskV6.Forms.SquareOrder.no_port_iff_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SquareOrder.no_port_iff_neg

/--
info: ObeliskV6.Forms.SquareOrder.no_port_iff_neg {F : Type} [Lean.Grind.Field F]
  (R : ObeliskV6.Forms.SquareOrder.SquareRules F) (A : ObeliskV6.Forms.SquareClass.T F) :
  (¬∃ (u : F), ∃ (w : F), ObeliskV6.Forms.SquareClass.IsPort A u w) ↔ ObeliskV6.Forms.SquareOrder.Lt A.sq 0
-/
#guard_msgs in
#check ObeliskV6.Forms.SquareOrder.no_port_iff_neg

/--
info: 'ObeliskV6.Forms.SquareOrder.escape_iff_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SquareOrder.escape_iff_neg

/--
info: ObeliskV6.Forms.SquareOrder.escape_iff_neg {F : Type} [Lean.Grind.Field F]
  (R : ObeliskV6.Forms.SquareOrder.SquareRules F) (A : ObeliskV6.Forms.SquareClass.T F) :
  ObeliskV6.Forms.Diagonal.Escape ObeliskV6.Forms.SquareClass.SameDir (ObeliskV6.Forms.SquareClass.act A) ↔
    ObeliskV6.Forms.SquareOrder.Lt A.sq 0
-/
#guard_msgs in
#check ObeliskV6.Forms.SquareOrder.escape_iff_neg

/--
info: 'ObeliskV6.Forms.SquareOrder.rat_agree_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SquareOrder.rat_agree_iff

/--
info: ObeliskV6.Forms.SquareOrder.rat_agree_iff :
  (∀ (A : ObeliskV6.Forms.SquareClass.T Rat),
      (∃ (u : Rat), ∃ (w : Rat), ObeliskV6.Forms.SquareClass.IsPort A u w) ↔ 0 ≤ A.sq) ↔
    ∀ (x : Rat), 0 ≤ x → ObeliskV6.Forms.SquareClass.IsSquare x
-/
#guard_msgs in
#check ObeliskV6.Forms.SquareOrder.rat_agree_iff

/--
info: 'ObeliskV6.Forms.SquareOrder.rat_disagree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SquareOrder.rat_disagree

/--
info: ObeliskV6.Forms.SquareOrder.rat_disagree :
  { a := 0, b := 3, c := 1 }.sq = 3 ∧
    0 < 3 ∧ ¬∃ (u : Rat), ∃ (w : Rat), ObeliskV6.Forms.SquareClass.IsPort { a := 0, b := 3, c := 1 } u w
-/
#guard_msgs in
#check ObeliskV6.Forms.SquareOrder.rat_disagree

/--
info: 'ObeliskV6.Forms.SquareOrder.rat_S2_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SquareOrder.rat_S2_fails

/--
info: ObeliskV6.Forms.SquareOrder.rat_S2_fails :
  ¬(ObeliskV6.Forms.SquareClass.IsSquare 3 ∨ ObeliskV6.Forms.SquareClass.IsSquare (-3))
-/
#guard_msgs in
#check ObeliskV6.Forms.SquareOrder.rat_S2_fails
