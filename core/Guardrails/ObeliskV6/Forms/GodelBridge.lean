import ObeliskV6.Forms.GodelBridge

/-! # Guard entries for `ObeliskV6.Forms.GodelBridge`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.GodelBridge — `core/ObeliskV6/Forms/GodelBridge.lean` -/

/--
info: 'ObeliskV6.Forms.GodelBridge.lawvere' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.GodelBridge.lawvere

/--
info: ObeliskV6.Forms.GodelBridge.lawvere {R B : Type} (φ : R → R → B) (hφ : ∀ (g : R → B), ∃ (r : R), ∀ (x : R), φ r x = g x)
  (f : B → B) : ∃ (b : B), f b = b
-/
#guard_msgs in
#check ObeliskV6.Forms.GodelBridge.lawvere

/--
info: 'ObeliskV6.Forms.GodelBridge.not_point_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.GodelBridge.not_point_surjective

/--
info: ObeliskV6.Forms.GodelBridge.not_point_surjective {F : Type} [Lean.Grind.Field F] (h2 : 2 ≠ 0) (x : F)
  (hx : ¬ObeliskV6.Forms.SquareClass.IsSquare x) (R : Type) (φ : R → R → ObeliskV6.Forms.SquareClass.Dir F) :
  ∃ (g : R → ObeliskV6.Forms.SquareClass.Dir F),
    ¬∃ (r : R), ∀ (y : R), ObeliskV6.Forms.SquareClass.SameDir (g y) (φ r y)
-/
#guard_msgs in
#check ObeliskV6.Forms.GodelBridge.not_point_surjective

/--
info: 'ObeliskV6.Forms.GodelBridge.not_square_of_neg_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.GodelBridge.not_square_of_neg_square

/--
info: ObeliskV6.Forms.GodelBridge.not_square_of_neg_square {F : Type} [Lean.Grind.Field F]
  (R : ObeliskV6.Forms.SquareOrder.SquareRules F) (x : F) (hx : x ≠ 0) (h : ObeliskV6.Forms.SquareClass.IsSquare (-x)) :
  ¬ObeliskV6.Forms.SquareClass.IsSquare x
-/
#guard_msgs in
#check ObeliskV6.Forms.GodelBridge.not_square_of_neg_square

/--
info: 'ObeliskV6.Forms.GodelBridge.two_classes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.GodelBridge.two_classes

/--
info: ObeliskV6.Forms.GodelBridge.two_classes {F : Type} [Lean.Grind.Field F] (R : ObeliskV6.Forms.SquareOrder.SquareRules F)
  (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
  (ObeliskV6.Forms.SquareClass.IsSquare (x * y) ∨ ObeliskV6.Forms.SquareClass.IsSquare (-(x * y))) ∧
    ¬(ObeliskV6.Forms.SquareClass.IsSquare (x * y) ∧ ObeliskV6.Forms.SquareClass.IsSquare (-(x * y)))
-/
#guard_msgs in
#check ObeliskV6.Forms.GodelBridge.two_classes

/--
info: 'ObeliskV6.Forms.GodelBridge.class_is_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.GodelBridge.class_is_sign

/--
info: ObeliskV6.Forms.GodelBridge.class_is_sign {F : Type} [Lean.Grind.Field F]
  (R : ObeliskV6.Forms.SquareOrder.SquareRules F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
  ObeliskV6.Forms.SquareClass.IsSquare (x * y) ↔
    (ObeliskV6.Forms.SquareClass.IsSquare x ↔ ObeliskV6.Forms.SquareClass.IsSquare y)
-/
#guard_msgs in
#check ObeliskV6.Forms.GodelBridge.class_is_sign

/--
info: 'ObeliskV6.Forms.GodelBridge.no_sqrt6_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.GodelBridge.no_sqrt6_int

/--
info: ObeliskV6.Forms.GodelBridge.no_sqrt6_int (a b : Int) (h : a * a = 6 * (b * b)) : b = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.GodelBridge.no_sqrt6_int

/--
info: 'ObeliskV6.Forms.GodelBridge.rat_not_square_of_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.GodelBridge.rat_not_square_of_int

/--
info: ObeliskV6.Forms.GodelBridge.rat_not_square_of_int {m : Int} (hm : ∀ (a b : Int), a * a = m * (b * b) → b = 0) :
  ¬ObeliskV6.Forms.SquareClass.IsSquare (↑m : Rat)
-/
#guard_msgs in
#check ObeliskV6.Forms.GodelBridge.rat_not_square_of_int

/--
info: 'ObeliskV6.Forms.GodelBridge.sq_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.GodelBridge.sq_scale

/--
info: ObeliskV6.Forms.GodelBridge.sq_scale (k m : Rat) (hk : k ≠ 0) (h : ObeliskV6.Forms.SquareClass.IsSquare (k * k * m)) :
  ObeliskV6.Forms.SquareClass.IsSquare m
-/
#guard_msgs in
#check ObeliskV6.Forms.GodelBridge.sq_scale

/--
info: 'ObeliskV6.Forms.GodelBridge.rat_classes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.GodelBridge.rat_classes

/--
info: ObeliskV6.Forms.GodelBridge.rat_classes :
  ¬ObeliskV6.Forms.SquareClass.IsSquare (1 * 2) ∧
    ¬ObeliskV6.Forms.SquareClass.IsSquare (1 * 3) ∧
      ¬ObeliskV6.Forms.SquareClass.IsSquare (1 * 6) ∧
        ¬ObeliskV6.Forms.SquareClass.IsSquare (2 * 3) ∧
          ¬ObeliskV6.Forms.SquareClass.IsSquare (2 * 6) ∧ ¬ObeliskV6.Forms.SquareClass.IsSquare (3 * 6)
-/
#guard_msgs in
#check ObeliskV6.Forms.GodelBridge.rat_classes

/--
info: def ObeliskV6.Forms.GodelBridge.phi : Rat → Rat → Rat → Prop :=
fun (A B K : Rat) => ∃ (X : Rat), ∃ (Y : Rat), ∃ (Z : Rat), 2 + A * B * K * K + B * Z * Z = X * X + A * Y * Y
-/
#guard_msgs in
#print ObeliskV6.Forms.GodelBridge.phi

/--
info: def ObeliskV6.Forms.GodelBridge.RobinsonSet : Rat → Prop :=
fun (q : Rat) =>
  ∀ (A B : Rat),
    (ObeliskV6.Forms.GodelBridge.phi A B 0 ∧
        ∀ (m : Rat), ObeliskV6.Forms.GodelBridge.phi A B m → ObeliskV6.Forms.GodelBridge.phi A B (m + 1)) →
      ObeliskV6.Forms.GodelBridge.phi A B q
-/
#guard_msgs in
#print ObeliskV6.Forms.GodelBridge.RobinsonSet

/--
info: 'ObeliskV6.Forms.GodelBridge.phi_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.GodelBridge.phi_neg

/--
info: ObeliskV6.Forms.GodelBridge.phi_neg (A B K : Rat) (h : ObeliskV6.Forms.GodelBridge.phi A B K) :
  ObeliskV6.Forms.GodelBridge.phi A B (-K)
-/
#guard_msgs in
#check ObeliskV6.Forms.GodelBridge.phi_neg

/--
info: 'ObeliskV6.Forms.GodelBridge.nat_robinson' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.GodelBridge.nat_robinson

/--
info: ObeliskV6.Forms.GodelBridge.nat_robinson (n : Nat) : ObeliskV6.Forms.GodelBridge.RobinsonSet (↑n : Rat)
-/
#guard_msgs in
#check ObeliskV6.Forms.GodelBridge.nat_robinson

/--
info: 'ObeliskV6.Forms.GodelBridge.int_robinson' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.GodelBridge.int_robinson

/--
info: ObeliskV6.Forms.GodelBridge.int_robinson (n : Int) : ObeliskV6.Forms.GodelBridge.RobinsonSet (↑n : Rat)
-/
#guard_msgs in
#check ObeliskV6.Forms.GodelBridge.int_robinson

/--
info: def ObeliskV6.Forms.GodelBridge.RobinsonHard : Prop :=
∀ (q : Rat), ObeliskV6.Forms.GodelBridge.RobinsonSet q → ∃ (n : Int), q = (↑n : Rat)
-/
#guard_msgs in
#print ObeliskV6.Forms.GodelBridge.RobinsonHard

/--
info: 'ObeliskV6.Forms.GodelBridge.robinson_defines_Z' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.GodelBridge.robinson_defines_Z

/--
info: ObeliskV6.Forms.GodelBridge.robinson_defines_Z (h : ObeliskV6.Forms.GodelBridge.RobinsonHard) (q : Rat) :
  ObeliskV6.Forms.GodelBridge.RobinsonSet q ↔ ∃ (n : Int), q = (↑n : Rat)
-/
#guard_msgs in
#check ObeliskV6.Forms.GodelBridge.robinson_defines_Z
