import ObeliskV6.Forms.SquareClass

/-! # Guard entries for `ObeliskV6.Forms.SquareClass`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.SquareClass — `core/ObeliskV6/Forms/SquareClass.lean` -/

/--
info: structure ObeliskV6.Forms.SquareClass.T (F : Type) : Type
number of parameters: 1
fields:
  ObeliskV6.Forms.SquareClass.T.a : F
  ObeliskV6.Forms.SquareClass.T.b : F
  ObeliskV6.Forms.SquareClass.T.c : F
constructor:
  ObeliskV6.Forms.SquareClass.T.mk {F : Type} (a b c : F) : ObeliskV6.Forms.SquareClass.T F
-/
#guard_msgs in
#print ObeliskV6.Forms.SquareClass.T

/--
info: def ObeliskV6.Forms.SquareClass.T.sq : {F : Type} → [Lean.Grind.Field F] → ObeliskV6.Forms.SquareClass.T F → F :=
fun {F : Type} [Lean.Grind.Field F] (A : ObeliskV6.Forms.SquareClass.T F) => A.a * A.a + A.b * A.c
-/
#guard_msgs in
#print ObeliskV6.Forms.SquareClass.T.sq

/--
info: def ObeliskV6.Forms.SquareClass.T.fixPoly : {F : Type} →
  [Lean.Grind.Field F] → ObeliskV6.Forms.SquareClass.T F → F → F → F :=
fun {F : Type} [Lean.Grind.Field F] (A : ObeliskV6.Forms.SquareClass.T F) (u w : F) =>
  A.c * (u * u) - 2 * A.a * (u * w) - A.b * (w * w)
-/
#guard_msgs in
#print ObeliskV6.Forms.SquareClass.T.fixPoly

/--
info: def ObeliskV6.Forms.SquareClass.T.app : {F : Type} →
  [Lean.Grind.Field F] → ObeliskV6.Forms.SquareClass.T F → F → F → F × F :=
fun {F : Type} [Lean.Grind.Field F] (A : ObeliskV6.Forms.SquareClass.T F) (u w : F) =>
  (A.a * u + A.b * w, A.c * u - A.a * w)
-/
#guard_msgs in
#print ObeliskV6.Forms.SquareClass.T.app

/--
info: def ObeliskV6.Forms.SquareClass.IsPort : {F : Type} →
  [Lean.Grind.Field F] → ObeliskV6.Forms.SquareClass.T F → F → F → Prop :=
fun {F : Type} [Lean.Grind.Field F] (A : ObeliskV6.Forms.SquareClass.T F) (u w : F) =>
  (u ≠ 0 ∨ w ≠ 0) ∧ A.fixPoly u w = 0
-/
#guard_msgs in
#print ObeliskV6.Forms.SquareClass.IsPort

/--
info: def ObeliskV6.Forms.SquareClass.IsSquare : {F : Type} → [Lean.Grind.Field F] → F → Prop :=
fun {F : Type} [Lean.Grind.Field F] (x : F) => ∃ (s : F), x = s * s
-/
#guard_msgs in
#print ObeliskV6.Forms.SquareClass.IsSquare

/--
info: 'ObeliskV6.Forms.SquareClass.mul_eq_zero'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SquareClass.mul_eq_zero'

/--
info: ObeliskV6.Forms.SquareClass.mul_eq_zero' {F : Type} [Lean.Grind.Field F] {x y : F} (h : x * y = 0) : x = 0 ∨ y = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.SquareClass.mul_eq_zero'

/--
info: 'ObeliskV6.Forms.SquareClass.wedge_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SquareClass.wedge_square

/--
info: ObeliskV6.Forms.SquareClass.wedge_square {F : Type} [Lean.Grind.Field F] (A : ObeliskV6.Forms.SquareClass.T F)
  (u w : F) : (A.c * u - A.a * w) * (A.c * u - A.a * w) = A.sq * (w * w) + A.c * A.fixPoly u w
-/
#guard_msgs in
#check ObeliskV6.Forms.SquareClass.wedge_square

/--
info: 'ObeliskV6.Forms.SquareClass.square_of_port' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SquareClass.square_of_port

/--
info: ObeliskV6.Forms.SquareClass.square_of_port {F : Type} [Lean.Grind.Field F] (A : ObeliskV6.Forms.SquareClass.T F)
  (u w : F) (h : ObeliskV6.Forms.SquareClass.IsPort A u w) : ObeliskV6.Forms.SquareClass.IsSquare A.sq
-/
#guard_msgs in
#check ObeliskV6.Forms.SquareClass.square_of_port

/--
info: 'ObeliskV6.Forms.SquareClass.port_of_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SquareClass.port_of_square

/--
info: ObeliskV6.Forms.SquareClass.port_of_square {F : Type} [Lean.Grind.Field F] (A : ObeliskV6.Forms.SquareClass.T F)
  (h2 : 2 ≠ 0) (hs : ObeliskV6.Forms.SquareClass.IsSquare A.sq) :
  ∃ (u : F), ∃ (w : F), ObeliskV6.Forms.SquareClass.IsPort A u w
-/
#guard_msgs in
#check ObeliskV6.Forms.SquareClass.port_of_square

/--
info: 'ObeliskV6.Forms.SquareClass.port_iff_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SquareClass.port_iff_square

/--
info: ObeliskV6.Forms.SquareClass.port_iff_square {F : Type} [Lean.Grind.Field F] (A : ObeliskV6.Forms.SquareClass.T F)
  (h2 : 2 ≠ 0) :
  (∃ (u : F), ∃ (w : F), ObeliskV6.Forms.SquareClass.IsPort A u w) ↔ ObeliskV6.Forms.SquareClass.IsSquare A.sq
-/
#guard_msgs in
#check ObeliskV6.Forms.SquareClass.port_iff_square

/--
info: def ObeliskV6.Forms.SquareClass.J : {F : Type} → [Lean.Grind.Field F] → ObeliskV6.Forms.SquareClass.T F :=
fun {F : Type} [Lean.Grind.Field F] => { a := 0, b := -1, c := 1 }
-/
#guard_msgs in
#print ObeliskV6.Forms.SquareClass.J

/--
info: 'ObeliskV6.Forms.SquareClass.J_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SquareClass.J_sq

/--
info: ObeliskV6.Forms.SquareClass.J_sq {F : Type} [Lean.Grind.Field F] : ObeliskV6.Forms.SquareClass.J.sq = -1
-/
#guard_msgs in
#check ObeliskV6.Forms.SquareClass.J_sq

/--
info: 'ObeliskV6.Forms.SquareClass.J_port_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SquareClass.J_port_iff

/--
info: ObeliskV6.Forms.SquareClass.J_port_iff {F : Type} [Lean.Grind.Field F] (h2 : 2 ≠ 0) :
  (∃ (u : F), ∃ (w : F), ObeliskV6.Forms.SquareClass.IsPort ObeliskV6.Forms.SquareClass.J u w) ↔
    ObeliskV6.Forms.SquareClass.IsSquare (-1)
-/
#guard_msgs in
#check ObeliskV6.Forms.SquareClass.J_port_iff

/--
info: structure ObeliskV6.Forms.SquareClass.Dir (F : Type) [Lean.Grind.Field F] : Type
number of parameters: 2
fields:
  ObeliskV6.Forms.SquareClass.Dir.u : F
  ObeliskV6.Forms.SquareClass.Dir.w : F
  ObeliskV6.Forms.SquareClass.Dir.ne : self.u ≠ 0 ∨ self.w ≠ 0
constructor:
  ObeliskV6.Forms.SquareClass.Dir.mk {F : Type} [Lean.Grind.Field F] (u w : F) (ne : u ≠ 0 ∨ w ≠ 0) :
    ObeliskV6.Forms.SquareClass.Dir F
-/
#guard_msgs in
#print ObeliskV6.Forms.SquareClass.Dir

/--
info: def ObeliskV6.Forms.SquareClass.SameDir : {F : Type} →
  [inst : Lean.Grind.Field F] → ObeliskV6.Forms.SquareClass.Dir F → ObeliskV6.Forms.SquareClass.Dir F → Prop :=
fun {F : Type} [Lean.Grind.Field F] (d d' : ObeliskV6.Forms.SquareClass.Dir F) => d.u * d'.w - d.w * d'.u = 0
-/
#guard_msgs in
#print ObeliskV6.Forms.SquareClass.SameDir

/--
info: 'ObeliskV6.Forms.SquareClass.app_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SquareClass.app_ne

/--
info: ObeliskV6.Forms.SquareClass.app_ne {F : Type} [Lean.Grind.Field F] (A : ObeliskV6.Forms.SquareClass.T F) (u w : F)
  (h : A.app u w ≠ (0, 0)) : (A.app u w).fst ≠ 0 ∨ (A.app u w).snd ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Forms.SquareClass.app_ne

/--
info: def ObeliskV6.Forms.SquareClass.act : {F : Type} →
  [inst : Lean.Grind.Field F] →
    ObeliskV6.Forms.SquareClass.T F → ObeliskV6.Forms.SquareClass.Dir F → ObeliskV6.Forms.SquareClass.Dir F :=
fun {F : Type} [Lean.Grind.Field F] (A : ObeliskV6.Forms.SquareClass.T F) (d : ObeliskV6.Forms.SquareClass.Dir F) =>
  if h : A.app d.u d.w = (0, 0) then d else { u := (A.app d.u d.w).fst, w := (A.app d.u d.w).snd, ne := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Forms.SquareClass.act

/--
info: 'ObeliskV6.Forms.SquareClass.act_same_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SquareClass.act_same_iff

/--
info: ObeliskV6.Forms.SquareClass.act_same_iff {F : Type} [Lean.Grind.Field F] (A : ObeliskV6.Forms.SquareClass.T F)
  (d : ObeliskV6.Forms.SquareClass.Dir F) :
  ObeliskV6.Forms.SquareClass.SameDir (ObeliskV6.Forms.SquareClass.act A d) d ↔ A.fixPoly d.u d.w = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.SquareClass.act_same_iff

/--
info: 'ObeliskV6.Forms.SquareClass.escape_iff_not_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SquareClass.escape_iff_not_square

/--
info: ObeliskV6.Forms.SquareClass.escape_iff_not_square {F : Type} [Lean.Grind.Field F] (A : ObeliskV6.Forms.SquareClass.T F)
  (h2 : 2 ≠ 0) :
  ObeliskV6.Forms.Diagonal.Escape ObeliskV6.Forms.SquareClass.SameDir (ObeliskV6.Forms.SquareClass.act A) ↔
    ¬ObeliskV6.Forms.SquareClass.IsSquare A.sq
-/
#guard_msgs in
#check ObeliskV6.Forms.SquareClass.escape_iff_not_square

/--
info: 'ObeliskV6.Forms.SquareClass.J_escape_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SquareClass.J_escape_iff

/--
info: ObeliskV6.Forms.SquareClass.J_escape_iff {F : Type} [Lean.Grind.Field F] (h2 : 2 ≠ 0) :
  ObeliskV6.Forms.Diagonal.Escape ObeliskV6.Forms.SquareClass.SameDir
      (ObeliskV6.Forms.SquareClass.act ObeliskV6.Forms.SquareClass.J) ↔
    ¬ObeliskV6.Forms.SquareClass.IsSquare (-1)
-/
#guard_msgs in
#check ObeliskV6.Forms.SquareClass.J_escape_iff

/--
info: 'ObeliskV6.Forms.SquareClass.rat_negative_not_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SquareClass.rat_negative_not_square

/--
info: ObeliskV6.Forms.SquareClass.rat_negative_not_square (x : Rat) (h : x < 0) : ¬ObeliskV6.Forms.SquareClass.IsSquare x
-/
#guard_msgs in
#check ObeliskV6.Forms.SquareClass.rat_negative_not_square

/--
info: 'ObeliskV6.Forms.SquareClass.rat_instance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SquareClass.rat_instance

/--
info: ObeliskV6.Forms.SquareClass.rat_instance (A : ObeliskV6.Forms.SquareClass.T Rat) (h : A.sq < 0) :
  (¬∃ (u : Rat), ∃ (w : Rat), ObeliskV6.Forms.SquareClass.IsPort A u w) ∧
    ObeliskV6.Forms.Diagonal.Escape ObeliskV6.Forms.SquareClass.SameDir (ObeliskV6.Forms.SquareClass.act A)
-/
#guard_msgs in
#check ObeliskV6.Forms.SquareClass.rat_instance

/--
info: 'ObeliskV6.Forms.SquareClass.rat_three_not_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.SquareClass.rat_three_not_square

/--
info: ObeliskV6.Forms.SquareClass.rat_three_not_square : ¬ObeliskV6.Forms.SquareClass.IsSquare 3
-/
#guard_msgs in
#check ObeliskV6.Forms.SquareClass.rat_three_not_square
