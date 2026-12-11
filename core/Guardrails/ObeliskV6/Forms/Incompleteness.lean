import ObeliskV6.Forms.Incompleteness

/-! # Guard entries for `ObeliskV6.Forms.Incompleteness`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.Incompleteness — `core/ObeliskV6/Forms/Incompleteness.lean` -/

/--
info: 'ObeliskV6.Forms.Incompleteness.obstruction_iff_missing_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Incompleteness.obstruction_iff_missing_root

/--
info: ObeliskV6.Forms.Incompleteness.obstruction_iff_missing_root {F : Type} [Lean.Grind.Field F] (h2 : 2 ≠ 0) :
  (∃ (A : ObeliskV6.Forms.SquareClass.T F),
      ObeliskV6.Forms.Diagonal.Escape ObeliskV6.Forms.SquareClass.SameDir (ObeliskV6.Forms.SquareClass.act A)) ↔
    ∃ (x : F), ¬ObeliskV6.Forms.SquareClass.IsSquare x
-/
#guard_msgs in
#check ObeliskV6.Forms.Incompleteness.obstruction_iff_missing_root

/--
info: 'ObeliskV6.Forms.Incompleteness.closed_no_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Incompleteness.closed_no_obstruction

/--
info: ObeliskV6.Forms.Incompleteness.closed_no_obstruction {F : Type} [Lean.Grind.Field F] (h2 : 2 ≠ 0)
  (hc : ∀ (x : F), ObeliskV6.Forms.SquareClass.IsSquare x) :
  (∀ (A : ObeliskV6.Forms.SquareClass.T F),
      ¬ObeliskV6.Forms.Diagonal.Escape ObeliskV6.Forms.SquareClass.SameDir (ObeliskV6.Forms.SquareClass.act A)) ∧
    ∃ (u : F), ∃ (w : F), ObeliskV6.Forms.SquareClass.IsPort ObeliskV6.Forms.SquareClass.J u w
-/
#guard_msgs in
#check ObeliskV6.Forms.Incompleteness.closed_no_obstruction

/--
info: 'ObeliskV6.Forms.Incompleteness.interior_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Incompleteness.interior_incomplete

/--
info: ObeliskV6.Forms.Incompleteness.interior_incomplete {F : Type} [Lean.Grind.Field F] (h2 : 2 ≠ 0)
  (hi : ¬ObeliskV6.Forms.SquareClass.IsSquare (-1)) :
  ObeliskV6.Forms.Diagonal.Escape ObeliskV6.Forms.SquareClass.SameDir
    (ObeliskV6.Forms.SquareClass.act ObeliskV6.Forms.SquareClass.J)
-/
#guard_msgs in
#check ObeliskV6.Forms.Incompleteness.interior_incomplete

/--
info: 'ObeliskV6.Forms.Incompleteness.two_dvd_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Incompleteness.two_dvd_sq

/--
info: ObeliskV6.Forms.Incompleteness.two_dvd_sq (a : Int) (h : 2 ∣ a * a) : 2 ∣ a
-/
#guard_msgs in
#check ObeliskV6.Forms.Incompleteness.two_dvd_sq

/--
info: 'ObeliskV6.Forms.Incompleteness.no_sqrt2_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Incompleteness.no_sqrt2_int

/--
info: ObeliskV6.Forms.Incompleteness.no_sqrt2_int (a b : Int) (h : a * a = 2 * (b * b)) : b = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.Incompleteness.no_sqrt2_int

/--
info: 'ObeliskV6.Forms.Incompleteness.no_sqrt2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Incompleteness.no_sqrt2

/--
info: ObeliskV6.Forms.Incompleteness.no_sqrt2 (q : Rat) : q * q ≠ 2
-/
#guard_msgs in
#check ObeliskV6.Forms.Incompleteness.no_sqrt2

/--
info: 'ObeliskV6.Forms.Incompleteness.I_mul_I' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Incompleteness.I_mul_I

/--
info: ObeliskV6.Forms.Incompleteness.I_mul_I : ObeliskV6.Forms.Gauss.GQ.I * ObeliskV6.Forms.Gauss.GQ.I = -1
-/
#guard_msgs in
#check ObeliskV6.Forms.Incompleteness.I_mul_I

/--
info: 'ObeliskV6.Forms.Incompleteness.i_not_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Incompleteness.i_not_square

/--
info: ObeliskV6.Forms.Incompleteness.i_not_square : ¬ObeliskV6.Forms.SquareClass.IsSquare ObeliskV6.Forms.Gauss.GQ.I
-/
#guard_msgs in
#check ObeliskV6.Forms.Incompleteness.i_not_square

/--
info: 'ObeliskV6.Forms.Incompleteness.gauss_two_ne_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Incompleteness.gauss_two_ne_zero

/--
info: ObeliskV6.Forms.Incompleteness.gauss_two_ne_zero : 2 ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Forms.Incompleteness.gauss_two_ne_zero

/--
info: 'ObeliskV6.Forms.Incompleteness.gauss_J_port' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Incompleteness.gauss_J_port

/--
info: ObeliskV6.Forms.Incompleteness.gauss_J_port :
  ∃ (u : ObeliskV6.Forms.Gauss.GQ),
    ∃ (w : ObeliskV6.Forms.Gauss.GQ), ObeliskV6.Forms.SquareClass.IsPort ObeliskV6.Forms.SquareClass.J u w
-/
#guard_msgs in
#check ObeliskV6.Forms.Incompleteness.gauss_J_port

/--
info: 'ObeliskV6.Forms.Incompleteness.gauss_still_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Incompleteness.gauss_still_incomplete

/--
info: ObeliskV6.Forms.Incompleteness.gauss_still_incomplete :
  ObeliskV6.Forms.Diagonal.Escape ObeliskV6.Forms.SquareClass.SameDir
    (ObeliskV6.Forms.SquareClass.act { a := 0, b := ObeliskV6.Forms.Gauss.GQ.I, c := 1 })
-/
#guard_msgs in
#check ObeliskV6.Forms.Incompleteness.gauss_still_incomplete

/--
info: 'ObeliskV6.Forms.Incompleteness.rat_J_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.Incompleteness.rat_J_obstruction

/--
info: ObeliskV6.Forms.Incompleteness.rat_J_obstruction :
  ObeliskV6.Forms.Diagonal.Escape ObeliskV6.Forms.SquareClass.SameDir
    (ObeliskV6.Forms.SquareClass.act ObeliskV6.Forms.SquareClass.J)
-/
#guard_msgs in
#check ObeliskV6.Forms.Incompleteness.rat_J_obstruction
