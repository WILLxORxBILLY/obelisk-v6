import ObeliskV6.Bridges.SymmetryDictionary

/-! # Guard entries for `ObeliskV6.Bridges.SymmetryDictionary`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.SymmetryDictionary — `core/ObeliskV6/Bridges/SymmetryDictionary.lean` -/

/--
info: 'ObeliskV6.Bridges.SymmetryDictionary.tt_iff_tm1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SymmetryDictionary.tt_iff_tm1

/--
info: ObeliskV6.Bridges.SymmetryDictionary.tt_iff_tm1 {F : Type} [Lean.Grind.Field F] (t : F) (ht : t ≠ 0) :
  (∃ (u : F), ∃ (v : F), t = u * u - t * (v * v)) ↔ ∃ (u : F), ∃ (v : F), -1 = u * u - t * (v * v)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SymmetryDictionary.tt_iff_tm1

/--
info: 'ObeliskV6.Bridges.SymmetryDictionary.hamilton_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SymmetryDictionary.hamilton_iff

/--
info: ObeliskV6.Bridges.SymmetryDictionary.hamilton_iff {F : Type} [Lean.Grind.Field F] :
  (∃ (B : ObeliskV6.Forms.JointPorts.Mat F),
      (ObeliskV6.Forms.JointPorts.Ad (-1)).mul B = (B.mul (ObeliskV6.Forms.JointPorts.Ad (-1))).neg ∧
        B.mul B = ObeliskV6.Forms.JointPorts.Mat.scal (-1)) ↔
    ∃ (u : F), ∃ (v : F), -1 = u * u + v * v
-/
#guard_msgs in
#check ObeliskV6.Bridges.SymmetryDictionary.hamilton_iff

/--
info: 'ObeliskV6.Bridges.SymmetryDictionary.ordered_no_hamilton' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SymmetryDictionary.ordered_no_hamilton

/--
info: ObeliskV6.Bridges.SymmetryDictionary.ordered_no_hamilton {F : Type} [Lean.Grind.Field F]
  (R : ObeliskV6.Forms.SquareOrder.SquareRules F) : ¬∃ (u : F), ∃ (v : F), -1 = u * u + v * v
-/
#guard_msgs in
#check ObeliskV6.Bridges.SymmetryDictionary.ordered_no_hamilton

/--
info: 'ObeliskV6.Bridges.SymmetryDictionary.rat_no_hamilton' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SymmetryDictionary.rat_no_hamilton

/--
info: ObeliskV6.Bridges.SymmetryDictionary.rat_no_hamilton : ¬∃ (u : Rat), ∃ (v : Rat), -1 = u * u + v * v
-/
#guard_msgs in
#check ObeliskV6.Bridges.SymmetryDictionary.rat_no_hamilton

/--
info: 'ObeliskV6.Bridges.SymmetryDictionary.rat_two_ne_minus_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SymmetryDictionary.rat_two_ne_minus_one

/--
info: ObeliskV6.Bridges.SymmetryDictionary.rat_two_ne_minus_one : ¬ObeliskV6.Forms.SquareClass.IsSquare (2 * -1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SymmetryDictionary.rat_two_ne_minus_one

/--
info: 'ObeliskV6.Bridges.SymmetryDictionary.f11_hamilton' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SymmetryDictionary.f11_hamilton

/--
info: ObeliskV6.Bridges.SymmetryDictionary.f11_hamilton : 3 * 3 + 1 * 1 = -1
-/
#guard_msgs in
#check ObeliskV6.Bridges.SymmetryDictionary.f11_hamilton

/--
info: 'ObeliskV6.Bridges.SymmetryDictionary.f11_two_eq_minus_one' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SymmetryDictionary.f11_two_eq_minus_one

/--
info: ObeliskV6.Bridges.SymmetryDictionary.f11_two_eq_minus_one : 3 * 3 = 2 * -1
-/
#guard_msgs in
#check ObeliskV6.Bridges.SymmetryDictionary.f11_two_eq_minus_one

/--
info: 'ObeliskV6.Bridges.SymmetryDictionary.f11_nonsquares' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SymmetryDictionary.f11_nonsquares

/--
info: ObeliskV6.Bridges.SymmetryDictionary.f11_nonsquares : (∀ (x : Fin 11), x * x ≠ 2) ∧ ∀ (x : Fin 11), x * x ≠ -1
-/
#guard_msgs in
#check ObeliskV6.Bridges.SymmetryDictionary.f11_nonsquares
