import ObeliskV6.Bridges.SharesOneField

/-! # Guard entries for `ObeliskV6.Bridges.SharesOneField`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.SharesOneField — `core/ObeliskV6/Bridges/SharesOneField.lean` -/

/--
info: def ObeliskV6.Bridges.SharesOneField.SharesOne : {F : Type} →
  [Lean.Grind.Field F] → ObeliskV6.Forms.SquareClass.T F → ObeliskV6.Forms.SquareClass.T F → Prop :=
fun {F : Type} [Lean.Grind.Field F] (A B : ObeliskV6.Forms.SquareClass.T F) =>
  (∃ (u : F), ∃ (w : F), ObeliskV6.Forms.SquareClass.IsPort A u w ∧ ObeliskV6.Forms.SquareClass.IsPort B u w) ∧
    ∃ (u : F), ∃ (w : F), ObeliskV6.Forms.SquareClass.IsPort A u w ∧ ¬B.fixPoly u w = 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.SharesOneField.SharesOne

/--
info: def ObeliskV6.Bridges.SharesOneField.ofCT : ObeliskV6.Forms.ComplexChange.CT →
  ObeliskV6.Forms.SquareClass.T ObeliskV6.Forms.Gauss.GQ :=
fun (A : ObeliskV6.Forms.ComplexChange.CT) => { a := A.a, b := A.b, c := A.c }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SharesOneField.ofCT

/--
info: 'ObeliskV6.Bridges.SharesOneField.sharedPort_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SharesOneField.sharedPort_iff

/--
info: ObeliskV6.Bridges.SharesOneField.sharedPort_iff (A B : ObeliskV6.Forms.Traceless.Traceless) :
  ObeliskV6.Forms.SharedPort.SharesOne A B ↔
    ObeliskV6.Bridges.SharesOneField.SharesOne (ObeliskV6.Bridges.PortNotions.toClass A)
      (ObeliskV6.Bridges.PortNotions.toClass B)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SharesOneField.sharedPort_iff

/--
info: 'ObeliskV6.Bridges.SharesOneField.complexChange_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SharesOneField.complexChange_iff

/--
info: ObeliskV6.Bridges.SharesOneField.complexChange_iff (A B : ObeliskV6.Forms.ComplexChange.CT) :
  ObeliskV6.Forms.ComplexChange.SharesOne A B ↔
    ObeliskV6.Bridges.SharesOneField.SharesOne (ObeliskV6.Bridges.SharesOneField.ofCT A)
      (ObeliskV6.Bridges.SharesOneField.ofCT B)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SharesOneField.complexChange_iff

/--
info: 'ObeliskV6.Bridges.SharesOneField.complex_of_rational' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SharesOneField.complex_of_rational

/--
info: ObeliskV6.Bridges.SharesOneField.complex_of_rational (A B : ObeliskV6.Forms.Traceless.Traceless)
  (h : ObeliskV6.Forms.SharedPort.SharesOne A B) :
  ObeliskV6.Forms.ComplexChange.SharesOne (ObeliskV6.Bridges.PortNotions.toComplex A)
    (ObeliskV6.Bridges.PortNotions.toComplex B)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SharesOneField.complex_of_rational
