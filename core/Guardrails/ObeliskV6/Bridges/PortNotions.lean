import ObeliskV6.Bridges.PortNotions

/-! # Guard entries for `ObeliskV6.Bridges.PortNotions`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PortNotions — `core/ObeliskV6/Bridges/PortNotions.lean` -/

/--
info: 'ObeliskV6.Bridges.PortNotions.class_is_bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortNotions.class_is_bracket

/--
info: ObeliskV6.Bridges.PortNotions.class_is_bracket {F : Type} [Lean.Grind.Field F] (A : ObeliskV6.Forms.SquareClass.T F)
  (u w : F) :
  ObeliskV6.Forms.SquareClass.IsPort A u w ↔
    (u ≠ 0 ∨ w ≠ 0) ∧
      Obelisk.ExteriorField.bracket { u := u, v := w } { u := (A.app u w).fst, v := (A.app u w).snd } = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortNotions.class_is_bracket

/--
info: def ObeliskV6.Bridges.PortNotions.act : ObeliskV6.Forms.Traceless.Traceless →
  Obelisk.ExteriorField.Port Rat → Obelisk.ExteriorField.Port Rat :=
fun (A : ObeliskV6.Forms.Traceless.Traceless) (p : Obelisk.ExteriorField.Port Rat) =>
  { u := (A.app p.u p.v).fst, v := (A.app p.u p.v).snd }
-/
#guard_msgs in
#print ObeliskV6.Bridges.PortNotions.act

/--
info: 'ObeliskV6.Bridges.PortNotions.shared_is_bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortNotions.shared_is_bracket

/--
info: ObeliskV6.Bridges.PortNotions.shared_is_bracket (A : ObeliskV6.Forms.Traceless.Traceless) (u w : Rat) :
  ObeliskV6.Forms.SharedPort.Port A u w ↔
    (u ≠ 0 ∨ w ≠ 0) ∧
      Obelisk.ExteriorField.bracket { u := u, v := w } (ObeliskV6.Bridges.PortNotions.act A { u := u, v := w }) = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortNotions.shared_is_bracket

/--
info: def ObeliskV6.Bridges.PortNotions.toClass : ObeliskV6.Forms.Traceless.Traceless → ObeliskV6.Forms.SquareClass.T Rat :=
fun (A : ObeliskV6.Forms.Traceless.Traceless) => { a := A.a, b := A.b, c := A.c }
-/
#guard_msgs in
#print ObeliskV6.Bridges.PortNotions.toClass

/--
info: 'ObeliskV6.Bridges.PortNotions.class_iff_shared' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortNotions.class_iff_shared

/--
info: ObeliskV6.Bridges.PortNotions.class_iff_shared (A : ObeliskV6.Forms.Traceless.Traceless) (u w : Rat) :
  ObeliskV6.Forms.SquareClass.IsPort (ObeliskV6.Bridges.PortNotions.toClass A) u w ↔
    ObeliskV6.Forms.SharedPort.Port A u w
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortNotions.class_iff_shared

/--
info: def ObeliskV6.Bridges.PortNotions.toComplex : ObeliskV6.Forms.Traceless.Traceless → ObeliskV6.Forms.ComplexChange.CT :=
fun (A : ObeliskV6.Forms.Traceless.Traceless) =>
  { a := ObeliskV6.Forms.Gauss.GQ.ofRat A.a, b := ObeliskV6.Forms.Gauss.GQ.ofRat A.b,
    c := ObeliskV6.Forms.Gauss.GQ.ofRat A.c }
-/
#guard_msgs in
#print ObeliskV6.Bridges.PortNotions.toComplex

/--
info: 'ObeliskV6.Bridges.PortNotions.ofRat_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortNotions.ofRat_zero

/--
info: ObeliskV6.Bridges.PortNotions.ofRat_zero (q : Rat) : ObeliskV6.Forms.Gauss.GQ.ofRat q = 0 ↔ q = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortNotions.ofRat_zero

/--
info: 'ObeliskV6.Bridges.PortNotions.ofRat_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortNotions.ofRat_mul

/--
info: ObeliskV6.Bridges.PortNotions.ofRat_mul (x y : Rat) :
  ObeliskV6.Forms.Gauss.GQ.ofRat x * ObeliskV6.Forms.Gauss.GQ.ofRat y = ObeliskV6.Forms.Gauss.GQ.ofRat (x * y)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortNotions.ofRat_mul

/--
info: 'ObeliskV6.Bridges.PortNotions.ofRat_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortNotions.ofRat_sub

/--
info: ObeliskV6.Bridges.PortNotions.ofRat_sub (x y : Rat) :
  ObeliskV6.Forms.Gauss.GQ.ofRat x - ObeliskV6.Forms.Gauss.GQ.ofRat y = ObeliskV6.Forms.Gauss.GQ.ofRat (x - y)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortNotions.ofRat_sub

/--
info: 'ObeliskV6.Bridges.PortNotions.ofRat_two' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortNotions.ofRat_two

/--
info: ObeliskV6.Bridges.PortNotions.ofRat_two : 2 = ObeliskV6.Forms.Gauss.GQ.ofRat 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortNotions.ofRat_two

/--
info: 'ObeliskV6.Bridges.PortNotions.fix_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortNotions.fix_cast

/--
info: ObeliskV6.Bridges.PortNotions.fix_cast (A : ObeliskV6.Forms.Traceless.Traceless) (u w : Rat) :
  (ObeliskV6.Bridges.PortNotions.toComplex A).fixPoly (ObeliskV6.Forms.Gauss.GQ.ofRat u)
      (ObeliskV6.Forms.Gauss.GQ.ofRat w) =
    ObeliskV6.Forms.Gauss.GQ.ofRat (A.fixPoly u w)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortNotions.fix_cast

/--
info: 'ObeliskV6.Bridges.PortNotions.complex_is_bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortNotions.complex_is_bracket

/--
info: ObeliskV6.Bridges.PortNotions.complex_is_bracket (A : ObeliskV6.Forms.ComplexChange.CT)
  (u w : ObeliskV6.Forms.Gauss.GQ) :
  ObeliskV6.Forms.ComplexChange.Port A u w ↔
    (u ≠ 0 ∨ w ≠ 0) ∧
      Obelisk.ExteriorField.bracket { u := u, v := w } { u := (A.app u w).fst, v := (A.app u w).snd } = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortNotions.complex_is_bracket

/--
info: 'ObeliskV6.Bridges.PortNotions.complex_iff_shared' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PortNotions.complex_iff_shared

/--
info: ObeliskV6.Bridges.PortNotions.complex_iff_shared (A : ObeliskV6.Forms.Traceless.Traceless) (u w : Rat) :
  ObeliskV6.Forms.ComplexChange.Port (ObeliskV6.Bridges.PortNotions.toComplex A) (ObeliskV6.Forms.Gauss.GQ.ofRat u)
      (ObeliskV6.Forms.Gauss.GQ.ofRat w) ↔
    ObeliskV6.Forms.SharedPort.Port A u w
-/
#guard_msgs in
#check ObeliskV6.Bridges.PortNotions.complex_iff_shared
