import ObeliskV6.Bridges.ModularCover

/-! # Guard entries for `ObeliskV6.Bridges.ModularCover`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.ModularCover — `core/ObeliskV6/Bridges/ModularCover.lean` -/

/--
info: def ObeliskV6.Bridges.ModularCover.negT : ObeliskV6.Forms.Traceless.Traceless → ObeliskV6.Forms.Traceless.Traceless :=
fun (A : ObeliskV6.Forms.Traceless.Traceless) => { a := -A.a, b := -A.b, c := -A.c }
-/
#guard_msgs in
#print ObeliskV6.Bridges.ModularCover.negT

/--
info: 'ObeliskV6.Bridges.ModularCover.lifts_same_ports' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ModularCover.lifts_same_ports

/--
info: ObeliskV6.Bridges.ModularCover.lifts_same_ports (P Q : Rat × Rat) (u w : Rat) :
  (ObeliskV6.Bridges.ModularCover.negT (ObeliskV6.Forms.PortCrossRatio.portElt P Q)).fixPoly u w = 0 ↔
    (ObeliskV6.Forms.PortCrossRatio.portElt P Q).fixPoly u w = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.ModularCover.lifts_same_ports

/--
info: 'ObeliskV6.Bridges.ModularCover.lifts_order_ports' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ModularCover.lifts_order_ports

/--
info: ObeliskV6.Bridges.ModularCover.lifts_order_ports (P Q : Rat × Rat) :
  (ObeliskV6.Bridges.ModularCover.negT (ObeliskV6.Forms.PortCrossRatio.portElt P Q)).app P.fst P.snd =
      (-(ObeliskV6.Forms.HarmonicQuadruple.bracket P Q / 2) * P.fst,
        -(ObeliskV6.Forms.HarmonicQuadruple.bracket P Q / 2) * P.snd) ∧
    (ObeliskV6.Bridges.ModularCover.negT (ObeliskV6.Forms.PortCrossRatio.portElt P Q)).app Q.fst Q.snd =
      (ObeliskV6.Forms.HarmonicQuadruple.bracket P Q / 2 * Q.fst,
        ObeliskV6.Forms.HarmonicQuadruple.bracket P Q / 2 * Q.snd)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ModularCover.lifts_order_ports

/--
info: 'ObeliskV6.Bridges.ModularCover.lifts_same_response' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ModularCover.lifts_same_response

/--
info: ObeliskV6.Bridges.ModularCover.lifts_same_response (P Q R : Rat × Rat) :
  (ObeliskV6.Bridges.ModularCover.negT (ObeliskV6.Forms.PortCrossRatio.portElt P Q)).app R.fst R.snd =
      (-(ObeliskV6.Forms.HarmonicResponse.respond P Q R).fst, -(ObeliskV6.Forms.HarmonicResponse.respond P Q R).snd) ∧
    ObeliskV6.Forms.HarmonicResponse.respond Q P R = ObeliskV6.Forms.HarmonicResponse.respond P Q R
-/
#guard_msgs in
#check ObeliskV6.Bridges.ModularCover.lifts_same_response

/--
info: 'ObeliskV6.Bridges.ModularCover.lift_law_one_bit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ModularCover.lift_law_one_bit

/--
info: ObeliskV6.Bridges.ModularCover.lift_law_one_bit :
  (ObeliskV6.Bridges.Information.OneBit.lsum [-1, 1] fun (u : Rat) =>
      (if u = -1 then 1 / 2 else 1 - 1 / 2) * if u = -1 then 1 / 2 else 1 - 1 / 2) =
    1 / 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.ModularCover.lift_law_one_bit

/--
info: 'ObeliskV6.Bridges.ModularCover.exchange_fixes_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ModularCover.exchange_fixes_harmonic

/--
info: ObeliskV6.Bridges.ModularCover.exchange_fixes_harmonic (u : Rat) (h0 : u ≠ 0) (h : u = u⁻¹) :
  (u = 1 ∨ u = -1) ∧ -1 = (-1)⁻¹
-/
#guard_msgs in
#check ObeliskV6.Bridges.ModularCover.exchange_fixes_harmonic

/--
info: def ObeliskV6.Bridges.ModularCover.T : ObeliskV6.Forms.HarmonicQuadruple.M2 Int :=
{ a := 1, b := 1, c := 0, d := 1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.ModularCover.T

/--
info: def ObeliskV6.Bridges.ModularCover.Ti : ObeliskV6.Forms.HarmonicQuadruple.M2 Int :=
{ a := 1, b := -1, c := 0, d := 1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.ModularCover.Ti

/--
info: def ObeliskV6.Bridges.ModularCover.U : ObeliskV6.Forms.HarmonicQuadruple.M2 Int :=
{ a := 1, b := 0, c := 1, d := 1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.ModularCover.U

/--
info: def ObeliskV6.Bridges.ModularCover.Ui : ObeliskV6.Forms.HarmonicQuadruple.M2 Int :=
{ a := 1, b := 0, c := -1, d := 1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.ModularCover.Ui

/--
info: inductive ObeliskV6.Bridges.ModularCover.Gen : ObeliskV6.Forms.HarmonicQuadruple.M2 Int → Prop
number of parameters: 0
constructors:
ObeliskV6.Bridges.ModularCover.Gen.one : ObeliskV6.Bridges.ModularCover.Gen ObeliskV6.Forms.HarmonicQuadruple.M2.one
ObeliskV6.Bridges.ModularCover.Gen.t : ∀ (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Int),
  ObeliskV6.Bridges.ModularCover.Gen M → ObeliskV6.Bridges.ModularCover.Gen (ObeliskV6.Bridges.ModularCover.T.mul M)
ObeliskV6.Bridges.ModularCover.Gen.ti : ∀ (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Int),
  ObeliskV6.Bridges.ModularCover.Gen M → ObeliskV6.Bridges.ModularCover.Gen (ObeliskV6.Bridges.ModularCover.Ti.mul M)
ObeliskV6.Bridges.ModularCover.Gen.u : ∀ (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Int),
  ObeliskV6.Bridges.ModularCover.Gen M → ObeliskV6.Bridges.ModularCover.Gen (ObeliskV6.Bridges.ModularCover.U.mul M)
ObeliskV6.Bridges.ModularCover.Gen.ui : ∀ (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Int),
  ObeliskV6.Bridges.ModularCover.Gen M → ObeliskV6.Bridges.ModularCover.Gen (ObeliskV6.Bridges.ModularCover.Ui.mul M)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ModularCover.Gen

/--
info: def ObeliskV6.Bridges.ModularCover.detI : ObeliskV6.Forms.HarmonicQuadruple.M2 Int → Int :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Int) => M.a * M.d - M.b * M.c
-/
#guard_msgs in
#print ObeliskV6.Bridges.ModularCover.detI

/--
info: 'ObeliskV6.Bridges.ModularCover.T_Ti' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ModularCover.T_Ti

/--
info: ObeliskV6.Bridges.ModularCover.T_Ti (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Int) :
  ObeliskV6.Bridges.ModularCover.Ti.mul (ObeliskV6.Bridges.ModularCover.T.mul M) = M
-/
#guard_msgs in
#check ObeliskV6.Bridges.ModularCover.T_Ti

/--
info: 'ObeliskV6.Bridges.ModularCover.Ti_T' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ModularCover.Ti_T

/--
info: ObeliskV6.Bridges.ModularCover.Ti_T (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Int) :
  ObeliskV6.Bridges.ModularCover.T.mul (ObeliskV6.Bridges.ModularCover.Ti.mul M) = M
-/
#guard_msgs in
#check ObeliskV6.Bridges.ModularCover.Ti_T

/--
info: 'ObeliskV6.Bridges.ModularCover.U_Ui' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ModularCover.U_Ui

/--
info: ObeliskV6.Bridges.ModularCover.U_Ui (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Int) :
  ObeliskV6.Bridges.ModularCover.Ui.mul (ObeliskV6.Bridges.ModularCover.U.mul M) = M
-/
#guard_msgs in
#check ObeliskV6.Bridges.ModularCover.U_Ui

/--
info: 'ObeliskV6.Bridges.ModularCover.Ui_U' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ModularCover.Ui_U

/--
info: ObeliskV6.Bridges.ModularCover.Ui_U (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Int) :
  ObeliskV6.Bridges.ModularCover.U.mul (ObeliskV6.Bridges.ModularCover.Ui.mul M) = M
-/
#guard_msgs in
#check ObeliskV6.Bridges.ModularCover.Ui_U

/--
info: 'ObeliskV6.Bridges.ModularCover.gen_of_T' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ModularCover.gen_of_T

/--
info: ObeliskV6.Bridges.ModularCover.gen_of_T (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Int)
  (h : ObeliskV6.Bridges.ModularCover.Gen (ObeliskV6.Bridges.ModularCover.T.mul M)) :
  ObeliskV6.Bridges.ModularCover.Gen M
-/
#guard_msgs in
#check ObeliskV6.Bridges.ModularCover.gen_of_T

/--
info: 'ObeliskV6.Bridges.ModularCover.gen_of_Ti' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ModularCover.gen_of_Ti

/--
info: ObeliskV6.Bridges.ModularCover.gen_of_Ti (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Int)
  (h : ObeliskV6.Bridges.ModularCover.Gen (ObeliskV6.Bridges.ModularCover.Ti.mul M)) :
  ObeliskV6.Bridges.ModularCover.Gen M
-/
#guard_msgs in
#check ObeliskV6.Bridges.ModularCover.gen_of_Ti

/--
info: 'ObeliskV6.Bridges.ModularCover.gen_of_U' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ModularCover.gen_of_U

/--
info: ObeliskV6.Bridges.ModularCover.gen_of_U (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Int)
  (h : ObeliskV6.Bridges.ModularCover.Gen (ObeliskV6.Bridges.ModularCover.U.mul M)) :
  ObeliskV6.Bridges.ModularCover.Gen M
-/
#guard_msgs in
#check ObeliskV6.Bridges.ModularCover.gen_of_U

/--
info: 'ObeliskV6.Bridges.ModularCover.gen_of_Ui' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ModularCover.gen_of_Ui

/--
info: ObeliskV6.Bridges.ModularCover.gen_of_Ui (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Int)
  (h : ObeliskV6.Bridges.ModularCover.Gen (ObeliskV6.Bridges.ModularCover.Ui.mul M)) :
  ObeliskV6.Bridges.ModularCover.Gen M
-/
#guard_msgs in
#check ObeliskV6.Bridges.ModularCover.gen_of_Ui

/--
info: 'ObeliskV6.Bridges.ModularCover.unit_int' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ModularCover.unit_int

/--
info: ObeliskV6.Bridges.ModularCover.unit_int {a d : Int} (h : a * d = 1) : a = 1 ∨ a = -1
-/
#guard_msgs in
#check ObeliskV6.Bridges.ModularCover.unit_int

/--
info: 'ObeliskV6.Bridges.ModularCover.gen_Tpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ModularCover.gen_Tpow

/--
info: ObeliskV6.Bridges.ModularCover.gen_Tpow (k : Int) :
  ObeliskV6.Bridges.ModularCover.Gen { a := 1, b := k, c := 0, d := 1 }
-/
#guard_msgs in
#check ObeliskV6.Bridges.ModularCover.gen_Tpow

/--
info: 'ObeliskV6.Bridges.ModularCover.gen_negTpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ModularCover.gen_negTpow

/--
info: ObeliskV6.Bridges.ModularCover.gen_negTpow (k : Int) :
  ObeliskV6.Bridges.ModularCover.Gen { a := -1, b := k, c := 0, d := -1 }
-/
#guard_msgs in
#check ObeliskV6.Bridges.ModularCover.gen_negTpow

/--
info: 'ObeliskV6.Bridges.ModularCover.generate_SL2Z' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ModularCover.generate_SL2Z

/--
info: ObeliskV6.Bridges.ModularCover.generate_SL2Z (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Int)
  (hM : ObeliskV6.Bridges.ModularCover.detI M = 1) : ObeliskV6.Bridges.ModularCover.Gen M
-/
#guard_msgs in
#check ObeliskV6.Bridges.ModularCover.generate_SL2Z

/--
info: 'ObeliskV6.Bridges.ModularCover.S_is_dual' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ModularCover.S_is_dual

/--
info: ObeliskV6.Bridges.ModularCover.S_is_dual :
  (ObeliskV6.Bridges.ModularCover.T.mul ObeliskV6.Bridges.ModularCover.Ui).mul ObeliskV6.Bridges.ModularCover.T =
      { a := 0, b := 1, c := -1, d := 0 } ∧
    ((ObeliskV6.Bridges.ModularCover.T.mul ObeliskV6.Bridges.ModularCover.Ui).mul ObeliskV6.Bridges.ModularCover.T).mul
        ObeliskV6.Bridges.DualityResponse.mXZ =
      ObeliskV6.Forms.HarmonicQuadruple.M2.one
-/
#guard_msgs in
#check ObeliskV6.Bridges.ModularCover.S_is_dual
