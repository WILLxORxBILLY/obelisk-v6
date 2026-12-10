import Obelisk.Readings.JointReading

/-! # Guard entries for `Obelisk.Readings.JointReading`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.JointReading — `Obelisk/Readings/JointReading.lean` -/

/--
info: def Obelisk.Readings.JointReading.reflectAngle : Obelisk.Pt Rat Rat → Obelisk.Pt Rat Rat :=
fun (p : Obelisk.Pt Rat Rat) => Obelisk.relabel (fun (θ : Rat) => -θ) p
-/
#guard_msgs in
#print Obelisk.Readings.JointReading.reflectAngle

/--
info: 'Obelisk.Readings.JointReading.reflectAngle_involutive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.JointReading.reflectAngle_involutive

/--
info: Obelisk.Readings.JointReading.reflectAngle_involutive (p : Obelisk.Pt Rat Rat) :
  Obelisk.Readings.JointReading.reflectAngle (Obelisk.Readings.JointReading.reflectAngle p) = p
-/
#guard_msgs in
#check Obelisk.Readings.JointReading.reflectAngle_involutive

/--
info: 'Obelisk.Readings.JointReading.reflectAngle_commutes_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.JointReading.reflectAngle_commutes_swap

/--
info: Obelisk.Readings.JointReading.reflectAngle_commutes_swap (p : Obelisk.Pt Rat Rat) :
  Obelisk.Readings.JointReading.reflectAngle (Obelisk.swap p) =
    Obelisk.swap (Obelisk.Readings.JointReading.reflectAngle p)
-/
#guard_msgs in
#check Obelisk.Readings.JointReading.reflectAngle_commutes_swap

/--
info: 'Obelisk.Readings.JointReading.reflectAngle_commutes_contract' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.JointReading.reflectAngle_commutes_contract

/--
info: Obelisk.Readings.JointReading.reflectAngle_commutes_contract (c : Rat) (p : Obelisk.Pt Rat Rat) :
  Obelisk.Readings.JointReading.reflectAngle (Obelisk.contract c p) =
    Obelisk.contract c (Obelisk.Readings.JointReading.reflectAngle p)
-/
#guard_msgs in
#check Obelisk.Readings.JointReading.reflectAngle_commutes_contract

/--
info: 'Obelisk.Readings.JointReading.reflectAngle_preserves_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.JointReading.reflectAngle_preserves_cone

/--
info: Obelisk.Readings.JointReading.reflectAngle_preserves_cone (p : Obelisk.Pt Rat Rat) :
  Obelisk.InCone (Obelisk.Readings.JointReading.reflectAngle p) ↔ Obelisk.InCone p
-/
#guard_msgs in
#check Obelisk.Readings.JointReading.reflectAngle_preserves_cone

/--
info: 'Obelisk.Readings.JointReading.reflectAngle_preserves_interior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.JointReading.reflectAngle_preserves_interior

/--
info: Obelisk.Readings.JointReading.reflectAngle_preserves_interior (p : Obelisk.Pt Rat Rat) :
  Obelisk.InInterior (Obelisk.Readings.JointReading.reflectAngle p) ↔ Obelisk.InInterior p
-/
#guard_msgs in
#check Obelisk.Readings.JointReading.reflectAngle_preserves_interior

/--
info: 'Obelisk.Readings.JointReading.reflectAngle_preserves_interface' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.JointReading.reflectAngle_preserves_interface

/--
info: Obelisk.Readings.JointReading.reflectAngle_preserves_interface (p : Obelisk.Pt Rat Rat) :
  Obelisk.OnLateralInterface (Obelisk.Readings.JointReading.reflectAngle p) ↔ Obelisk.OnLateralInterface p
-/
#guard_msgs in
#check Obelisk.Readings.JointReading.reflectAngle_preserves_interface

/--
info: 'Obelisk.Readings.JointReading.reflectAngle_preserves_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.JointReading.reflectAngle_preserves_cell

/--
info: Obelisk.Readings.JointReading.reflectAngle_preserves_cell (p : Obelisk.Pt Rat Rat) :
  Obelisk.IsCell (Obelisk.Readings.JointReading.reflectAngle p) ↔ Obelisk.IsCell p
-/
#guard_msgs in
#check Obelisk.Readings.JointReading.reflectAngle_preserves_cell

/--
info: def Obelisk.Readings.JointReading.shiftAngle : Rat → Obelisk.Pt Rat Rat → Obelisk.Pt Rat Rat :=
fun (α : Rat) (p : Obelisk.Pt Rat Rat) => Obelisk.relabel (fun (θ : Rat) => θ + α) p
-/
#guard_msgs in
#print Obelisk.Readings.JointReading.shiftAngle

/--
info: def Obelisk.Readings.JointReading.IsOrientBit : Int → Prop :=
fun (ε : Int) => ε = 1 ∨ ε = -1
-/
#guard_msgs in
#print Obelisk.Readings.JointReading.IsOrientBit

/--
info: def Obelisk.Readings.JointReading.actSigmaOrient : Int → Int :=
fun (ε : Int) => -ε
-/
#guard_msgs in
#print Obelisk.Readings.JointReading.actSigmaOrient

/--
info: def Obelisk.Readings.JointReading.actSwapOrient : Int → Int :=
fun (ε : Int) => ε
-/
#guard_msgs in
#print Obelisk.Readings.JointReading.actSwapOrient

/--
info: def Obelisk.Readings.JointReading.actShiftOrient : Int → Int :=
fun (ε : Int) => ε
-/
#guard_msgs in
#print Obelisk.Readings.JointReading.actShiftOrient

/--
info: 'Obelisk.Readings.JointReading.orient_bit_sq' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.JointReading.orient_bit_sq

/--
info: Obelisk.Readings.JointReading.orient_bit_sq {ε : Int} (hε : Obelisk.Readings.JointReading.IsOrientBit ε) : ε * ε = 1
-/
#guard_msgs in
#check Obelisk.Readings.JointReading.orient_bit_sq

/--
info: 'Obelisk.Readings.JointReading.actSigmaOrient_preserves' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.JointReading.actSigmaOrient_preserves

/--
info: Obelisk.Readings.JointReading.actSigmaOrient_preserves {ε : Int} (hε : Obelisk.Readings.JointReading.IsOrientBit ε) :
  Obelisk.Readings.JointReading.IsOrientBit (Obelisk.Readings.JointReading.actSigmaOrient ε)
-/
#guard_msgs in
#check Obelisk.Readings.JointReading.actSigmaOrient_preserves

/--
info: 'Obelisk.Readings.JointReading.actSigmaOrient_ne' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.JointReading.actSigmaOrient_ne

/--
info: Obelisk.Readings.JointReading.actSigmaOrient_ne {ε : Int} (hε : Obelisk.Readings.JointReading.IsOrientBit ε) :
  Obelisk.Readings.JointReading.actSigmaOrient ε ≠ ε
-/
#guard_msgs in
#check Obelisk.Readings.JointReading.actSigmaOrient_ne

/--
info: def Obelisk.Readings.JointReading.jointReading : Rat → Int → Rat × Rat × Rat × Int :=
fun (t : Rat) (ε : Int) =>
  (Obelisk.Volume.interiorMass t 1, Obelisk.Volume.exteriorMass t 1,
    Obelisk.Volume.interiorMass t 1 + Obelisk.Volume.exteriorMass t 1, ε)
-/
#guard_msgs in
#print Obelisk.Readings.JointReading.jointReading

/--
info: 'Obelisk.Readings.JointReading.jointReading_scale_free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.JointReading.jointReading_scale_free

/--
info: Obelisk.Readings.JointReading.jointReading_scale_free (t y : Rat) (hy : y ≠ 0) (ε : Int) :
  (Obelisk.Volume.interiorMass t y / y ^ 3, Obelisk.Volume.exteriorMass t y / y ^ 3,
      (Obelisk.Volume.interiorMass t y + Obelisk.Volume.exteriorMass t y) / y ^ 3, ε) =
    Obelisk.Readings.JointReading.jointReading t ε
-/
#guard_msgs in
#check Obelisk.Readings.JointReading.jointReading_scale_free

/--
info: 'Obelisk.Readings.JointReading.jointReading_separates_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.JointReading.jointReading_separates_cutoff

/--
info: Obelisk.Readings.JointReading.jointReading_separates_cutoff {t t' : Rat} (ε ε' : Int) (ht : t ≠ t') :
  Obelisk.Readings.JointReading.jointReading t ε ≠ Obelisk.Readings.JointReading.jointReading t' ε'
-/
#guard_msgs in
#check Obelisk.Readings.JointReading.jointReading_separates_cutoff

/--
info: 'Obelisk.Readings.JointReading.jointReading_separates_orientation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.JointReading.jointReading_separates_orientation

/--
info: Obelisk.Readings.JointReading.jointReading_separates_orientation (t : Rat) {ε ε' : Int} (hε : ε ≠ ε') :
  Obelisk.Readings.JointReading.jointReading t ε ≠ Obelisk.Readings.JointReading.jointReading t ε'
-/
#guard_msgs in
#check Obelisk.Readings.JointReading.jointReading_separates_orientation

/--
info: 'Obelisk.Readings.JointReading.swap_odd_vanishes_on_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.JointReading.swap_odd_vanishes_on_fixed

/--
info: Obelisk.Readings.JointReading.swap_odd_vanishes_on_fixed (f : Obelisk.Pt Rat Rat → Rat)
  (hodd : ∀ (q : Obelisk.Pt Rat Rat), f (Obelisk.swap q) = -f q) (p : Obelisk.Pt Rat Rat) (hfix : Obelisk.swap p = p) :
  f p = 0
-/
#guard_msgs in
#check Obelisk.Readings.JointReading.swap_odd_vanishes_on_fixed

/--
info: 'Obelisk.Readings.JointReading.keying_A_survives_interface_where_partner_odd_vanishes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.JointReading.keying_A_survives_interface_where_partner_odd_vanishes

/--
info: Obelisk.Readings.JointReading.keying_A_survives_interface_where_partner_odd_vanishes (f : Obelisk.Pt Rat Rat → Rat)
  (hodd : ∀ (q : Obelisk.Pt Rat Rat), f (Obelisk.swap q) = -f q) (p : Obelisk.Pt Rat Rat)
  (hb : Obelisk.OnLateralInterface p) :
  f p = 0 ∧ Obelisk.Readings.JointReading.jointReading 1 1 ≠ Obelisk.Readings.JointReading.jointReading 1 (-1)
-/
#guard_msgs in
#check Obelisk.Readings.JointReading.keying_A_survives_interface_where_partner_odd_vanishes
