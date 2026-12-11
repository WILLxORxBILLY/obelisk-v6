import Obelisk.Readings.Pairing.PairingIsingDiagramEvaluation

/-! # Guard entries for `Obelisk.Readings.Pairing.PairingIsingDiagramEvaluation`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Pairing.PairingIsingDiagramEvaluation — `core/Obelisk/Readings/Pairing/PairingIsingDiagramEvaluation.lean` -/

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval : {n m : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m →
    {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} →
      Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b →
        Obelisk.Readings.Pairing.PairingIsing.Charges.Vec m a b :=
fun (x x_1 : Nat) (x_2 : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term x x_1)
    (x_3 x_4 : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge)
    (x_5 : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec x x_3 x_4) =>
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.brecOn (motive :=
    fun (x x_6 : Nat) (x_7 : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term x x_6) =>
    (x_8 x_9 : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) →
      Obelisk.Readings.Pairing.PairingIsing.Charges.Vec x x_8 x_9 →
        Obelisk.Readings.Pairing.PairingIsing.Charges.Vec x_6 x_8 x_9)
    x_2 Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval._f x_3 x_4 x_5
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_identity

/--
info: Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_identity (n : Nat)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.identity n)
      f =
    f
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_identity

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_cup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_cup

/--
info: Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_cup (n : Nat) (i : Fin (n + 1))
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cup n i) f =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup i f
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_cup

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_cap

/--
info: Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_cap (n : Nat) (i : Fin (n + 1))
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 2) a b) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cap n i) f =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap i f
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_cap

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_comp

/--
info: Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_comp {n m k : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term m k)
  (e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval (d.comp e) f =
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval d (Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval e f)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_comp

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_add

/--
info: Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_add {n m : Nat}
  (d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval (d.add e) f =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.addVec (Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval d f)
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval e f)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_add

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_scale

/--
info: Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_scale {n m : Nat} (z : Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale z d)
      f =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.scaleVec z (Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval d f)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_scale

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_addVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_addVec

/--
info: Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_addVec {n m : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f g : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval d (Obelisk.Readings.Pairing.PairingIsing.PathMaps.addVec f g) =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.addVec (Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval d f)
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval d g)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_addVec

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_scaleVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_scaleVec

/--
info: Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_scaleVec {n m : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (z : Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval d (Obelisk.Readings.Pairing.PairingIsing.PathMaps.scaleVec z f) =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.scaleVec z (Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval d f)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_scaleVec

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_zeroVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_zeroVec

/--
info: Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_zeroVec {n m : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval d Obelisk.Readings.Pairing.PairingIsing.PathMaps.zeroVec =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.zeroVec
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_zeroVec
