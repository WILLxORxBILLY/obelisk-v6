import Obelisk.Readings.Pairing.PairingIsingDiagramAction

/-! # Guard entries for `Obelisk.Readings.Pairing.PairingIsingDiagramAction`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Pairing.PairingIsingDiagramAction — `core/Obelisk/Readings/Pairing/PairingIsingDiagramAction.lean` -/

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_related' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_related

/--
info: Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_related {n m : Nat}
  {d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m}
  (h : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related d e)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (v : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval d v = Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval e v
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_related

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Diagrams.act : {n m : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n m →
    {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} →
      Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b →
        Obelisk.Readings.Pairing.PairingIsing.Charges.Vec m a b :=
fun {n m : Nat} (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n m)
    {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} =>
  Quotient.liftOn d
    (fun (e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m) =>
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval e)
    ⋯
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Diagrams.act

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_ofTerm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_ofTerm

/--
info: Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_ofTerm {n m : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (v : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.act (Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm d) v =
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval d v
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_ofTerm

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_identity

/--
info: Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_identity (n : Nat)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (v : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.act (Obelisk.Readings.Pairing.PairingIsing.Diagrams.identityDiagram n)
      v =
    v
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_identity

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_compose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_compose

/--
info: Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_compose {n m k : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram m k)
  (e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n m)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (v : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.act (Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose d e) v =
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.act d (Obelisk.Readings.Pairing.PairingIsing.Diagrams.act e v)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_compose

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_addDiagram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_addDiagram

/--
info: Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_addDiagram {n m : Nat}
  (d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n m)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (v : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.act (Obelisk.Readings.Pairing.PairingIsing.Diagrams.addDiagram d e) v =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.addVec (Obelisk.Readings.Pairing.PairingIsing.Diagrams.act d v)
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.act e v)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_addDiagram

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_scaleDiagram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_scaleDiagram

/--
info: Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_scaleDiagram {n m : Nat}
  (z : Obelisk.Readings.Pairing.PairingIsing.Scalar) (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n m)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (v : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.act (Obelisk.Readings.Pairing.PairingIsing.Diagrams.scaleDiagram z d)
      v =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.scaleVec z (Obelisk.Readings.Pairing.PairingIsing.Diagrams.act d v)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_scaleDiagram

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_addVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_addVec

/--
info: Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_addVec {n m : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n m)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (u v : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.act d (Obelisk.Readings.Pairing.PairingIsing.PathMaps.addVec u v) =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.addVec (Obelisk.Readings.Pairing.PairingIsing.Diagrams.act d u)
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.act d v)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_addVec

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_scaleVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_scaleVec

/--
info: Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_scaleVec {n m : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n m)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (z : Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (v : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.act d (Obelisk.Readings.Pairing.PairingIsing.PathMaps.scaleVec z v) =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.scaleVec z (Obelisk.Readings.Pairing.PairingIsing.Diagrams.act d v)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_scaleVec

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_zeroVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_zeroVec

/--
info: Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_zeroVec {n m : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram n m)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.act d Obelisk.Readings.Pairing.PairingIsing.PathMaps.zeroVec =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.zeroVec
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_zeroVec

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_bubble' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_bubble

/--
info: Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_bubble (n : Nat) (i : Fin (n + 1))
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (v : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.act
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose
        (Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm
          (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cap n i))
        (Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm
          (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cup n i)))
      v =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.scaleVec Obelisk.Readings.Pairing.PairingIsing.Scalar.delta v
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_bubble

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_snake_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_snake_right

/--
info: Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_snake_right (n : Nat) (i : Fin (n + 1))
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (v : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 1) a b) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.act
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose
        (Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm
          (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cap (n + 1) i.succ))
        (Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm
          (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cup (n + 1) i.castSucc)))
      v =
    v
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_snake_right

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_snake_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_snake_left

/--
info: Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_snake_left (n : Nat) (i : Fin (n + 1))
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (v : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 1) a b) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.act
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.compose
        (Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm
          (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cap (n + 1) i.castSucc))
        (Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm
          (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cup (n + 1) i.succ)))
      v =
    v
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Diagrams.act_snake_left

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_related_in_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_related_in_context

/--
info: Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_related_in_context {n m k l : Nat}
  {d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m}
  (h : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related d e)
  (above : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term m k)
  (below : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term l n)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (v : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec l a b) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval (above.comp (d.comp below)) v =
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval (above.comp (e.comp below)) v
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval_related_in_context
