import ObeliskV6.Bridges.PairingDiagramShift

/-! # Guard entries for `ObeliskV6.Bridges.PairingDiagramShift`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingDiagramShift — `core/ObeliskV6/Bridges/PairingDiagramShift.lean` -/

/--
info: def ObeliskV6.Bridges.PairingDiagramShift.shift : {n m : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m →
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term (n + 1) (m + 1) :=
fun (x x_1 : Nat) (x_2 : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term x x_1) =>
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.brecOn x_2 ObeliskV6.Bridges.PairingDiagramShift.shift._f
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingDiagramShift.shift

/--
info: def ObeliskV6.Bridges.PairingDiagramShift.rightShift : {n m : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m →
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term (n + 1) (m + 1) :=
fun (x x_1 : Nat) (x_2 : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term x x_1) =>
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.brecOn x_2 ObeliskV6.Bridges.PairingDiagramShift.rightShift._f
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingDiagramShift.rightShift

/--
info: 'ObeliskV6.Bridges.PairingDiagramShift.shift_related' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramShift.shift_related

/--
info: ObeliskV6.Bridges.PairingDiagramShift.shift_related {n m : Nat}
  {d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m}
  (h : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related d e) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related (ObeliskV6.Bridges.PairingDiagramShift.shift d)
    (ObeliskV6.Bridges.PairingDiagramShift.shift e)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramShift.shift_related

/--
info: 'ObeliskV6.Bridges.PairingDiagramShift.rightShift_related' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramShift.rightShift_related

/--
info: ObeliskV6.Bridges.PairingDiagramShift.rightShift_related {n m : Nat}
  {d e : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m}
  (h : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related d e) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related (ObeliskV6.Bridges.PairingDiagramShift.rightShift d)
    (ObeliskV6.Bridges.PairingDiagramShift.rightShift e)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramShift.rightShift_related

/--
info: 'ObeliskV6.Bridges.PairingDiagramShift.shift_eval_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramShift.shift_eval_cons

/--
info: ObeliskV6.Bridges.PairingDiagramShift.shift_eval_cons {n m : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m)
  {a b c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 1) a c)
  (h : Obelisk.Readings.Pairing.PairingIsing.Charges.Edge a b)
  (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path m b c) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval (ObeliskV6.Bridges.PairingDiagramShift.shift d) f
      (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons h p) =
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval d
      (fun (q : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n b c) =>
        f (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons h q))
      p
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramShift.shift_eval_cons

/--
info: 'ObeliskV6.Bridges.PairingDiagramShift.shift_eval_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramShift.shift_eval_zero

/--
info: ObeliskV6.Bridges.PairingDiagramShift.shift_eval_zero {n m : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m)
  (h :
    ∀ (a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge)
      (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b),
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval d f = Obelisk.Readings.Pairing.PairingIsing.PathMaps.zeroVec)
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 1) a b) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval (ObeliskV6.Bridges.PairingDiagramShift.shift d) f =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.zeroVec
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramShift.shift_eval_zero
