import ObeliskV6.Bridges.PairingIsingSectorJoin

/-! # Guard entries for `ObeliskV6.Bridges.PairingIsingSectorJoin`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingIsingSectorJoin — `core/ObeliskV6/Bridges/PairingIsingSectorJoin.lean` -/

/--
info: def ObeliskV6.Bridges.PairingIsingSectorJoin.vacuumPath : Obelisk.Readings.Pairing.PairingIsing.Charges.Path 2
  Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one :=
Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons Obelisk.Readings.Pairing.PairingIsing.Charges.Edge.one_sigma
  (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons Obelisk.Readings.Pairing.PairingIsing.Charges.Edge.sigma_one
    (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.nil Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one))
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingSectorJoin.vacuumPath

/--
info: def ObeliskV6.Bridges.PairingIsingSectorJoin.psiPath : Obelisk.Readings.Pairing.PairingIsing.Charges.Path 2
  Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.psi :=
Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons Obelisk.Readings.Pairing.PairingIsing.Charges.Edge.one_sigma
  (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons Obelisk.Readings.Pairing.PairingIsing.Charges.Edge.sigma_psi
    (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.nil Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.psi))
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingSectorJoin.psiPath

/--
info: 'ObeliskV6.Bridges.PairingIsingSectorJoin.vacuumPath_unique' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingSectorJoin.vacuumPath_unique

/--
info: ObeliskV6.Bridges.PairingIsingSectorJoin.vacuumPath_unique
  (p :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Path 2 Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one) :
  p = ObeliskV6.Bridges.PairingIsingSectorJoin.vacuumPath
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingSectorJoin.vacuumPath_unique

/--
info: 'ObeliskV6.Bridges.PairingIsingSectorJoin.psiPath_unique' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingSectorJoin.psiPath_unique

/--
info: ObeliskV6.Bridges.PairingIsingSectorJoin.psiPath_unique
  (p :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Path 2 Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.psi) :
  p = ObeliskV6.Bridges.PairingIsingSectorJoin.psiPath
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingSectorJoin.psiPath_unique

/--
info: def ObeliskV6.Bridges.PairingIsingSectorJoin.twoCupCap : {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} →
  Obelisk.Readings.Pairing.PairingIsing.Charges.Vec 2 a b → Obelisk.Readings.Pairing.PairingIsing.Charges.Vec 2 a b :=
fun {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
    (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec 2 a b) =>
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup 0 (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap 0 f)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingSectorJoin.twoCupCap

/--
info: def ObeliskV6.Bridges.PairingIsingSectorJoin.twoComplement : {a b :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} →
  Obelisk.Readings.Pairing.PairingIsing.Charges.Vec 2 a b → Obelisk.Readings.Pairing.PairingIsing.Charges.Vec 2 a b :=
fun {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
    (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec 2 a b)
    (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path 2 a b) =>
  f p - Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta * ObeliskV6.Bridges.PairingIsingSectorJoin.twoCupCap f p
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingSectorJoin.twoComplement

/--
info: 'ObeliskV6.Bridges.PairingIsingSectorJoin.twoCupCap_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingSectorJoin.twoCupCap_vacuum

/--
info: ObeliskV6.Bridges.PairingIsingSectorJoin.twoCupCap_vacuum
  (f :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Vec 2 Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one) :
  ObeliskV6.Bridges.PairingIsingSectorJoin.twoCupCap f =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.scaleVec Obelisk.Readings.Pairing.PairingIsing.Scalar.delta f
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingSectorJoin.twoCupCap_vacuum

/--
info: 'ObeliskV6.Bridges.PairingIsingSectorJoin.twoCupCap_psi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingSectorJoin.twoCupCap_psi

/--
info: ObeliskV6.Bridges.PairingIsingSectorJoin.twoCupCap_psi
  (f :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Vec 2 Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.psi) :
  ObeliskV6.Bridges.PairingIsingSectorJoin.twoCupCap f = Obelisk.Readings.Pairing.PairingIsing.PathMaps.zeroVec
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingSectorJoin.twoCupCap_psi

/--
info: 'ObeliskV6.Bridges.PairingIsingSectorJoin.twoComplement_vacuum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingSectorJoin.twoComplement_vacuum

/--
info: ObeliskV6.Bridges.PairingIsingSectorJoin.twoComplement_vacuum
  (f :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Vec 2 Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one) :
  ObeliskV6.Bridges.PairingIsingSectorJoin.twoComplement f = Obelisk.Readings.Pairing.PairingIsing.PathMaps.zeroVec
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingSectorJoin.twoComplement_vacuum

/--
info: 'ObeliskV6.Bridges.PairingIsingSectorJoin.twoComplement_psi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingSectorJoin.twoComplement_psi

/--
info: ObeliskV6.Bridges.PairingIsingSectorJoin.twoComplement_psi
  (f :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Vec 2 Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.psi) :
  ObeliskV6.Bridges.PairingIsingSectorJoin.twoComplement f = f
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingSectorJoin.twoComplement_psi

/--
info: def ObeliskV6.Bridges.PairingIsingSectorJoin.psiOne : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec 2
  Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.psi :=
fun
    (x :
      Obelisk.Readings.Pairing.PairingIsing.Charges.Path 2 Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
        Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.psi) =>
  1
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingSectorJoin.psiOne

/--
info: 'ObeliskV6.Bridges.PairingIsingSectorJoin.twoComplement_psi_nonzero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingSectorJoin.twoComplement_psi_nonzero

/--
info: ObeliskV6.Bridges.PairingIsingSectorJoin.twoComplement_psi_nonzero :
  ObeliskV6.Bridges.PairingIsingSectorJoin.twoComplement ObeliskV6.Bridges.PairingIsingSectorJoin.psiOne ≠
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.zeroVec
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingSectorJoin.twoComplement_psi_nonzero

/--
info: def ObeliskV6.Bridges.PairingIsingSectorJoin.readVacuum : (n : Nat) →
  Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (2 * (n + 1))
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one →
    Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState n :=
fun (n : Nat)
    (f :
      Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (2 * (n + 1))
        Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
        Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one)
    (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
  f (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumPath n x)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingSectorJoin.readVacuum

/--
info: def ObeliskV6.Bridges.PairingIsingSectorJoin.liftVacuum : (n : Nat) →
  Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState n →
    Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (2 * (n + 1))
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one :=
fun (n : Nat) (f : Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState n)
    (p :
      Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * (n + 1))
        Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
        Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one) =>
  f (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumCube n p)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingSectorJoin.liftVacuum

/--
info: 'ObeliskV6.Bridges.PairingIsingSectorJoin.readVacuum_liftVacuum' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingSectorJoin.readVacuum_liftVacuum

/--
info: ObeliskV6.Bridges.PairingIsingSectorJoin.readVacuum_liftVacuum (n : Nat)
  (f : Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState n) :
  ObeliskV6.Bridges.PairingIsingSectorJoin.readVacuum n (ObeliskV6.Bridges.PairingIsingSectorJoin.liftVacuum n f) = f
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingSectorJoin.readVacuum_liftVacuum

/--
info: 'ObeliskV6.Bridges.PairingIsingSectorJoin.liftVacuum_readVacuum' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingSectorJoin.liftVacuum_readVacuum

/--
info: ObeliskV6.Bridges.PairingIsingSectorJoin.liftVacuum_readVacuum (n : Nat)
  (f :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (2 * (n + 1))
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one) :
  ObeliskV6.Bridges.PairingIsingSectorJoin.liftVacuum n (ObeliskV6.Bridges.PairingIsingSectorJoin.readVacuum n f) = f
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingSectorJoin.liftVacuum_readVacuum

/--
info: 'ObeliskV6.Bridges.PairingIsingSectorJoin.cup_zero_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingSectorJoin.cup_zero_vacuum

/--
info: ObeliskV6.Bridges.PairingIsingSectorJoin.cup_zero_vacuum (n : Nat)
  (f :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (2 * (n + 1))
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one) :
  ObeliskV6.Bridges.PairingIsingSectorJoin.readVacuum (n + 1) (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup 0 f) =
    Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCup (ObeliskV6.Bridges.PairingIsingSectorJoin.readVacuum n f)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingSectorJoin.cup_zero_vacuum

/--
info: 'ObeliskV6.Bridges.PairingIsingSectorJoin.cap_zero_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingSectorJoin.cap_zero_vacuum

/--
info: ObeliskV6.Bridges.PairingIsingSectorJoin.cap_zero_vacuum (n : Nat)
  (f :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (2 * (n + 2))
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one) :
  ObeliskV6.Bridges.PairingIsingSectorJoin.readVacuum n (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap 0 f) =
    Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCap
      (ObeliskV6.Bridges.PairingIsingSectorJoin.readVacuum (n + 1) f)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingSectorJoin.cap_zero_vacuum

/--
info: 'ObeliskV6.Bridges.PairingIsingSectorJoin.cup_one_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingSectorJoin.cup_one_vacuum

/--
info: ObeliskV6.Bridges.PairingIsingSectorJoin.cup_one_vacuum (n : Nat)
  (f :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (2 * (n + 1))
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one) :
  ObeliskV6.Bridges.PairingIsingSectorJoin.readVacuum (n + 1)
      (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup ⟨1, ⋯⟩ f) =
    Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCup (ObeliskV6.Bridges.PairingIsingSectorJoin.readVacuum n f)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingSectorJoin.cup_one_vacuum

/--
info: 'ObeliskV6.Bridges.PairingIsingSectorJoin.cap_one_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingSectorJoin.cap_one_vacuum

/--
info: ObeliskV6.Bridges.PairingIsingSectorJoin.cap_one_vacuum (n : Nat)
  (f :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (2 * (n + 2))
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one) :
  ObeliskV6.Bridges.PairingIsingSectorJoin.readVacuum n (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap ⟨1, ⋯⟩ f) =
    Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCap
      (ObeliskV6.Bridges.PairingIsingSectorJoin.readVacuum (n + 1) f)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingSectorJoin.cap_one_vacuum

/--
info: def ObeliskV6.Bridges.PairingIsingSectorJoin.complementTerm : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term 2 2 :=
(Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.identity 2).add
  (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale (-Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta)
    ((Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cup 0 0).comp
      (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cap 0 0)))
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingSectorJoin.complementTerm

/--
info: def ObeliskV6.Bridges.PairingIsingSectorJoin.complementDiagram : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Diagram
  2 2 :=
Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm ObeliskV6.Bridges.PairingIsingSectorJoin.complementTerm
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingSectorJoin.complementDiagram

/--
info: 'ObeliskV6.Bridges.PairingIsingSectorJoin.act_complementDiagram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingSectorJoin.act_complementDiagram

/--
info: ObeliskV6.Bridges.PairingIsingSectorJoin.act_complementDiagram
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec 2 a b) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.act ObeliskV6.Bridges.PairingIsingSectorJoin.complementDiagram f =
    ObeliskV6.Bridges.PairingIsingSectorJoin.twoComplement f
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingSectorJoin.act_complementDiagram

/--
info: 'ObeliskV6.Bridges.PairingIsingSectorJoin.complementDiagram_vacuum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingSectorJoin.complementDiagram_vacuum

/--
info: ObeliskV6.Bridges.PairingIsingSectorJoin.complementDiagram_vacuum
  (f :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Vec 2 Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.act ObeliskV6.Bridges.PairingIsingSectorJoin.complementDiagram f =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.zeroVec
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingSectorJoin.complementDiagram_vacuum

/--
info: 'ObeliskV6.Bridges.PairingIsingSectorJoin.complementDiagram_psi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingSectorJoin.complementDiagram_psi

/--
info: ObeliskV6.Bridges.PairingIsingSectorJoin.complementDiagram_psi
  (f :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Vec 2 Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.psi) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.act ObeliskV6.Bridges.PairingIsingSectorJoin.complementDiagram f = f
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingSectorJoin.complementDiagram_psi

/--
info: 'ObeliskV6.Bridges.PairingIsingSectorJoin.complementDiagram_psi_nonzero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingSectorJoin.complementDiagram_psi_nonzero

/--
info: ObeliskV6.Bridges.PairingIsingSectorJoin.complementDiagram_psi_nonzero :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.act ObeliskV6.Bridges.PairingIsingSectorJoin.complementDiagram
      ObeliskV6.Bridges.PairingIsingSectorJoin.psiOne ≠
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.zeroVec
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingSectorJoin.complementDiagram_psi_nonzero

/--
info: 'ObeliskV6.Bridges.PairingIsingSectorJoin.complementDiagram_nonzero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingSectorJoin.complementDiagram_nonzero

/--
info: ObeliskV6.Bridges.PairingIsingSectorJoin.complementDiagram_nonzero :
  ObeliskV6.Bridges.PairingIsingSectorJoin.complementDiagram ≠
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.ofTerm (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.zero 2 2)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingSectorJoin.complementDiagram_nonzero
