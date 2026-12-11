import ObeliskV6.Bridges.PairingDiagramState

/-! # Guard entries for `ObeliskV6.Bridges.PairingDiagramState`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingDiagramState — `core/ObeliskV6/Bridges/PairingDiagramState.lean` -/

/--
info: 'ObeliskV6.Bridges.PairingDiagramState.anchor_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramState.anchor_vacuum

/--
info: ObeliskV6.Bridges.PairingDiagramState.anchor_vacuum (n : Nat) (x : Obelisk.Readings.Pairing.PairingIsing.Cube n)
  (i : Fin (n + 1)) :
  Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.anchor false x i =
    ObeliskV6.Bridges.PairingPathEvaluation.evenBit (n + 1) x (↑i : Nat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramState.anchor_vacuum

/--
info: 'ObeliskV6.Bridges.PairingDiagramState.pairingState_shared_odd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramState.pairingState_shared_odd

/--
info: ObeliskV6.Bridges.PairingDiagramState.pairingState_shared_odd (n : Nat) (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (i : Fin (n + 1)) (hr : 2 * (↑i : Nat) + 2 < List.length p)
  (hcup : ObeliskV6.Bridges.PairingGram.partner p (2 * (↑i : Nat) + 1) = 2 * (↑i : Nat) + 2) (b : Bool)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  ObeliskV6.Bridges.PairingOperationalJoin.pairingState (n + 2) p
      (Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert i b x) =
    ObeliskV6.Bridges.PairingOperationalJoin.pairingState (n + 1)
      (ObeliskV6.Bridges.PairingCapSurgery.cap p (2 * (↑i : Nat) + 1)) x
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramState.pairingState_shared_odd

/--
info: 'ObeliskV6.Bridges.PairingDiagramState.pairingState_shared_even' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramState.pairingState_shared_even

/--
info: ObeliskV6.Bridges.PairingDiagramState.pairingState_shared_even (n : Nat) (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (i : Fin (n + 1)) (hr : 2 * (↑i : Nat) + 1 < List.length p)
  (hcup : ObeliskV6.Bridges.PairingGram.partner p (2 * (↑i : Nat)) = 2 * (↑i : Nat) + 1) (b : Bool)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  ObeliskV6.Bridges.PairingOperationalJoin.pairingState (n + 2) p
      (Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert i b x) =
    if b = ObeliskV6.Bridges.PairingPathEvaluation.evenBit (n + 1) x (↑i : Nat) then
      Obelisk.Readings.Pairing.PairingIsing.Scalar.delta *
        ObeliskV6.Bridges.PairingOperationalJoin.pairingState (n + 1)
          (ObeliskV6.Bridges.PairingCapSurgery.cap p (2 * (↑i : Nat))) x
    else 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramState.pairingState_shared_even

/--
info: 'ObeliskV6.Bridges.PairingDiagramState.pairingState_shared_last' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramState.pairingState_shared_last

/--
info: ObeliskV6.Bridges.PairingDiagramState.pairingState_shared_last (n : Nat) (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hr : 2 * (n + 1) + 1 < List.length p)
  (hcup : ObeliskV6.Bridges.PairingGram.partner p (2 * (n + 1)) = 2 * (n + 1) + 1) (b : Bool)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  ObeliskV6.Bridges.PairingOperationalJoin.pairingState (n + 2) p
      (Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert ⟨n, ⋯⟩ b x) =
    if b = false then
      Obelisk.Readings.Pairing.PairingIsing.Scalar.delta *
        ObeliskV6.Bridges.PairingOperationalJoin.pairingState (n + 1)
          (ObeliskV6.Bridges.PairingCapSurgery.cap p (2 * (n + 1))) x
    else 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramState.pairingState_shared_last

/--
info: 'ObeliskV6.Bridges.PairingDiagramState.cup_insert_state' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramState.cup_insert_state

/--
info: ObeliskV6.Bridges.PairingDiagramState.cup_insert_state (n : Nat) (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hlen : List.length p = 2 * (n + 1))
  (r : Fin (2 * (n + 1) + 1))
  (f :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (2 * (n + 1))
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one)
  (hf :
    ∀ (x : Obelisk.Readings.Pairing.PairingIsing.Cube n),
      f (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumPath n x) =
        ObeliskV6.Bridges.PairingOperationalJoin.pairingState (n + 1) p x)
  (y : Obelisk.Readings.Pairing.PairingIsing.Cube (n + 1)) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup r f
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumPath (n + 1) y) =
    ObeliskV6.Bridges.PairingOperationalJoin.pairingState (n + 2)
      (ObeliskV6.Bridges.PairingIntervalLists.insertCup p (↑r : Nat)) y
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramState.cup_insert_state

/--
info: def ObeliskV6.Bridges.PairingDiagramState.initialState : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec 0
  Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one :=
fun
    (x :
      Obelisk.Readings.Pairing.PairingIsing.Charges.Path 0 Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
        Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one) =>
  1
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingDiagramState.initialState

/--
info: def ObeliskV6.Bridges.PairingDiagramState.cupWordState : {m : Nat} →
  ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord m →
    Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (2 * m) Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one :=
fun {m : Nat} (w : ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord m) =>
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval (ObeliskV6.Bridges.PairingDiagramNormalForm.term w)
    ObeliskV6.Bridges.PairingDiagramState.initialState
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingDiagramState.cupWordState

/--
info: def ObeliskV6.Bridges.PairingDiagramState.pairingPathState : (m : Nat) →
  ObeliskV6.Bridges.PairingGram.Pairing →
    Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (2 * m) Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one :=
fun (x : Nat) (x_1 : ObeliskV6.Bridges.PairingGram.Pairing)
    (x_2 :
      Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * x)
        Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
        Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one) =>
  match x, x_1, x_2 with
  | 0, p, x => ObeliskV6.Bridges.PairingOperationalJoin.pairingState 0 p fun (i : Fin (0 - 1)) => i.elim0
  | n.succ, p, q =>
    ObeliskV6.Bridges.PairingOperationalJoin.pairingState (n + 1) p
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumCube n q)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingDiagramState.pairingPathState

/--
info: 'ObeliskV6.Bridges.PairingDiagramState.cupWordState_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramState.cupWordState_eq

/--
info: ObeliskV6.Bridges.PairingDiagramState.cupWordState_eq {m : Nat}
  (w : ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord m) :
  ObeliskV6.Bridges.PairingDiagramState.cupWordState w =
    ObeliskV6.Bridges.PairingDiagramState.pairingPathState m (ObeliskV6.Bridges.PairingDiagramNormalForm.decode w)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramState.cupWordState_eq

/--
info: 'ObeliskV6.Bridges.PairingDiagramState.cupWord_pairingState' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramState.cupWord_pairingState

/--
info: ObeliskV6.Bridges.PairingDiagramState.cupWord_pairingState (n : Nat)
  (w : ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord (n + 1)) (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval (ObeliskV6.Bridges.PairingDiagramNormalForm.term w)
      ObeliskV6.Bridges.PairingDiagramState.initialState
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumPath n x) =
    ObeliskV6.Bridges.PairingOperationalJoin.pairingState (n + 1) (ObeliskV6.Bridges.PairingDiagramNormalForm.decode w)
      x
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramState.cupWord_pairingState

/--
info: 'ObeliskV6.Bridges.PairingDiagramState.eval_encode_pairingState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramState.eval_encode_pairingState

/--
info: ObeliskV6.Bridges.PairingDiagramState.eval_encode_pairingState (n : Nat) (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hnc : ObeliskV6.Bridges.PairingGram.nonCrossing p = true)
  (hlen : List.length p = 2 * (n + 1)) (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval
      (ObeliskV6.Bridges.PairingDiagramNormalForm.term
        (ObeliskV6.Bridges.PairingDiagramNormalForm.encode (n + 1) p hp hnc hlen))
      ObeliskV6.Bridges.PairingDiagramState.initialState
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumPath n x) =
    ObeliskV6.Bridges.PairingOperationalJoin.pairingState (n + 1) p x
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramState.eval_encode_pairingState

/--
info: 'ObeliskV6.Bridges.PairingDiagramState.cupWord_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramState.cupWord_vacuum

/--
info: ObeliskV6.Bridges.PairingDiagramState.cupWord_vacuum :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval
      (ObeliskV6.Bridges.PairingDiagramNormalForm.term ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord.empty)
      ObeliskV6.Bridges.PairingDiagramState.initialState
      (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.nil
        Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one) =
    ObeliskV6.Bridges.PairingOperationalJoin.pairingState 0 [] fun (i : Fin (0 - 1)) => i.elim0
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramState.cupWord_vacuum
