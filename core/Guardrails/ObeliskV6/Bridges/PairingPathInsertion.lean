import ObeliskV6.Bridges.PairingPathInsertion

/-! # Guard entries for `ObeliskV6.Bridges.PairingPathInsertion`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingPathInsertion — `core/ObeliskV6/Bridges/PairingPathInsertion.lean` -/

/--
info: 'ObeliskV6.Bridges.PairingPathInsertion.evenHeight_insert' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPathInsertion.evenHeight_insert

/--
info: ObeliskV6.Bridges.PairingPathInsertion.evenHeight_insert {n : Nat} (i : Fin (n + 1)) (b : Bool)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) (v : Nat) :
  ObeliskV6.Bridges.PairingOperationalJoin.evenHeight (n + 2)
      (Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert i b x) v =
    if v ≤ (↑i : Nat) then ObeliskV6.Bridges.PairingOperationalJoin.evenHeight (n + 1) x v
    else
      if v = (↑i : Nat) + 1 then ObeliskV6.Bridges.PairingPathEvaluation.bitHeight b
      else ObeliskV6.Bridges.PairingOperationalJoin.evenHeight (n + 1) x (v - 1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPathInsertion.evenHeight_insert

/--
info: 'ObeliskV6.Bridges.PairingPathInsertion.pathHeight_insert_odd' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPathInsertion.pathHeight_insert_odd

/--
info: ObeliskV6.Bridges.PairingPathInsertion.pathHeight_insert_odd {n : Nat} (i : Fin (n + 1)) (b : Bool)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  ObeliskV6.Bridges.PairingOperationalJoin.pathHeight (n + 2)
      (Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert i b x) =
    ObeliskV6.Bridges.PairingCapSurgery.insertHeight (ObeliskV6.Bridges.PairingOperationalJoin.pathHeight (n + 1) x)
      (2 * (↑i : Nat) + 1) (ObeliskV6.Bridges.PairingPathEvaluation.bitHeight b)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPathInsertion.pathHeight_insert_odd

/--
info: 'ObeliskV6.Bridges.PairingPathInsertion.pathHeight_insert_even' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPathInsertion.pathHeight_insert_even

/--
info: ObeliskV6.Bridges.PairingPathInsertion.pathHeight_insert_even {n : Nat} (i : Fin (n + 1))
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  ObeliskV6.Bridges.PairingOperationalJoin.pathHeight (n + 2)
      (Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert i
        (ObeliskV6.Bridges.PairingPathEvaluation.evenBit (n + 1) x (↑i : Nat)) x) =
    ObeliskV6.Bridges.PairingCapSurgery.insertHeight (ObeliskV6.Bridges.PairingOperationalJoin.pathHeight (n + 1) x)
      (2 * (↑i : Nat)) 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPathInsertion.pathHeight_insert_even

/--
info: 'ObeliskV6.Bridges.PairingPathInsertion.pathHeight_insert_last' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPathInsertion.pathHeight_insert_last

/--
info: ObeliskV6.Bridges.PairingPathInsertion.pathHeight_insert_last {n : Nat}
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  ObeliskV6.Bridges.PairingOperationalJoin.pathHeight (n + 2)
      (Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert ⟨n, ⋯⟩ false x) =
    ObeliskV6.Bridges.PairingCapSurgery.insertHeight (ObeliskV6.Bridges.PairingOperationalJoin.pathHeight (n + 1) x)
      (2 * (n + 1)) 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPathInsertion.pathHeight_insert_last

/--
info: 'ObeliskV6.Bridges.PairingPathInsertion.compatible_even_insert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPathInsertion.compatible_even_insert

/--
info: ObeliskV6.Bridges.PairingPathInsertion.compatible_even_insert {n : Nat} (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (i : Fin (n + 1)) (b : Bool) (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) (hr : 2 * (↑i : Nat) < List.length p)
  (hcup : ObeliskV6.Bridges.PairingGram.partner p (2 * (↑i : Nat)) = 2 * (↑i : Nat) + 1)
  (hc :
    ObeliskV6.Bridges.PairingOperationalJoin.compatible (n + 2) p
        (Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert i b x) =
      true) :
  b = ObeliskV6.Bridges.PairingPathEvaluation.evenBit (n + 1) x (↑i : Nat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPathInsertion.compatible_even_insert

/--
info: 'ObeliskV6.Bridges.PairingPathInsertion.compatible_last_insert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPathInsertion.compatible_last_insert

/--
info: ObeliskV6.Bridges.PairingPathInsertion.compatible_last_insert {n : Nat} (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (b : Bool) (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) (hr : 2 * (n + 1) < List.length p)
  (hcup : ObeliskV6.Bridges.PairingGram.partner p (2 * (n + 1)) = 2 * (n + 1) + 1)
  (hc :
    ObeliskV6.Bridges.PairingOperationalJoin.compatible (n + 2) p
        (Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert ⟨n, ⋯⟩ b x) =
      true) :
  b = false
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPathInsertion.compatible_last_insert

/--
info: 'ObeliskV6.Bridges.PairingPathInsertion.compatible_iff_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPathInsertion.compatible_iff_all

/--
info: ObeliskV6.Bridges.PairingPathInsertion.compatible_iff_all (m : Nat) (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (x : Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1)) :
  ObeliskV6.Bridges.PairingOperationalJoin.compatible m p x = true ↔
    ObeliskV6.Bridges.PairingCapSurgery.AllHeights p (ObeliskV6.Bridges.PairingOperationalJoin.pathHeight m x)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPathInsertion.compatible_iff_all

/--
info: def ObeliskV6.Bridges.PairingPathInsertion.oddChoice : {n : Nat} →
  ObeliskV6.Bridges.PairingGram.Pairing → Fin (n + 1) → Obelisk.Readings.Pairing.PairingIsing.Cube n → Bool :=
fun {n : Nat} (p : ObeliskV6.Bridges.PairingGram.Pairing) (i : Fin (n + 1))
    (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
  ObeliskV6.Bridges.PairingPathEvaluation.evenBit (n + 1) x
    (ObeliskV6.Bridges.PairingCapSurgery.drop (2 * (↑i : Nat) + 1)
        (ObeliskV6.Bridges.PairingGram.partner p (2 * (↑i : Nat) + 1)) /
      2)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingPathInsertion.oddChoice

/--
info: 'ObeliskV6.Bridges.PairingPathInsertion.compatible_odd_shared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPathInsertion.compatible_odd_shared

/--
info: ObeliskV6.Bridges.PairingPathInsertion.compatible_odd_shared {n : Nat} (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (i : Fin (n + 1))
  (hr : 2 * (↑i : Nat) + 1 + 1 < List.length p)
  (hshared : ObeliskV6.Bridges.PairingGram.partner p (2 * (↑i : Nat) + 1) = 2 * (↑i : Nat) + 1 + 1) (b : Bool)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  ObeliskV6.Bridges.PairingOperationalJoin.compatible (n + 2) p
        (Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert i b x) =
      true ↔
    ObeliskV6.Bridges.PairingOperationalJoin.compatible (n + 1)
        (ObeliskV6.Bridges.PairingCapSurgery.cap p (2 * (↑i : Nat) + 1)) x =
      true
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPathInsertion.compatible_odd_shared

/--
info: 'ObeliskV6.Bridges.PairingPathInsertion.compatible_odd_nonshared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPathInsertion.compatible_odd_nonshared

/--
info: ObeliskV6.Bridges.PairingPathInsertion.compatible_odd_nonshared {n : Nat} (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hnc : ObeliskV6.Bridges.PairingGram.nonCrossing p = true)
  (i : Fin (n + 1)) (hr : 2 * (↑i : Nat) + 1 + 1 < List.length p)
  (hshared : ObeliskV6.Bridges.PairingGram.partner p (2 * (↑i : Nat) + 1) ≠ 2 * (↑i : Nat) + 1 + 1) (b : Bool)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  ObeliskV6.Bridges.PairingOperationalJoin.compatible (n + 2) p
        (Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert i b x) =
      true ↔
    ObeliskV6.Bridges.PairingOperationalJoin.compatible (n + 1)
          (ObeliskV6.Bridges.PairingCapSurgery.cap p (2 * (↑i : Nat) + 1)) x =
        true ∧
      b = ObeliskV6.Bridges.PairingPathInsertion.oddChoice p i x
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPathInsertion.compatible_odd_nonshared

/--
info: 'ObeliskV6.Bridges.PairingPathInsertion.compatible_even_anchor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPathInsertion.compatible_even_anchor

/--
info: ObeliskV6.Bridges.PairingPathInsertion.compatible_even_anchor {n : Nat} (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hnc : ObeliskV6.Bridges.PairingGram.nonCrossing p = true)
  (i : Fin (n + 1)) (hr : 2 * (↑i : Nat) + 1 < List.length p) (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  ObeliskV6.Bridges.PairingOperationalJoin.compatible (n + 2) p
        (Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert i
          (ObeliskV6.Bridges.PairingPathEvaluation.evenBit (n + 1) x (↑i : Nat)) x) =
      true ↔
    ObeliskV6.Bridges.PairingOperationalJoin.compatible (n + 1)
        (ObeliskV6.Bridges.PairingCapSurgery.cap p (2 * (↑i : Nat))) x =
      true
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPathInsertion.compatible_even_anchor

/--
info: 'ObeliskV6.Bridges.PairingPathInsertion.compatible_even_shared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPathInsertion.compatible_even_shared

/--
info: ObeliskV6.Bridges.PairingPathInsertion.compatible_even_shared {n : Nat} (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (i : Fin (n + 1)) (hr : 2 * (↑i : Nat) + 1 < List.length p)
  (hshared : ObeliskV6.Bridges.PairingGram.partner p (2 * (↑i : Nat)) = 2 * (↑i : Nat) + 1) (b : Bool)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  ObeliskV6.Bridges.PairingOperationalJoin.compatible (n + 2) p
        (Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert i b x) =
      true ↔
    b = ObeliskV6.Bridges.PairingPathEvaluation.evenBit (n + 1) x (↑i : Nat) ∧
      ObeliskV6.Bridges.PairingOperationalJoin.compatible (n + 1)
          (ObeliskV6.Bridges.PairingCapSurgery.cap p (2 * (↑i : Nat))) x =
        true
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPathInsertion.compatible_even_shared

/--
info: 'ObeliskV6.Bridges.PairingPathInsertion.compatible_last_anchor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPathInsertion.compatible_last_anchor

/--
info: ObeliskV6.Bridges.PairingPathInsertion.compatible_last_anchor {n : Nat} (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hnc : ObeliskV6.Bridges.PairingGram.nonCrossing p = true)
  (hr : 2 * (n + 1) + 1 < List.length p) (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  ObeliskV6.Bridges.PairingOperationalJoin.compatible (n + 2) p
        (Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert ⟨n, ⋯⟩ false x) =
      true ↔
    ObeliskV6.Bridges.PairingOperationalJoin.compatible (n + 1)
        (ObeliskV6.Bridges.PairingCapSurgery.cap p (2 * (n + 1))) x =
      true
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPathInsertion.compatible_last_anchor

/--
info: 'ObeliskV6.Bridges.PairingPathInsertion.compatible_last_shared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPathInsertion.compatible_last_shared

/--
info: ObeliskV6.Bridges.PairingPathInsertion.compatible_last_shared {n : Nat} (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hr : 2 * (n + 1) + 1 < List.length p)
  (hshared : ObeliskV6.Bridges.PairingGram.partner p (2 * (n + 1)) = 2 * (n + 1) + 1) (b : Bool)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  ObeliskV6.Bridges.PairingOperationalJoin.compatible (n + 2) p
        (Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert ⟨n, ⋯⟩ b x) =
      true ↔
    b = false ∧
      ObeliskV6.Bridges.PairingOperationalJoin.compatible (n + 1)
          (ObeliskV6.Bridges.PairingCapSurgery.cap p (2 * (n + 1))) x =
        true
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPathInsertion.compatible_last_shared
