import ObeliskV6.Bridges.PairingIntervalLists

/-! # Guard entries for `ObeliskV6.Bridges.PairingIntervalLists`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingIntervalLists — `core/ObeliskV6/Bridges/PairingIntervalLists.lean` -/

/--
info: def ObeliskV6.Bridges.PairingIntervalLists.insertPartner : ObeliskV6.Bridges.PairingGram.Pairing → Nat → Nat → Nat :=
fun (p : ObeliskV6.Bridges.PairingGram.Pairing) (r k : Nat) =>
  if k = r then r + 1
  else
    if k = r + 1 then r
    else
      ObeliskV6.Bridges.PairingCapSurgery.skip r
        (ObeliskV6.Bridges.PairingGram.partner p (ObeliskV6.Bridges.PairingCapSurgery.drop r k))
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIntervalLists.insertPartner

/--
info: def ObeliskV6.Bridges.PairingIntervalLists.insertCup : ObeliskV6.Bridges.PairingGram.Pairing →
  Nat → ObeliskV6.Bridges.PairingGram.Pairing :=
fun (p : ObeliskV6.Bridges.PairingGram.Pairing) (r : Nat) =>
  List.map (ObeliskV6.Bridges.PairingIntervalLists.insertPartner p r) (List.range (List.length p + 2))
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIntervalLists.insertCup

/--
info: 'ObeliskV6.Bridges.PairingIntervalLists.insertCup_length' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalLists.insertCup_length

/--
info: ObeliskV6.Bridges.PairingIntervalLists.insertCup_length (p : ObeliskV6.Bridges.PairingGram.Pairing) (r : Nat) :
  List.length (ObeliskV6.Bridges.PairingIntervalLists.insertCup p r) = List.length p + 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalLists.insertCup_length

/--
info: 'ObeliskV6.Bridges.PairingIntervalLists.partner_insertCup' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalLists.partner_insertCup

/--
info: ObeliskV6.Bridges.PairingIntervalLists.partner_insertCup (p : ObeliskV6.Bridges.PairingGram.Pairing) (r k : Nat)
  (hk : k < List.length p + 2) :
  ObeliskV6.Bridges.PairingGram.partner (ObeliskV6.Bridges.PairingIntervalLists.insertCup p r) k =
    ObeliskV6.Bridges.PairingIntervalLists.insertPartner p r k
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalLists.partner_insertCup

/--
info: 'ObeliskV6.Bridges.PairingIntervalLists.partner_insertCup_left' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalLists.partner_insertCup_left

/--
info: ObeliskV6.Bridges.PairingIntervalLists.partner_insertCup_left (p : ObeliskV6.Bridges.PairingGram.Pairing) (r : Nat)
  (hr : r ≤ List.length p) :
  ObeliskV6.Bridges.PairingGram.partner (ObeliskV6.Bridges.PairingIntervalLists.insertCup p r) r = r + 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalLists.partner_insertCup_left

/--
info: 'ObeliskV6.Bridges.PairingIntervalLists.partner_insertCup_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalLists.partner_insertCup_right

/--
info: ObeliskV6.Bridges.PairingIntervalLists.partner_insertCup_right (p : ObeliskV6.Bridges.PairingGram.Pairing) (r : Nat)
  (hr : r ≤ List.length p) :
  ObeliskV6.Bridges.PairingGram.partner (ObeliskV6.Bridges.PairingIntervalLists.insertCup p r) (r + 1) = r
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalLists.partner_insertCup_right

/--
info: 'ObeliskV6.Bridges.PairingIntervalLists.partner_insertCup_skip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalLists.partner_insertCup_skip

/--
info: ObeliskV6.Bridges.PairingIntervalLists.partner_insertCup_skip (p : ObeliskV6.Bridges.PairingGram.Pairing) (r : Nat)
  (hr : r ≤ List.length p) (k : Nat) (hk : k < List.length p) :
  ObeliskV6.Bridges.PairingGram.partner (ObeliskV6.Bridges.PairingIntervalLists.insertCup p r)
      (ObeliskV6.Bridges.PairingCapSurgery.skip r k) =
    ObeliskV6.Bridges.PairingCapSurgery.skip r (ObeliskV6.Bridges.PairingGram.partner p k)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalLists.partner_insertCup_skip

/--
info: 'ObeliskV6.Bridges.PairingIntervalLists.insertCup_isPairing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalLists.insertCup_isPairing

/--
info: ObeliskV6.Bridges.PairingIntervalLists.insertCup_isPairing (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (r : Nat) (hr : r ≤ List.length p) :
  ObeliskV6.Bridges.PairingGram.isPairing (ObeliskV6.Bridges.PairingIntervalLists.insertCup p r) = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalLists.insertCup_isPairing

/--
info: 'ObeliskV6.Bridges.PairingIntervalLists.insertCup_nonCrossing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalLists.insertCup_nonCrossing

/--
info: ObeliskV6.Bridges.PairingIntervalLists.insertCup_nonCrossing (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hnc : ObeliskV6.Bridges.PairingGram.nonCrossing p = true) (r : Nat) (hr : r ≤ List.length p) :
  ObeliskV6.Bridges.PairingGram.nonCrossing (ObeliskV6.Bridges.PairingIntervalLists.insertCup p r) = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalLists.insertCup_nonCrossing

/--
info: 'ObeliskV6.Bridges.PairingIntervalLists.cap_insertCup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalLists.cap_insertCup

/--
info: ObeliskV6.Bridges.PairingIntervalLists.cap_insertCup (p : ObeliskV6.Bridges.PairingGram.Pairing) (r : Nat)
  (hr : r ≤ List.length p) :
  ObeliskV6.Bridges.PairingCapSurgery.cap (ObeliskV6.Bridges.PairingIntervalLists.insertCup p r) r = p
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalLists.cap_insertCup

/--
info: def ObeliskV6.Bridges.PairingIntervalLists.intervalPairing : (n : Nat) →
  Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → ObeliskV6.Bridges.PairingGram.Pairing :=
fun (x : Nat) (x_1 : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord x) =>
  Nat.brecOn (motive := fun (x : Nat) =>
    Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord x → ObeliskV6.Bridges.PairingGram.Pairing) x
    ObeliskV6.Bridges.PairingIntervalLists.intervalPairing._f x_1
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIntervalLists.intervalPairing

/--
info: 'ObeliskV6.Bridges.PairingIntervalLists.intervalPairing_length' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalLists.intervalPairing_length

/--
info: ObeliskV6.Bridges.PairingIntervalLists.intervalPairing_length (n : Nat)
  (w : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) :
  List.length (ObeliskV6.Bridges.PairingIntervalLists.intervalPairing n w) = 2 * (n + 1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalLists.intervalPairing_length

/--
info: 'ObeliskV6.Bridges.PairingIntervalLists.intervalPairing_isPairing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalLists.intervalPairing_isPairing

/--
info: ObeliskV6.Bridges.PairingIntervalLists.intervalPairing_isPairing (n : Nat)
  (w : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) :
  ObeliskV6.Bridges.PairingGram.isPairing (ObeliskV6.Bridges.PairingIntervalLists.intervalPairing n w) = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalLists.intervalPairing_isPairing

/--
info: 'ObeliskV6.Bridges.PairingIntervalLists.intervalPairing_nonCrossing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalLists.intervalPairing_nonCrossing

/--
info: ObeliskV6.Bridges.PairingIntervalLists.intervalPairing_nonCrossing (n : Nat)
  (w : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) :
  ObeliskV6.Bridges.PairingGram.nonCrossing (ObeliskV6.Bridges.PairingIntervalLists.intervalPairing n w) = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalLists.intervalPairing_nonCrossing

/--
info: 'ObeliskV6.Bridges.PairingIntervalLists.intervalPairing_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalLists.intervalPairing_cap

/--
info: ObeliskV6.Bridges.PairingIntervalLists.intervalPairing_cap (n : Nat) (b : Bool)
  (w : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) :
  ObeliskV6.Bridges.PairingCapSurgery.cap (ObeliskV6.Bridges.PairingIntervalLists.intervalPairing (n + 1) (b, w))
      (if b = true then 0 else 1) =
    ObeliskV6.Bridges.PairingIntervalLists.intervalPairing n w
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalLists.intervalPairing_cap

/--
info: 'ObeliskV6.Bridges.PairingIntervalLists.intervalPairing_cup' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalLists.intervalPairing_cup

/--
info: ObeliskV6.Bridges.PairingIntervalLists.intervalPairing_cup (n : Nat) (b : Bool)
  (w : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) :
  ObeliskV6.Bridges.PairingGram.partner (ObeliskV6.Bridges.PairingIntervalLists.intervalPairing (n + 1) (b, w))
      (if b = true then 0 else 1) =
    (if b = true then 0 else 1) + 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalLists.intervalPairing_cup

/--
info: 'ObeliskV6.Bridges.PairingIntervalLists.intervalPairing_first_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalLists.intervalPairing_first_cut

/--
info: ObeliskV6.Bridges.PairingIntervalLists.intervalPairing_first_cut (n : Nat) (b : Bool)
  (w : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) :
  ObeliskV6.Bridges.PairingGram.partner (ObeliskV6.Bridges.PairingIntervalLists.intervalPairing (n + 1) (b, w)) 0 = 1 ↔
    b = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalLists.intervalPairing_first_cut

/--
info: 'ObeliskV6.Bridges.PairingIntervalLists.intervalPairing_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalLists.intervalPairing_injective

/--
info: ObeliskV6.Bridges.PairingIntervalLists.intervalPairing_injective (n : Nat) :
  Function.Injective (ObeliskV6.Bridges.PairingIntervalLists.intervalPairing n)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalLists.intervalPairing_injective
