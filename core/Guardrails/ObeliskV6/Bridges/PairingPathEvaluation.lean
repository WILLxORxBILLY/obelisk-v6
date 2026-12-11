import ObeliskV6.Bridges.PairingPathEvaluation

/-! # Guard entries for `ObeliskV6.Bridges.PairingPathEvaluation`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingPathEvaluation — `core/ObeliskV6/Bridges/PairingPathEvaluation.lean` -/

/--
info: def ObeliskV6.Bridges.PairingPathEvaluation.bitHeight : Bool → Nat :=
fun (b : Bool) => if b = true then 2 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingPathEvaluation.bitHeight

/--
info: 'ObeliskV6.Bridges.PairingPathEvaluation.bitHeight_injective' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPathEvaluation.bitHeight_injective

/--
info: ObeliskV6.Bridges.PairingPathEvaluation.bitHeight_injective :
  Function.Injective ObeliskV6.Bridges.PairingPathEvaluation.bitHeight
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPathEvaluation.bitHeight_injective

/--
info: def ObeliskV6.Bridges.PairingPathEvaluation.evenBit : (m : Nat) →
  Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1) → Nat → Bool :=
fun (m : Nat) (x : Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1)) (v : Nat) =>
  if h : 0 < v ∧ v < m then x ⟨v - 1, ⋯⟩ else false
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingPathEvaluation.evenBit

/--
info: 'ObeliskV6.Bridges.PairingPathEvaluation.evenHeight_eq_bit' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPathEvaluation.evenHeight_eq_bit

/--
info: ObeliskV6.Bridges.PairingPathEvaluation.evenHeight_eq_bit (m : Nat)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1)) (v : Nat) :
  ObeliskV6.Bridges.PairingOperationalJoin.evenHeight m x v =
    ObeliskV6.Bridges.PairingPathEvaluation.bitHeight (ObeliskV6.Bridges.PairingPathEvaluation.evenBit m x v)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPathEvaluation.evenHeight_eq_bit

/--
info: 'ObeliskV6.Bridges.PairingPathEvaluation.evenHeight_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPathEvaluation.evenHeight_zero

/--
info: ObeliskV6.Bridges.PairingPathEvaluation.evenHeight_zero (m : Nat)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1)) :
  ObeliskV6.Bridges.PairingOperationalJoin.evenHeight m x 0 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPathEvaluation.evenHeight_zero

/--
info: 'ObeliskV6.Bridges.PairingPathEvaluation.evenHeight_outside' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPathEvaluation.evenHeight_outside

/--
info: ObeliskV6.Bridges.PairingPathEvaluation.evenHeight_outside (m : Nat)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1)) (v : Nat) (h : m ≤ v) :
  ObeliskV6.Bridges.PairingOperationalJoin.evenHeight m x v = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPathEvaluation.evenHeight_outside

/--
info: 'ObeliskV6.Bridges.PairingPathEvaluation.pathHeight_even' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPathEvaluation.pathHeight_even

/--
info: ObeliskV6.Bridges.PairingPathEvaluation.pathHeight_even (m : Nat)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1)) (v : Nat) :
  ObeliskV6.Bridges.PairingOperationalJoin.pathHeight m x (2 * v) =
    ObeliskV6.Bridges.PairingOperationalJoin.evenHeight m x v
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPathEvaluation.pathHeight_even

/--
info: 'ObeliskV6.Bridges.PairingPathEvaluation.pathHeight_odd' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPathEvaluation.pathHeight_odd

/--
info: ObeliskV6.Bridges.PairingPathEvaluation.pathHeight_odd (m : Nat)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1)) (v : Nat) :
  ObeliskV6.Bridges.PairingOperationalJoin.pathHeight m x (2 * v + 1) = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPathEvaluation.pathHeight_odd

/--
info: 'ObeliskV6.Bridges.PairingPathEvaluation.pathHeight_of_odd' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPathEvaluation.pathHeight_of_odd

/--
info: ObeliskV6.Bridges.PairingPathEvaluation.pathHeight_of_odd (m : Nat)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1)) (j : Nat) (hj : j % 2 = 1) :
  ObeliskV6.Bridges.PairingOperationalJoin.pathHeight m x j = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPathEvaluation.pathHeight_of_odd

/--
info: 'ObeliskV6.Bridges.PairingPathEvaluation.compatible_iff_heights' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPathEvaluation.compatible_iff_heights

/--
info: ObeliskV6.Bridges.PairingPathEvaluation.compatible_iff_heights (m : Nat) (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1)) :
  ObeliskV6.Bridges.PairingOperationalJoin.compatible m p x = true ↔
    ObeliskV6.Bridges.PairingCapSurgery.HeightCompatible p (ObeliskV6.Bridges.PairingOperationalJoin.pathHeight m x)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPathEvaluation.compatible_iff_heights

/--
info: 'ObeliskV6.Bridges.PairingPathEvaluation.compatible_cup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingPathEvaluation.compatible_cup

/--
info: ObeliskV6.Bridges.PairingPathEvaluation.compatible_cup (m : Nat) (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1))
  (h : ObeliskV6.Bridges.PairingOperationalJoin.compatible m p x = true) (r : Nat) (hr : r < List.length p)
  (hcup : ObeliskV6.Bridges.PairingGram.partner p r = r + 1) :
  ObeliskV6.Bridges.PairingOperationalJoin.pathHeight m x r =
    ObeliskV6.Bridges.PairingOperationalJoin.pathHeight m x (r + 2)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingPathEvaluation.compatible_cup
