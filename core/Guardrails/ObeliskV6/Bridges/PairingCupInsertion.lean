import ObeliskV6.Bridges.PairingCupInsertion

/-! # Guard entries for `ObeliskV6.Bridges.PairingCupInsertion`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingCupInsertion — `core/ObeliskV6/Bridges/PairingCupInsertion.lean` -/

/--
info: 'ObeliskV6.Bridges.PairingCupInsertion.insertCup_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCupInsertion.insertCup_cap

/--
info: ObeliskV6.Bridges.PairingCupInsertion.insertCup_cap (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (r : Nat) (hr : r + 1 < List.length p)
  (hcup : ObeliskV6.Bridges.PairingGram.partner p r = r + 1) :
  ObeliskV6.Bridges.PairingIntervalLists.insertCup (ObeliskV6.Bridges.PairingCapSurgery.cap p r) r = p
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCupInsertion.insertCup_cap

/--
info: 'ObeliskV6.Bridges.PairingCupInsertion.skip_insert_comm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCupInsertion.skip_insert_comm

/--
info: ObeliskV6.Bridges.PairingCupInsertion.skip_insert_comm (i j k : Nat) (hij : i ≤ j) :
  ObeliskV6.Bridges.PairingCapSurgery.skip i (ObeliskV6.Bridges.PairingCapSurgery.skip j k) =
    ObeliskV6.Bridges.PairingCapSurgery.skip (j + 2) (ObeliskV6.Bridges.PairingCapSurgery.skip i k)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCupInsertion.skip_insert_comm

/--
info: 'ObeliskV6.Bridges.PairingCupInsertion.insertCup_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCupInsertion.insertCup_comm

/--
info: ObeliskV6.Bridges.PairingCupInsertion.insertCup_comm (p : ObeliskV6.Bridges.PairingGram.Pairing) (i j : Nat)
  (hij : i ≤ j) (hj : j ≤ List.length p) :
  ObeliskV6.Bridges.PairingIntervalLists.insertCup (ObeliskV6.Bridges.PairingIntervalLists.insertCup p j) i =
    ObeliskV6.Bridges.PairingIntervalLists.insertCup (ObeliskV6.Bridges.PairingIntervalLists.insertCup p i) (j + 2)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCupInsertion.insertCup_comm

/--
info: 'ObeliskV6.Bridges.PairingCupInsertion.cup_insertCup_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCupInsertion.cup_insertCup_cases

/--
info: ObeliskV6.Bridges.PairingCupInsertion.cup_insertCup_cases (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (s : Nat) (hs : s ≤ List.length p) (r : Nat)
  (hr : r + 1 < List.length (ObeliskV6.Bridges.PairingIntervalLists.insertCup p s))
  (hcup : ObeliskV6.Bridges.PairingGram.partner (ObeliskV6.Bridges.PairingIntervalLists.insertCup p s) r = r + 1) :
  r = s ∨
    r + 1 < s ∧ ObeliskV6.Bridges.PairingGram.partner p r = r + 1 ∨
      s + 1 < r ∧ ObeliskV6.Bridges.PairingGram.partner p (r - 2) = r - 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCupInsertion.cup_insertCup_cases
