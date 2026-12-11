import ObeliskV6.Bridges.PairingCapWeights

/-! # Guard entries for `ObeliskV6.Bridges.PairingCapWeights`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingCapWeights — `core/ObeliskV6/Bridges/PairingCapWeights.lean` -/

/--
info: 'ObeliskV6.Bridges.PairingCapWeights.evenLeftCount_cap_shared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapWeights.evenLeftCount_cap_shared

/--
info: ObeliskV6.Bridges.PairingCapWeights.evenLeftCount_cap_shared (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) {r : Nat} (hr : r + 1 < List.length p)
  (hshared : ObeliskV6.Bridges.PairingGram.partner p r = r + 1) :
  ObeliskV6.Bridges.PairingOperationalJoin.evenLeftCount p =
    ObeliskV6.Bridges.PairingOperationalJoin.evenLeftCount (ObeliskV6.Bridges.PairingCapSurgery.cap p r) +
      if r % 2 = 0 then 1 else 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapWeights.evenLeftCount_cap_shared

/--
info: 'ObeliskV6.Bridges.PairingCapWeights.evenLeftCount_cap_nonshared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapWeights.evenLeftCount_cap_nonshared

/--
info: ObeliskV6.Bridges.PairingCapWeights.evenLeftCount_cap_nonshared (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hnc : ObeliskV6.Bridges.PairingGram.nonCrossing p = true)
  {r : Nat} (hr : r + 1 < List.length p) (hshared : ObeliskV6.Bridges.PairingGram.partner p r ≠ r + 1) :
  ObeliskV6.Bridges.PairingOperationalJoin.evenLeftCount p =
    ObeliskV6.Bridges.PairingOperationalJoin.evenLeftCount (ObeliskV6.Bridges.PairingCapSurgery.cap p r) +
      if r % 2 = 1 then 1 else 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapWeights.evenLeftCount_cap_nonshared
