import ObeliskV6.Bridges.PairingGramStep

/-! # Guard entries for `ObeliskV6.Bridges.PairingGramStep`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingGramStep — `core/ObeliskV6/Bridges/PairingGramStep.lean` -/

/--
info: 'ObeliskV6.Bridges.PairingGramStep.pairingGram_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingGramStep.pairingGram_cap

/--
info: ObeliskV6.Bridges.PairingGramStep.pairingGram_cap (n : Nat) (p q : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hq : ObeliskV6.Bridges.PairingGram.isPairing q = true)
  (_hpNC : ObeliskV6.Bridges.PairingGram.nonCrossing p = true)
  (hqNC : ObeliskV6.Bridges.PairingGram.nonCrossing q = true) (hpLen : List.length p = 2 * (n + 2))
  (hqLen : List.length q = 2 * (n + 2)) (r : Nat) (hr : r + 1 < List.length p)
  (hcup : ObeliskV6.Bridges.PairingGram.partner p r = r + 1) :
  ObeliskV6.Bridges.PairingOperationalJoin.pairingGram (n + 2) p q =
    (if ObeliskV6.Bridges.PairingGram.partner q r = r + 1 then Obelisk.Readings.Pairing.PairingIsing.Scalar.delta
      else 1) *
      ObeliskV6.Bridges.PairingOperationalJoin.pairingGram (n + 1) (ObeliskV6.Bridges.PairingCapSurgery.cap p r)
        (ObeliskV6.Bridges.PairingCapSurgery.cap q r)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingGramStep.pairingGram_cap
