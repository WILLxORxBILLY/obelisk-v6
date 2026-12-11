import ObeliskV6.Bridges.PairingIsingGram

/-! # Guard entries for `ObeliskV6.Bridges.PairingIsingGram`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingIsingGram — `core/ObeliskV6/Bridges/PairingIsingGram.lean` -/

/--
info: 'ObeliskV6.Bridges.PairingIsingGram.pairingGram_eq_loop_power' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingGram.pairingGram_eq_loop_power

/--
info: ObeliskV6.Bridges.PairingIsingGram.pairingGram_eq_loop_power (m : Nat) (p q : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hq : ObeliskV6.Bridges.PairingGram.isPairing q = true)
  (hpNC : ObeliskV6.Bridges.PairingGram.nonCrossing p = true)
  (hqNC : ObeliskV6.Bridges.PairingGram.nonCrossing q = true) (hpLen : List.length p = 2 * m)
  (hqLen : List.length q = 2 * m) :
  ObeliskV6.Bridges.PairingOperationalJoin.pairingGram m p q =
    Obelisk.Readings.Pairing.PairingIsing.Scalar.delta ^ ObeliskV6.Bridges.PairingGram.loops p q
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingGram.pairingGram_eq_loop_power

/--
info: 'ObeliskV6.Bridges.PairingIsingGram.loop_gram_factorization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingGram.loop_gram_factorization

/--
info: ObeliskV6.Bridges.PairingIsingGram.loop_gram_factorization (m : Nat) (p q : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hq : ObeliskV6.Bridges.PairingGram.isPairing q = true)
  (hpNC : ObeliskV6.Bridges.PairingGram.nonCrossing p = true)
  (hqNC : ObeliskV6.Bridges.PairingGram.nonCrossing q = true) (hpLen : List.length p = 2 * m)
  (hqLen : List.length q = 2 * m) :
  Obelisk.Readings.Pairing.PairingIsing.Scalar.delta ^ ObeliskV6.Bridges.PairingGram.loops p q =
    Obelisk.Readings.Pairing.PairingIsing.Scalar.metricWeight m *
      Obelisk.Readings.Pairing.PairingIsing.Endpoint.cubeSum (m - 1)
        fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1)) =>
        ObeliskV6.Bridges.PairingOperationalJoin.pairingState m p x *
          ObeliskV6.Bridges.PairingOperationalJoin.pairingState m q x
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingGram.loop_gram_factorization

/--
info: 'ObeliskV6.Bridges.PairingIsingGram.unweighted_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingGram.unweighted_gram

/--
info: ObeliskV6.Bridges.PairingIsingGram.unweighted_gram (m : Nat) (p q : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hq : ObeliskV6.Bridges.PairingGram.isPairing q = true)
  (hpNC : ObeliskV6.Bridges.PairingGram.nonCrossing p = true)
  (hqNC : ObeliskV6.Bridges.PairingGram.nonCrossing q = true) (hpLen : List.length p = 2 * m)
  (hqLen : List.length q = 2 * m) :
  (Obelisk.Readings.Pairing.PairingIsing.Endpoint.cubeSum (m - 1)
      fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube (m - 1)) =>
      ObeliskV6.Bridges.PairingOperationalJoin.pairingState m p x *
        ObeliskV6.Bridges.PairingOperationalJoin.pairingState m q x) =
    Obelisk.Readings.Pairing.PairingIsing.Scalar.delta ^ (m + ObeliskV6.Bridges.PairingGram.loops p q)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingGram.unweighted_gram
