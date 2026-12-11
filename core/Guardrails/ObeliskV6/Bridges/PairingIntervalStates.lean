import ObeliskV6.Bridges.PairingIntervalStates

/-! # Guard entries for `ObeliskV6.Bridges.PairingIntervalStates`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingIntervalStates — `core/ObeliskV6/Bridges/PairingIntervalStates.lean` -/

/--
info: 'ObeliskV6.Bridges.PairingIntervalStates.pairingState_odd_cup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalStates.pairingState_odd_cup

/--
info: ObeliskV6.Bridges.PairingIntervalStates.pairingState_odd_cup (n : Nat) (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hr : 2 < List.length p)
  (hcup : ObeliskV6.Bridges.PairingGram.partner p 1 = 2) (b : Bool) (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  ObeliskV6.Bridges.PairingOperationalJoin.pairingState (n + 2) p
      (Obelisk.Readings.Pairing.PairingIsing.Endpoint.prepend b x) =
    ObeliskV6.Bridges.PairingOperationalJoin.pairingState (n + 1) (ObeliskV6.Bridges.PairingCapSurgery.cap p 1) x
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalStates.pairingState_odd_cup

/--
info: 'ObeliskV6.Bridges.PairingIntervalStates.pairingState_even_cup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalStates.pairingState_even_cup

/--
info: ObeliskV6.Bridges.PairingIntervalStates.pairingState_even_cup (n : Nat) (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hr : 1 < List.length p)
  (hcup : ObeliskV6.Bridges.PairingGram.partner p 0 = 1) (b : Bool) (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  ObeliskV6.Bridges.PairingOperationalJoin.pairingState (n + 2) p
      (Obelisk.Readings.Pairing.PairingIsing.Endpoint.prepend b x) =
    Obelisk.Readings.Pairing.PairingIsing.Basis.bitFactor true b *
      ObeliskV6.Bridges.PairingOperationalJoin.pairingState (n + 1) (ObeliskV6.Bridges.PairingCapSurgery.cap p 0) x
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalStates.pairingState_even_cup

/--
info: 'ObeliskV6.Bridges.PairingIntervalStates.pairingState_intervalPairing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalStates.pairingState_intervalPairing

/--
info: ObeliskV6.Bridges.PairingIntervalStates.pairingState_intervalPairing (n : Nat)
  (s x : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) :
  ObeliskV6.Bridges.PairingOperationalJoin.pairingState (n + 1)
      (ObeliskV6.Bridges.PairingIntervalLists.intervalPairing n s)
      (Obelisk.Readings.Pairing.PairingIsing.Basis.toCube n x) =
    Obelisk.Readings.Pairing.PairingIsing.Basis.state n s x
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalStates.pairingState_intervalPairing

/--
info: 'ObeliskV6.Bridges.PairingIntervalStates.pairingState_intervalPairing_cube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalStates.pairingState_intervalPairing_cube

/--
info: ObeliskV6.Bridges.PairingIntervalStates.pairingState_intervalPairing_cube (n : Nat)
  (s : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  ObeliskV6.Bridges.PairingOperationalJoin.pairingState (n + 1)
      (ObeliskV6.Bridges.PairingIntervalLists.intervalPairing n s) x =
    Obelisk.Readings.Pairing.PairingIsing.Basis.state n s (Obelisk.Readings.Pairing.PairingIsing.Basis.ofCube n x)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalStates.pairingState_intervalPairing_cube

/--
info: def ObeliskV6.Bridges.PairingIntervalStates.intervalSynth : (n : Nat) →
  (Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → Obelisk.Readings.Pairing.PairingIsing.Scalar) →
    Obelisk.Readings.Pairing.PairingIsing.Cube n → Obelisk.Readings.Pairing.PairingIsing.Scalar :=
fun (n : Nat) (a : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → Obelisk.Readings.Pairing.PairingIsing.Scalar)
    (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
  Obelisk.Readings.Pairing.PairingIsing.Basis.sumWords n
    fun (s : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) =>
    a s *
      ObeliskV6.Bridges.PairingOperationalJoin.pairingState (n + 1)
        (ObeliskV6.Bridges.PairingIntervalLists.intervalPairing n s) x
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIntervalStates.intervalSynth

/--
info: 'ObeliskV6.Bridges.PairingIntervalStates.intervalSynth_eq_synthCube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalStates.intervalSynth_eq_synthCube

/--
info: ObeliskV6.Bridges.PairingIntervalStates.intervalSynth_eq_synthCube (n : Nat)
  (a : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → Obelisk.Readings.Pairing.PairingIsing.Scalar) :
  ObeliskV6.Bridges.PairingIntervalStates.intervalSynth n a = Obelisk.Readings.Pairing.PairingIsing.Basis.synthCube n a
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalStates.intervalSynth_eq_synthCube

/--
info: 'ObeliskV6.Bridges.PairingIntervalStates.intervalSynth_analyse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalStates.intervalSynth_analyse

/--
info: ObeliskV6.Bridges.PairingIntervalStates.intervalSynth_analyse (n : Nat)
  (f : Obelisk.Readings.Pairing.PairingIsing.Cube n → Obelisk.Readings.Pairing.PairingIsing.Scalar) :
  ObeliskV6.Bridges.PairingIntervalStates.intervalSynth n
      (Obelisk.Readings.Pairing.PairingIsing.Basis.analyse n
        fun (w : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) =>
        f (Obelisk.Readings.Pairing.PairingIsing.Basis.toCube n w)) =
    f
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalStates.intervalSynth_analyse

/--
info: 'ObeliskV6.Bridges.PairingIntervalStates.intervalSynth_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalStates.intervalSynth_unique

/--
info: ObeliskV6.Bridges.PairingIntervalStates.intervalSynth_unique (n : Nat)
  (a b : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (h :
    ObeliskV6.Bridges.PairingIntervalStates.intervalSynth n a =
      ObeliskV6.Bridges.PairingIntervalStates.intervalSynth n b) :
  a = b
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalStates.intervalSynth_unique
