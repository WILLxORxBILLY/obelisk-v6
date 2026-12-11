import ObeliskV6.Bridges.PairingGramRecursion

/-! # Guard entries for `ObeliskV6.Bridges.PairingGramRecursion`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingGramRecursion — `core/ObeliskV6/Bridges/PairingGramRecursion.lean` -/

/--
info: 'ObeliskV6.Bridges.PairingGramRecursion.eq_nil_of_length_zero' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingGramRecursion.eq_nil_of_length_zero

/--
info: ObeliskV6.Bridges.PairingGramRecursion.eq_nil_of_length_zero (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hlen : List.length p = 0) : p = []
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingGramRecursion.eq_nil_of_length_zero

/--
info: 'ObeliskV6.Bridges.PairingGramRecursion.eq_cup_of_valid_length_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingGramRecursion.eq_cup_of_valid_length_two

/--
info: ObeliskV6.Bridges.PairingGramRecursion.eq_cup_of_valid_length_two (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hlen : List.length p = 2) : p = [1, 0]
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingGramRecursion.eq_cup_of_valid_length_two

/--
info: 'ObeliskV6.Bridges.PairingGramRecursion.loops_zero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingGramRecursion.loops_zero

/--
info: ObeliskV6.Bridges.PairingGramRecursion.loops_zero : ObeliskV6.Bridges.PairingGram.loops [] [] = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingGramRecursion.loops_zero

/--
info: 'ObeliskV6.Bridges.PairingGramRecursion.loops_one' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingGramRecursion.loops_one

/--
info: ObeliskV6.Bridges.PairingGramRecursion.loops_one : ObeliskV6.Bridges.PairingGram.loops [1, 0] [1, 0] = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingGramRecursion.loops_one

/--
info: 'ObeliskV6.Bridges.PairingGramRecursion.gram_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingGramRecursion.gram_zero

/--
info: ObeliskV6.Bridges.PairingGramRecursion.gram_zero :
  ObeliskV6.Bridges.PairingOperationalJoin.pairingGram 0 [] [] =
    Obelisk.Readings.Pairing.PairingIsing.Scalar.delta ^ ObeliskV6.Bridges.PairingGram.loops [] []
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingGramRecursion.gram_zero

/--
info: 'ObeliskV6.Bridges.PairingGramRecursion.gram_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingGramRecursion.gram_one

/--
info: ObeliskV6.Bridges.PairingGramRecursion.gram_one :
  ObeliskV6.Bridges.PairingOperationalJoin.pairingGram 1 [1, 0] [1, 0] =
    Obelisk.Readings.Pairing.PairingIsing.Scalar.delta ^ ObeliskV6.Bridges.PairingGram.loops [1, 0] [1, 0]
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingGramRecursion.gram_one

/--
info: 'ObeliskV6.Bridges.PairingGramRecursion.gram_base_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingGramRecursion.gram_base_zero

/--
info: ObeliskV6.Bridges.PairingGramRecursion.gram_base_zero (p q : ObeliskV6.Bridges.PairingGram.Pairing)
  (hpLen : List.length p = 0) (hqLen : List.length q = 0) :
  ObeliskV6.Bridges.PairingOperationalJoin.pairingGram 0 p q =
    Obelisk.Readings.Pairing.PairingIsing.Scalar.delta ^ ObeliskV6.Bridges.PairingGram.loops p q
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingGramRecursion.gram_base_zero

/--
info: 'ObeliskV6.Bridges.PairingGramRecursion.gram_base_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingGramRecursion.gram_base_one

/--
info: ObeliskV6.Bridges.PairingGramRecursion.gram_base_one (p q : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hq : ObeliskV6.Bridges.PairingGram.isPairing q = true)
  (hpLen : List.length p = 2) (hqLen : List.length q = 2) :
  ObeliskV6.Bridges.PairingOperationalJoin.pairingGram 1 p q =
    Obelisk.Readings.Pairing.PairingIsing.Scalar.delta ^ ObeliskV6.Bridges.PairingGram.loops p q
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingGramRecursion.gram_base_one

/--
info: 'ObeliskV6.Bridges.PairingGramRecursion.cap_length_cells' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingGramRecursion.cap_length_cells

/--
info: ObeliskV6.Bridges.PairingGramRecursion.cap_length_cells (p : ObeliskV6.Bridges.PairingGram.Pairing) (n r : Nat)
  (hlen : List.length p = 2 * (n + 2)) : List.length (ObeliskV6.Bridges.PairingCapSurgery.cap p r) = 2 * (n + 1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingGramRecursion.cap_length_cells

/--
info: 'ObeliskV6.Bridges.PairingGramRecursion.cap_valid_nc_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingGramRecursion.cap_valid_nc_size

/--
info: ObeliskV6.Bridges.PairingGramRecursion.cap_valid_nc_size (p : ObeliskV6.Bridges.PairingGram.Pairing) (n r : Nat)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hnc : ObeliskV6.Bridges.PairingGram.nonCrossing p = true)
  (hlen : List.length p = 2 * (n + 2)) (hr : r + 1 < List.length p) :
  ObeliskV6.Bridges.PairingGram.isPairing (ObeliskV6.Bridges.PairingCapSurgery.cap p r) = true ∧
    ObeliskV6.Bridges.PairingGram.nonCrossing (ObeliskV6.Bridges.PairingCapSurgery.cap p r) = true ∧
      List.length (ObeliskV6.Bridges.PairingCapSurgery.cap p r) = 2 * (n + 1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingGramRecursion.cap_valid_nc_size

/--
info: 'ObeliskV6.Bridges.PairingGramRecursion.nc_cap_induction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingGramRecursion.nc_cap_induction

/--
info: ObeliskV6.Bridges.PairingGramRecursion.nc_cap_induction
  (F : Nat → ObeliskV6.Bridges.PairingGram.Pairing → ObeliskV6.Bridges.PairingGram.Pairing → Prop)
  (baseZero : F 0 [] []) (baseOne : F 1 [1, 0] [1, 0])
  (step :
    ∀ (n : Nat) (p q : ObeliskV6.Bridges.PairingGram.Pairing),
      ObeliskV6.Bridges.PairingGram.isPairing p = true →
        ObeliskV6.Bridges.PairingGram.isPairing q = true →
          ObeliskV6.Bridges.PairingGram.nonCrossing p = true →
            ObeliskV6.Bridges.PairingGram.nonCrossing q = true →
              List.length p = 2 * (n + 2) →
                List.length q = 2 * (n + 2) →
                  ∀ (r : Nat),
                    r + 1 < List.length p →
                      ObeliskV6.Bridges.PairingGram.partner p r = r + 1 →
                        F (n + 1) (ObeliskV6.Bridges.PairingCapSurgery.cap p r)
                            (ObeliskV6.Bridges.PairingCapSurgery.cap q r) →
                          F (n + 2) p q)
  (m : Nat) (p q : ObeliskV6.Bridges.PairingGram.Pairing) :
  ObeliskV6.Bridges.PairingGram.isPairing p = true →
    ObeliskV6.Bridges.PairingGram.isPairing q = true →
      ObeliskV6.Bridges.PairingGram.nonCrossing p = true →
        ObeliskV6.Bridges.PairingGram.nonCrossing q = true → List.length p = 2 * m → List.length q = 2 * m → F m p q
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingGramRecursion.nc_cap_induction
