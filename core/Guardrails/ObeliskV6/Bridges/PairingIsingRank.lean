import ObeliskV6.Bridges.PairingIsingRank

/-! # Guard entries for `ObeliskV6.Bridges.PairingIsingRank`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingIsingRank — `core/ObeliskV6/Bridges/PairingIsingRank.lean` -/

/--
info: def ObeliskV6.Bridges.PairingIsingRank.intervalMatching : (n : Nat) →
  Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → ObeliskV6.Bridges.PairingIsingLinear.Matching n :=
fun (n : Nat) (s : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) =>
  { raw := ObeliskV6.Bridges.PairingIntervalLists.intervalPairing n s, valid := ⋯, nc := ⋯, size := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingRank.intervalMatching

/--
info: 'ObeliskV6.Bridges.PairingIsingRank.intervalMatching_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingRank.intervalMatching_injective

/--
info: ObeliskV6.Bridges.PairingIsingRank.intervalMatching_injective (n : Nat) :
  Function.Injective (ObeliskV6.Bridges.PairingIsingRank.intervalMatching n)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingRank.intervalMatching_injective

/--
info: 'ObeliskV6.Bridges.PairingIsingRank.intervalMatching_state' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingRank.intervalMatching_state

/--
info: ObeliskV6.Bridges.PairingIsingRank.intervalMatching_state (n : Nat)
  (s : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) :
  ObeliskV6.Bridges.PairingIsingLinear.state n (ObeliskV6.Bridges.PairingIsingRank.intervalMatching n s) =
    Obelisk.Readings.Pairing.PairingIsing.Duality.basisVector n s
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingRank.intervalMatching_state

/--
info: def ObeliskV6.Bridges.PairingIsingRank.intervalCombination : (n : Nat) →
  (Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → Obelisk.Readings.Pairing.PairingIsing.Scalar) →
    ObeliskV6.Bridges.PairingIsingLinear.FormalSum n :=
fun (n : Nat)
    (a : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → Obelisk.Readings.Pairing.PairingIsing.Scalar) =>
  List.map
    (fun (s : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) =>
      (a s, ObeliskV6.Bridges.PairingIsingRank.intervalMatching n s))
    (Obelisk.Readings.Pairing.PairingIsing.Basis.words n)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingRank.intervalCombination

/--
info: 'ObeliskV6.Bridges.PairingIsingRank.realize_intervalCombination' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingRank.realize_intervalCombination

/--
info: ObeliskV6.Bridges.PairingIsingRank.realize_intervalCombination (n : Nat)
  (a : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → Obelisk.Readings.Pairing.PairingIsing.Scalar) :
  ObeliskV6.Bridges.PairingIsingLinear.realize n (ObeliskV6.Bridges.PairingIsingRank.intervalCombination n a) =
    Obelisk.Readings.Pairing.PairingIsing.Basis.synthCube n a
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingRank.realize_intervalCombination

/--
info: def ObeliskV6.Bridges.PairingIsingRank.coefficients : (n : Nat) →
  (Obelisk.Readings.Pairing.PairingIsing.Cube n → Obelisk.Readings.Pairing.PairingIsing.Scalar) →
    Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → Obelisk.Readings.Pairing.PairingIsing.Scalar :=
fun (n : Nat) (f : Obelisk.Readings.Pairing.PairingIsing.Cube n → Obelisk.Readings.Pairing.PairingIsing.Scalar) =>
  Obelisk.Readings.Pairing.PairingIsing.Basis.analyse n
    fun (w : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) =>
    f (Obelisk.Readings.Pairing.PairingIsing.Basis.toCube n w)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingRank.coefficients

/--
info: 'ObeliskV6.Bridges.PairingIsingRank.realize_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingRank.realize_coefficients

/--
info: ObeliskV6.Bridges.PairingIsingRank.realize_coefficients (n : Nat)
  (f : Obelisk.Readings.Pairing.PairingIsing.Cube n → Obelisk.Readings.Pairing.PairingIsing.Scalar) :
  ObeliskV6.Bridges.PairingIsingLinear.realize n
      (ObeliskV6.Bridges.PairingIsingRank.intervalCombination n (ObeliskV6.Bridges.PairingIsingRank.coefficients n f)) =
    f
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingRank.realize_coefficients

/--
info: 'ObeliskV6.Bridges.PairingIsingRank.interval_coefficients_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingRank.interval_coefficients_unique

/--
info: ObeliskV6.Bridges.PairingIsingRank.interval_coefficients_unique (n : Nat)
  (a b : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (h :
    ObeliskV6.Bridges.PairingIsingLinear.realize n (ObeliskV6.Bridges.PairingIsingRank.intervalCombination n a) =
      ObeliskV6.Bridges.PairingIsingLinear.realize n (ObeliskV6.Bridges.PairingIsingRank.intervalCombination n b)) :
  a = b
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingRank.interval_coefficients_unique

/--
info: def ObeliskV6.Bridges.PairingIsingRank.GramEquivalent : (n : Nat) →
  ObeliskV6.Bridges.PairingIsingLinear.FormalSum n → ObeliskV6.Bridges.PairingIsingLinear.FormalSum n → Prop :=
fun (n : Nat) (c d : ObeliskV6.Bridges.PairingIsingLinear.FormalSum n) =>
  ∀ (q : ObeliskV6.Bridges.PairingIsingLinear.Matching n),
    ObeliskV6.Bridges.PairingIsingLinear.loopEval n c q = ObeliskV6.Bridges.PairingIsingLinear.loopEval n d q
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingRank.GramEquivalent

/--
info: 'ObeliskV6.Bridges.PairingIsingRank.gramEquivalent_iff_realize_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingRank.gramEquivalent_iff_realize_eq

/--
info: ObeliskV6.Bridges.PairingIsingRank.gramEquivalent_iff_realize_eq (n : Nat)
  (c d : ObeliskV6.Bridges.PairingIsingLinear.FormalSum n) :
  ObeliskV6.Bridges.PairingIsingRank.GramEquivalent n c d ↔
    ObeliskV6.Bridges.PairingIsingLinear.realize n c = ObeliskV6.Bridges.PairingIsingLinear.realize n d
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingRank.gramEquivalent_iff_realize_eq

/--
info: def ObeliskV6.Bridges.PairingIsingRank.Radical : (n : Nat) → ObeliskV6.Bridges.PairingIsingLinear.FormalSum n → Prop :=
fun (n : Nat) (c : ObeliskV6.Bridges.PairingIsingLinear.FormalSum n) =>
  ∀ (q : ObeliskV6.Bridges.PairingIsingLinear.Matching n), ObeliskV6.Bridges.PairingIsingLinear.loopEval n c q = 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingRank.Radical

/--
info: 'ObeliskV6.Bridges.PairingIsingRank.radical_iff_realize_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingRank.radical_iff_realize_zero

/--
info: ObeliskV6.Bridges.PairingIsingRank.radical_iff_realize_zero (n : Nat)
  (c : ObeliskV6.Bridges.PairingIsingLinear.FormalSum n) :
  ObeliskV6.Bridges.PairingIsingRank.Radical n c ↔
    ObeliskV6.Bridges.PairingIsingLinear.realize n c = fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) => 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingRank.radical_iff_realize_zero

/--
info: 'ObeliskV6.Bridges.PairingIsingRank.radical_iff_all_loopGram_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingRank.radical_iff_all_loopGram_zero

/--
info: ObeliskV6.Bridges.PairingIsingRank.radical_iff_all_loopGram_zero (n : Nat)
  (c : ObeliskV6.Bridges.PairingIsingLinear.FormalSum n) :
  ObeliskV6.Bridges.PairingIsingRank.Radical n c ↔
    ∀ (d : ObeliskV6.Bridges.PairingIsingLinear.FormalSum n), ObeliskV6.Bridges.PairingIsingLinear.loopGram n c d = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingRank.radical_iff_all_loopGram_zero

/--
info: 'ObeliskV6.Bridges.PairingIsingRank.gramEquivalent_iff_difference_radical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingRank.gramEquivalent_iff_difference_radical

/--
info: ObeliskV6.Bridges.PairingIsingRank.gramEquivalent_iff_difference_radical (n : Nat)
  (c d : ObeliskV6.Bridges.PairingIsingLinear.FormalSum n) :
  ObeliskV6.Bridges.PairingIsingRank.GramEquivalent n c d ↔
    ObeliskV6.Bridges.PairingIsingRank.Radical n (c ++ ObeliskV6.Bridges.PairingIsingLinear.scale n (-1) d)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingRank.gramEquivalent_iff_difference_radical

/--
info: 'ObeliskV6.Bridges.PairingIsingRank.unique_interval_loop_expansion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingRank.unique_interval_loop_expansion

/--
info: ObeliskV6.Bridges.PairingIsingRank.unique_interval_loop_expansion (n : Nat)
  (c : ObeliskV6.Bridges.PairingIsingLinear.FormalSum n) :
  ObeliskV6.Bridges.PairingIsingRank.GramEquivalent n c
      (ObeliskV6.Bridges.PairingIsingRank.intervalCombination n
        (ObeliskV6.Bridges.PairingIsingRank.coefficients n (ObeliskV6.Bridges.PairingIsingLinear.realize n c))) ∧
    ∀ (a : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → Obelisk.Readings.Pairing.PairingIsing.Scalar),
      ObeliskV6.Bridges.PairingIsingRank.GramEquivalent n c
          (ObeliskV6.Bridges.PairingIsingRank.intervalCombination n a) →
        a = ObeliskV6.Bridges.PairingIsingRank.coefficients n (ObeliskV6.Bridges.PairingIsingLinear.realize n c)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingRank.unique_interval_loop_expansion

/--
info: 'ObeliskV6.Bridges.PairingIsingRank.exact_loop_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingRank.exact_loop_rank

/--
info: ObeliskV6.Bridges.PairingIsingRank.exact_loop_rank (n : Nat) :
  (Obelisk.Readings.Pairing.PairingIsing.Basis.words n).Nodup ∧
    (∀ (w : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n),
        w ∈ Obelisk.Readings.Pairing.PairingIsing.Basis.words n) ∧
      (Obelisk.Readings.Pairing.PairingIsing.Basis.words n).length = 2 ^ n ∧
        Function.Injective (ObeliskV6.Bridges.PairingIsingRank.intervalMatching n) ∧
          ∀ (c : ObeliskV6.Bridges.PairingIsingLinear.FormalSum n),
            ∃ (a :
              Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → Obelisk.Readings.Pairing.PairingIsing.Scalar),
              ObeliskV6.Bridges.PairingIsingRank.GramEquivalent n c
                  (ObeliskV6.Bridges.PairingIsingRank.intervalCombination n a) ∧
                ∀
                  (b :
                    Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n →
                      Obelisk.Readings.Pairing.PairingIsing.Scalar),
                  ObeliskV6.Bridges.PairingIsingRank.GramEquivalent n c
                      (ObeliskV6.Bridges.PairingIsingRank.intervalCombination n b) →
                    b = a
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingRank.exact_loop_rank

/--
info: def ObeliskV6.Bridges.PairingIsingRank.gramSetoid : (n : Nat) →
  Setoid (ObeliskV6.Bridges.PairingIsingLinear.FormalSum n) :=
fun (n : Nat) => { r := ObeliskV6.Bridges.PairingIsingRank.GramEquivalent n, iseqv := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingRank.gramSetoid

/--
info: @[reducible] def ObeliskV6.Bridges.PairingIsingRank.GramQuotient : Nat → Type :=
fun (n : Nat) => Quotient (ObeliskV6.Bridges.PairingIsingRank.gramSetoid n)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingRank.GramQuotient

/--
info: def ObeliskV6.Bridges.PairingIsingRank.quotientToCoordinates : (n : Nat) →
  ObeliskV6.Bridges.PairingIsingRank.GramQuotient n →
    Obelisk.Readings.Pairing.PairingIsing.Cube n → Obelisk.Readings.Pairing.PairingIsing.Scalar :=
fun (n : Nat) => Quotient.lift (ObeliskV6.Bridges.PairingIsingLinear.realize n) ⋯
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingRank.quotientToCoordinates

/--
info: def ObeliskV6.Bridges.PairingIsingRank.coordinatesToQuotient : (n : Nat) →
  (Obelisk.Readings.Pairing.PairingIsing.Cube n → Obelisk.Readings.Pairing.PairingIsing.Scalar) →
    ObeliskV6.Bridges.PairingIsingRank.GramQuotient n :=
fun (n : Nat) (f : Obelisk.Readings.Pairing.PairingIsing.Cube n → Obelisk.Readings.Pairing.PairingIsing.Scalar) =>
  Quotient.mk (ObeliskV6.Bridges.PairingIsingRank.gramSetoid n)
    (ObeliskV6.Bridges.PairingIsingRank.intervalCombination n (ObeliskV6.Bridges.PairingIsingRank.coefficients n f))
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingRank.coordinatesToQuotient

/--
info: 'ObeliskV6.Bridges.PairingIsingRank.quotientToCoordinates_mk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingRank.quotientToCoordinates_mk

/--
info: ObeliskV6.Bridges.PairingIsingRank.quotientToCoordinates_mk (n : Nat)
  (c : ObeliskV6.Bridges.PairingIsingLinear.FormalSum n) :
  ObeliskV6.Bridges.PairingIsingRank.quotientToCoordinates n
      (Quotient.mk (ObeliskV6.Bridges.PairingIsingRank.gramSetoid n) c) =
    ObeliskV6.Bridges.PairingIsingLinear.realize n c
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingRank.quotientToCoordinates_mk

/--
info: 'ObeliskV6.Bridges.PairingIsingRank.coordinates_round_trip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingRank.coordinates_round_trip

/--
info: ObeliskV6.Bridges.PairingIsingRank.coordinates_round_trip (n : Nat)
  (f : Obelisk.Readings.Pairing.PairingIsing.Cube n → Obelisk.Readings.Pairing.PairingIsing.Scalar) :
  ObeliskV6.Bridges.PairingIsingRank.quotientToCoordinates n
      (ObeliskV6.Bridges.PairingIsingRank.coordinatesToQuotient n f) =
    f
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingRank.coordinates_round_trip

/--
info: 'ObeliskV6.Bridges.PairingIsingRank.quotient_round_trip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingRank.quotient_round_trip

/--
info: ObeliskV6.Bridges.PairingIsingRank.quotient_round_trip (n : Nat)
  (q : ObeliskV6.Bridges.PairingIsingRank.GramQuotient n) :
  ObeliskV6.Bridges.PairingIsingRank.coordinatesToQuotient n
      (ObeliskV6.Bridges.PairingIsingRank.quotientToCoordinates n q) =
    q
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingRank.quotient_round_trip

/--
info: 'ObeliskV6.Bridges.PairingIsingRank.quotient_coordinates_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingRank.quotient_coordinates_injective

/--
info: ObeliskV6.Bridges.PairingIsingRank.quotient_coordinates_injective (n : Nat) :
  Function.Injective (ObeliskV6.Bridges.PairingIsingRank.quotientToCoordinates n)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingRank.quotient_coordinates_injective

/--
info: 'ObeliskV6.Bridges.PairingIsingRank.quotient_coordinates_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingRank.quotient_coordinates_surjective

/--
info: ObeliskV6.Bridges.PairingIsingRank.quotient_coordinates_surjective (n : Nat) :
  Function.Surjective (ObeliskV6.Bridges.PairingIsingRank.quotientToCoordinates n)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingRank.quotient_coordinates_surjective

/--
info: def ObeliskV6.Bridges.PairingIsingRank.quotientAdd : (n : Nat) →
  ObeliskV6.Bridges.PairingIsingRank.GramQuotient n →
    ObeliskV6.Bridges.PairingIsingRank.GramQuotient n → ObeliskV6.Bridges.PairingIsingRank.GramQuotient n :=
fun (n : Nat) (q r : ObeliskV6.Bridges.PairingIsingRank.GramQuotient n) =>
  ObeliskV6.Bridges.PairingIsingRank.coordinatesToQuotient n fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
    ObeliskV6.Bridges.PairingIsingRank.quotientToCoordinates n q x +
      ObeliskV6.Bridges.PairingIsingRank.quotientToCoordinates n r x
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingRank.quotientAdd

/--
info: def ObeliskV6.Bridges.PairingIsingRank.quotientScale : (n : Nat) →
  Obelisk.Readings.Pairing.PairingIsing.Scalar →
    ObeliskV6.Bridges.PairingIsingRank.GramQuotient n → ObeliskV6.Bridges.PairingIsingRank.GramQuotient n :=
fun (n : Nat) (a : Obelisk.Readings.Pairing.PairingIsing.Scalar)
    (q : ObeliskV6.Bridges.PairingIsingRank.GramQuotient n) =>
  ObeliskV6.Bridges.PairingIsingRank.coordinatesToQuotient n fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
    a * ObeliskV6.Bridges.PairingIsingRank.quotientToCoordinates n q x
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingRank.quotientScale

/--
info: 'ObeliskV6.Bridges.PairingIsingRank.quotientToCoordinates_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingRank.quotientToCoordinates_add

/--
info: ObeliskV6.Bridges.PairingIsingRank.quotientToCoordinates_add (n : Nat)
  (q r : ObeliskV6.Bridges.PairingIsingRank.GramQuotient n) :
  ObeliskV6.Bridges.PairingIsingRank.quotientToCoordinates n (ObeliskV6.Bridges.PairingIsingRank.quotientAdd n q r) =
    fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
    ObeliskV6.Bridges.PairingIsingRank.quotientToCoordinates n q x +
      ObeliskV6.Bridges.PairingIsingRank.quotientToCoordinates n r x
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingRank.quotientToCoordinates_add

/--
info: 'ObeliskV6.Bridges.PairingIsingRank.quotientToCoordinates_scale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingRank.quotientToCoordinates_scale

/--
info: ObeliskV6.Bridges.PairingIsingRank.quotientToCoordinates_scale (n : Nat)
  (a : Obelisk.Readings.Pairing.PairingIsing.Scalar) (q : ObeliskV6.Bridges.PairingIsingRank.GramQuotient n) :
  ObeliskV6.Bridges.PairingIsingRank.quotientToCoordinates n (ObeliskV6.Bridges.PairingIsingRank.quotientScale n a q) =
    fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
    a * ObeliskV6.Bridges.PairingIsingRank.quotientToCoordinates n q x
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingRank.quotientToCoordinates_scale

/--
info: 'ObeliskV6.Bridges.PairingIsingRank.quotientAdd_mk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingRank.quotientAdd_mk

/--
info: ObeliskV6.Bridges.PairingIsingRank.quotientAdd_mk (n : Nat) (c d : ObeliskV6.Bridges.PairingIsingLinear.FormalSum n) :
  ObeliskV6.Bridges.PairingIsingRank.quotientAdd n (Quotient.mk (ObeliskV6.Bridges.PairingIsingRank.gramSetoid n) c)
      (Quotient.mk (ObeliskV6.Bridges.PairingIsingRank.gramSetoid n) d) =
    Quotient.mk (ObeliskV6.Bridges.PairingIsingRank.gramSetoid n) (c ++ d)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingRank.quotientAdd_mk

/--
info: 'ObeliskV6.Bridges.PairingIsingRank.quotientScale_mk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingRank.quotientScale_mk

/--
info: ObeliskV6.Bridges.PairingIsingRank.quotientScale_mk (n : Nat) (a : Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (c : ObeliskV6.Bridges.PairingIsingLinear.FormalSum n) :
  ObeliskV6.Bridges.PairingIsingRank.quotientScale n a
      (Quotient.mk (ObeliskV6.Bridges.PairingIsingRank.gramSetoid n) c) =
    Quotient.mk (ObeliskV6.Bridges.PairingIsingRank.gramSetoid n) (ObeliskV6.Bridges.PairingIsingLinear.scale n a c)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingRank.quotientScale_mk

/--
info: def ObeliskV6.Bridges.PairingIsingRank.quotientForm : (n : Nat) →
  ObeliskV6.Bridges.PairingIsingRank.GramQuotient n →
    ObeliskV6.Bridges.PairingIsingRank.GramQuotient n → Obelisk.Readings.Pairing.PairingIsing.Scalar :=
fun (n : Nat) (q r : ObeliskV6.Bridges.PairingIsingRank.GramQuotient n) =>
  Obelisk.Readings.Pairing.PairingIsing.Duality.form n (ObeliskV6.Bridges.PairingIsingRank.quotientToCoordinates n q)
    (ObeliskV6.Bridges.PairingIsingRank.quotientToCoordinates n r)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingRank.quotientForm

/--
info: 'ObeliskV6.Bridges.PairingIsingRank.quotientForm_mk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingRank.quotientForm_mk

/--
info: ObeliskV6.Bridges.PairingIsingRank.quotientForm_mk (n : Nat) (c d : ObeliskV6.Bridges.PairingIsingLinear.FormalSum n) :
  ObeliskV6.Bridges.PairingIsingRank.quotientForm n (Quotient.mk (ObeliskV6.Bridges.PairingIsingRank.gramSetoid n) c)
      (Quotient.mk (ObeliskV6.Bridges.PairingIsingRank.gramSetoid n) d) =
    ObeliskV6.Bridges.PairingIsingLinear.loopGram n c d
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingRank.quotientForm_mk

/--
info: 'ObeliskV6.Bridges.PairingIsingRank.quotientForm_nondegenerate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingRank.quotientForm_nondegenerate

/--
info: ObeliskV6.Bridges.PairingIsingRank.quotientForm_nondegenerate (n : Nat)
  (q : ObeliskV6.Bridges.PairingIsingRank.GramQuotient n)
  (h :
    ∀ (r : ObeliskV6.Bridges.PairingIsingRank.GramQuotient n),
      ObeliskV6.Bridges.PairingIsingRank.quotientForm n q r = 0) :
  q = Quotient.mk (ObeliskV6.Bridges.PairingIsingRank.gramSetoid n) []
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingRank.quotientForm_nondegenerate
