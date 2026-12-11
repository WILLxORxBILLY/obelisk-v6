import Obelisk.Readings.Pairing.PairingIsingPathCupCoordinates

/-! # Guard entries for `Obelisk.Readings.Pairing.PairingIsingPathCupCoordinates`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Pairing.PairingIsingPathCupCoordinates — `core/Obelisk/Readings/Pairing/PairingIsingPathCupCoordinates.lean` -/

/--
info: def Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.outerPath : (n : Nat) →
  (a c : Bool) →
    Obelisk.Readings.Pairing.PairingIsing.Cube n →
      Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * (n + 1))
        (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer a)
        (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer c) :=
fun (n : Nat) (a c : Bool) (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
  Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenFrom n a c
    (Obelisk.Readings.Pairing.PairingIsing.Basis.ofCube n x)
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.outerPath

/--
info: def Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.anchor : {n : Nat} →
  Bool → Obelisk.Readings.Pairing.PairingIsing.Cube n → Fin (n + 1) → Bool :=
fun {n : Nat} (a : Bool) (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) (i : Fin (n + 1)) => Fin.cases a x i
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.anchor

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.outerPath_prepend' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.outerPath_prepend

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.outerPath_prepend (n : Nat) (a b c : Bool)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.outerPath (n + 1) a c
      (Obelisk.Readings.Pairing.PairingIsing.Endpoint.prepend b x) =
    Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons ⋯
      (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons ⋯
        (Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.outerPath n b c x))
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.outerPath_prepend

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.outerPath_head' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.outerPath_head

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.outerPath_head (n : Nat) (a c : Bool)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.outerPath n a c x =
    Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons ⋯
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenTail n c
        (Obelisk.Readings.Pairing.PairingIsing.Basis.ofCube n x))
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.outerPath_head

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.cup_even_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.cup_even_zero

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.cup_even_zero (n : Nat) (a b c : Bool)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n)
  (f :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (2 * (n + 1))
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer a)
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer c)) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup 0 f
      (Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.outerPath (n + 1) a c
        (Obelisk.Readings.Pairing.PairingIsing.Endpoint.prepend b x)) =
    if b = a then
      Obelisk.Readings.Pairing.PairingIsing.Scalar.delta *
        f (Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.outerPath n a c x)
    else 0
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.cup_even_zero

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.cup_odd_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.cup_odd_zero

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.cup_odd_zero (n : Nat) (a b c : Bool)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n)
  (f :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (2 * (n + 1))
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer a)
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer c)) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup ⟨1, ⋯⟩ f
      (Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.outerPath (n + 1) a c
        (Obelisk.Readings.Pairing.PairingIsing.Endpoint.prepend b x)) =
    f (Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.outerPath n a c x)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.cup_odd_zero

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.cup_odd_insert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.cup_odd_insert

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.cup_odd_insert (n : Nat) (a c : Bool) (i : Fin (n + 1))
  (b : Bool) (x : Obelisk.Readings.Pairing.PairingIsing.Cube n)
  (f :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (2 * (n + 1))
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer a)
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer c)) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup ⟨2 * (↑i : Nat) + 1, ⋯⟩ f
      (Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.outerPath (n + 1) a c
        (Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert i b x)) =
    f (Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.outerPath n a c x)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.cup_odd_insert

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.cup_even_insert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.cup_even_insert

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.cup_even_insert (n : Nat) (a c : Bool) (i : Fin (n + 1))
  (b : Bool) (x : Obelisk.Readings.Pairing.PairingIsing.Cube n)
  (f :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (2 * (n + 1))
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer a)
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer c)) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup ⟨2 * (↑i : Nat), ⋯⟩ f
      (Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.outerPath (n + 1) a c
        (Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert i b x)) =
    if b = Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.anchor a x i then
      Obelisk.Readings.Pairing.PairingIsing.Scalar.delta *
        f (Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.outerPath n a c x)
    else 0
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.cup_even_insert

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.cup_last_insert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.cup_last_insert

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.cup_last_insert (n : Nat) (a b c : Bool)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n)
  (f :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (2 * (n + 1))
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer a)
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer c)) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup ⟨2 * (n + 1), ⋯⟩ f
      (Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.outerPath (n + 1) a c
        (Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert ⟨n, ⋯⟩ b x)) =
    if b = c then
      Obelisk.Readings.Pairing.PairingIsing.Scalar.delta *
        f (Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.outerPath n a c x)
    else 0
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCupCoordinates.cup_last_insert
