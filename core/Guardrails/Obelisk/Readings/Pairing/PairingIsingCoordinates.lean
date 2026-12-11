import Obelisk.Readings.Pairing.PairingIsingCoordinates

/-! # Guard entries for `Obelisk.Readings.Pairing.PairingIsingCoordinates`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Pairing.PairingIsingCoordinates — `core/Obelisk/Readings/Pairing/PairingIsingCoordinates.lean` -/

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert : {n : Nat} →
  Fin (n + 1) →
    Bool → Obelisk.Readings.Pairing.PairingIsing.Cube n → Obelisk.Readings.Pairing.PairingIsing.Cube (n + 1) :=
fun {n : Nat} (i : Fin (n + 1)) (b : Bool) (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) (j : Fin (n + 1)) =>
  if hlt : (↑j : Nat) < (↑i : Nat) then x ⟨(↑j : Nat), ⋯⟩
  else if heq : (↑j : Nat) = (↑i : Nat) then b else x ⟨(↑j : Nat) - 1, ⋯⟩
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Coordinates.read : {n : Nat} →
  Fin (n + 1) → Obelisk.Readings.Pairing.PairingIsing.Cube (n + 1) → Bool :=
fun {n : Nat} (i : Fin (n + 1)) (y : Obelisk.Readings.Pairing.PairingIsing.Cube (n + 1)) => y i
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Coordinates.read

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Coordinates.remove : {n : Nat} →
  Fin (n + 1) → Obelisk.Readings.Pairing.PairingIsing.Cube (n + 1) → Obelisk.Readings.Pairing.PairingIsing.Cube n :=
fun {n : Nat} (i : Fin (n + 1)) (y : Obelisk.Readings.Pairing.PairingIsing.Cube (n + 1)) (j : Fin n) =>
  if hlt : (↑j : Nat) < (↑i : Nat) then y ⟨(↑j : Nat), ⋯⟩ else y ⟨(↑j : Nat) + 1, ⋯⟩
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Coordinates.remove

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert_apply' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert_apply

/--
info: Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert_apply {n : Nat} (i : Fin (n + 1)) (b : Bool)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) (j : Fin (n + 1)) :
  Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert i b x j =
    if hlt : (↑j : Nat) < (↑i : Nat) then x ⟨(↑j : Nat), ⋯⟩
    else if heq : (↑j : Nat) = (↑i : Nat) then b else x ⟨(↑j : Nat) - 1, ⋯⟩
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert_apply

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert_before' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert_before

/--
info: Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert_before {n : Nat} (i : Fin (n + 1)) (b : Bool)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) (j : Fin (n + 1)) (h : (↑j : Nat) < (↑i : Nat)) :
  Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert i b x j = x ⟨(↑j : Nat), ⋯⟩
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert_before

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert_at' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert_at

/--
info: Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert_at {n : Nat} (i : Fin (n + 1)) (b : Bool)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert i b x i = b
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert_at

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert_after' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert_after

/--
info: Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert_after {n : Nat} (i : Fin (n + 1)) (b : Bool)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) (j : Fin (n + 1)) (h : (↑i : Nat) < (↑j : Nat)) :
  Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert i b x j = x ⟨(↑j : Nat) - 1, ⋯⟩
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert_after

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Coordinates.read_insert' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Coordinates.read_insert

/--
info: Obelisk.Readings.Pairing.PairingIsing.Coordinates.read_insert {n : Nat} (i : Fin (n + 1)) (b : Bool)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  Obelisk.Readings.Pairing.PairingIsing.Coordinates.read i
      (Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert i b x) =
    b
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Coordinates.read_insert

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Coordinates.remove_insert' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Coordinates.remove_insert

/--
info: Obelisk.Readings.Pairing.PairingIsing.Coordinates.remove_insert {n : Nat} (i : Fin (n + 1)) (b : Bool)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  Obelisk.Readings.Pairing.PairingIsing.Coordinates.remove i
      (Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert i b x) =
    x
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Coordinates.remove_insert

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert_read_remove' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert_read_remove

/--
info: Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert_read_remove {n : Nat} (i : Fin (n + 1))
  (y : Obelisk.Readings.Pairing.PairingIsing.Cube (n + 1)) :
  Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert i
      (Obelisk.Readings.Pairing.PairingIsing.Coordinates.read i y)
      (Obelisk.Readings.Pairing.PairingIsing.Coordinates.remove i y) =
    y
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert_read_remove

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Coordinates.prepend_apply' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Coordinates.prepend_apply

/--
info: Obelisk.Readings.Pairing.PairingIsing.Coordinates.prepend_apply {n : Nat} (b : Bool)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) (j : Fin (n + 1)) :
  Obelisk.Readings.Pairing.PairingIsing.Endpoint.prepend b x j =
    if hz : (↑j : Nat) = 0 then b else x ⟨(↑j : Nat) - 1, ⋯⟩
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Coordinates.prepend_apply

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert_zero

/--
info: Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert_zero {n : Nat} (b : Bool)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert 0 b x =
    Obelisk.Readings.Pairing.PairingIsing.Endpoint.prepend b x
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert_zero

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert_succ_prepend' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert_succ_prepend

/--
info: Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert_succ_prepend {n : Nat} (i : Fin (n + 1)) (b a : Bool)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert i.succ b
      (Obelisk.Readings.Pairing.PairingIsing.Endpoint.prepend a x) =
    Obelisk.Readings.Pairing.PairingIsing.Endpoint.prepend a
      (Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert i b x)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert_succ_prepend

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Coordinates.cubeSum_insert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Coordinates.cubeSum_insert

/--
info: Obelisk.Readings.Pairing.PairingIsing.Coordinates.cubeSum_insert {n : Nat} (i : Fin (n + 1))
  (f : Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState (n + 1)) :
  Obelisk.Readings.Pairing.PairingIsing.Endpoint.cubeSum (n + 1) f =
    (Obelisk.Readings.Pairing.PairingIsing.Endpoint.cubeSum n fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
        f (Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert i false x)) +
      Obelisk.Readings.Pairing.PairingIsing.Endpoint.cubeSum n fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
        f (Obelisk.Readings.Pairing.PairingIsing.Coordinates.insert i true x)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Coordinates.cubeSum_insert
