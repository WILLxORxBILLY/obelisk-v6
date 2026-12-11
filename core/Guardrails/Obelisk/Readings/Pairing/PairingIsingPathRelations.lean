import Obelisk.Readings.Pairing.PairingIsingPathRelations

/-! # Guard entries for `Obelisk.Readings.Pairing.PairingIsingPathRelations`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Pairing.PairingIsingPathRelations — `core/Obelisk/Readings/Pairing/PairingIsingPathRelations.lean` -/

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathRelations.cup_zeroVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathRelations.cup_zeroVec

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathRelations.cup_zeroVec {n : Nat}
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (i : Fin (n + 1)) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup i Obelisk.Readings.Pairing.PairingIsing.PathMaps.zeroVec =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.zeroVec
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathRelations.cup_zeroVec

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathRelations.cap_zeroVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathRelations.cap_zeroVec

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathRelations.cap_zeroVec {n : Nat}
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (i : Fin (n + 1)) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap i Obelisk.Readings.Pairing.PairingIsing.PathMaps.zeroVec =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.zeroVec
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathRelations.cap_zeroVec

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathRelations.cup_neighborSum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathRelations.cup_neighborSum

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathRelations.cup_neighborSum {n : Nat}
  {a b c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (i : Fin (n + 1))
  (f :
    (d : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) →
      Obelisk.Readings.Pairing.PairingIsing.Charges.Edge a d →
        Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n b c) :
  (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup i
      fun (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n b c) =>
      Obelisk.Readings.Pairing.PairingIsing.Charges.neighborSum a
        fun (d : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge)
          (h : Obelisk.Readings.Pairing.PairingIsing.Charges.Edge a d) =>
        f d h p) =
    fun (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path (n + 2) b c) =>
    Obelisk.Readings.Pairing.PairingIsing.Charges.neighborSum a
      fun (d : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge)
        (h : Obelisk.Readings.Pairing.PairingIsing.Charges.Edge a d) =>
      Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup i (f d h) p
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathRelations.cup_neighborSum

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathRelations.cap_neighborSum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathRelations.cap_neighborSum

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathRelations.cap_neighborSum {n : Nat}
  {a b c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (i : Fin (n + 1))
  (f :
    (d : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) →
      Obelisk.Readings.Pairing.PairingIsing.Charges.Edge a d →
        Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 2) b c) :
  (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap i
      fun (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path (n + 2) b c) =>
      Obelisk.Readings.Pairing.PairingIsing.Charges.neighborSum a
        fun (d : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge)
          (h : Obelisk.Readings.Pairing.PairingIsing.Charges.Edge a d) =>
        f d h p) =
    fun (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n b c) =>
    Obelisk.Readings.Pairing.PairingIsing.Charges.neighborSum a
      fun (d : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge)
        (h : Obelisk.Readings.Pairing.PairingIsing.Charges.Edge a d) =>
      Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap i (f d h) p
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathRelations.cap_neighborSum

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathRelations.cup_cupHead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathRelations.cup_cupHead

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathRelations.cup_cupHead {n : Nat}
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (j : Fin (n + 1))
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup j.succ.succ
      (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cupHead f) =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.cupHead (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup j f)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathRelations.cup_cupHead

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathRelations.cap_cupHead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathRelations.cap_cupHead

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathRelations.cap_cupHead {n : Nat}
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (j : Fin (n + 1))
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 2) a b) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap j.succ.succ
      (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cupHead f) =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.cupHead (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap j f)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathRelations.cap_cupHead

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathRelations.capHead_cup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathRelations.capHead_cup

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathRelations.capHead_cup {n : Nat}
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (j : Fin (n + 1))
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 2) a b) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.capHead
      (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup j.succ.succ f) =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup j (Obelisk.Readings.Pairing.PairingIsing.PathMaps.capHead f)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathRelations.capHead_cup

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathRelations.capHead_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathRelations.capHead_cap

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathRelations.capHead_cap {n : Nat}
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (j : Fin (n + 1))
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 4) a b) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.capHead
      (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap j.succ.succ f) =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap j (Obelisk.Readings.Pairing.PairingIsing.PathMaps.capHead f)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathRelations.capHead_cap

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathRelations.snakeHead_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathRelations.snakeHead_right

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathRelations.snakeHead_right {n : Nat}
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 1) a b) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap (Fin.succ 0)
      (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cupHead f) =
    f
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathRelations.snakeHead_right

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathRelations.snakeHead_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathRelations.snakeHead_left

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathRelations.snakeHead_left {n : Nat}
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 1) a b) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.capHead
      (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup (Fin.succ 0) f) =
    f
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathRelations.snakeHead_left

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathRelations.bubble' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathRelations.bubble

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathRelations.bubble {n : Nat}
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (i : Fin (n + 1))
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap i (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup i f) =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.scaleVec Obelisk.Readings.Pairing.PairingIsing.Scalar.delta f
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathRelations.bubble

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathRelations.snake_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathRelations.snake_right

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathRelations.snake_right {n : Nat}
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (i : Fin (n + 1))
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 1) a b) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap i.succ
      (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup i.castSucc f) =
    f
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathRelations.snake_right

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathRelations.snake_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathRelations.snake_left

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathRelations.snake_left {n : Nat}
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (i : Fin (n + 1))
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 1) a b) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap i.castSucc
      (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup i.succ f) =
    f
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathRelations.snake_left

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathRelations.cup_cup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathRelations.cup_cup

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathRelations.cup_cup {n : Nat}
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (i j : Fin (n + 1)) (hij : i ≤ j)
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup (Fin.castAdd 2 i)
      (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup j f) =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup j.succ.succ
      (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup i f)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathRelations.cup_cup

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathRelations.cap_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathRelations.cap_cap

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathRelations.cap_cap {n : Nat}
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (i j : Fin (n + 1)) (hij : i ≤ j)
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 4) a b) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap i
      (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap j.succ.succ f) =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap j
      (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap (Fin.castAdd 2 i) f)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathRelations.cap_cap

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathRelations.cap_cup_far_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathRelations.cap_cup_far_right

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathRelations.cap_cup_far_right {n : Nat}
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (i j : Fin (n + 1)) (hij : i ≤ j)
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 2) a b) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap j.succ.succ
      (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup (Fin.castAdd 2 i) f) =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup i (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap j f)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathRelations.cap_cup_far_right

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathRelations.cap_cup_far_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathRelations.cap_cup_far_left

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathRelations.cap_cup_far_left {n : Nat}
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (i j : Fin (n + 1)) (hij : i ≤ j)
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 2) a b) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap (Fin.castAdd 2 i)
      (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup j.succ.succ f) =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup j (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap i f)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathRelations.cap_cup_far_left
