import Obelisk.Readings.Pairing.PairingIsingPathMaps

/-! # Guard entries for `Obelisk.Readings.Pairing.PairingIsingPathMaps`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Pairing.PairingIsingPathMaps — `core/Obelisk/Readings/Pairing/PairingIsingPathMaps.lean` -/

/--
info: def Obelisk.Readings.Pairing.PairingIsing.PathMaps.zeroVec : {n : Nat} →
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} →
    Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b :=
fun {n : Nat} {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
    (x : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n a b) =>
  0
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.PathMaps.zeroVec

/--
info: def Obelisk.Readings.Pairing.PairingIsing.PathMaps.addVec : {n : Nat} →
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} →
    Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b →
      Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b →
        Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b :=
fun {n : Nat} {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
    (f g : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b)
    (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n a b) =>
  f p + g p
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.PathMaps.addVec

/--
info: def Obelisk.Readings.Pairing.PairingIsing.PathMaps.scaleVec : {n : Nat} →
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} →
    Obelisk.Readings.Pairing.PairingIsing.Scalar →
      Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b →
        Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b :=
fun {n : Nat} {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
    (z : Obelisk.Readings.Pairing.PairingIsing.Scalar) (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b)
    (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n a b) =>
  z * f p
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.PathMaps.scaleVec

/--
info: def Obelisk.Readings.Pairing.PairingIsing.PathMaps.cupHead : {n : Nat} →
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} →
    Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b →
      Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 2) a b :=
fun {n : Nat} {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
    (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b)
    (x : Obelisk.Readings.Pairing.PairingIsing.Charges.Path (n + 2) a b) =>
  match x with
  |
  Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons edge
      (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons edge_1 p) =>
    if h : d = a then Obelisk.Readings.Pairing.PairingIsing.Charges.cupWeight a * f (h ▸ p) else 0
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.PathMaps.cupHead

/--
info: def Obelisk.Readings.Pairing.PairingIsing.PathMaps.capHead : {n : Nat} →
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} →
    Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 2) a b →
      Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b :=
fun {n : Nat} {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
    (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 2) a b)
    (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n a b) =>
  Obelisk.Readings.Pairing.PairingIsing.Charges.capWeight a *
    Obelisk.Readings.Pairing.PairingIsing.Charges.neighborSum a
      fun (_c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge)
        (h : Obelisk.Readings.Pairing.PairingIsing.Charges.Edge a _c) =>
      f
        (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons h
          (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons ⋯ p))
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.PathMaps.capHead

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathMaps.cupHead_cons2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathMaps.cupHead_cons2

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathMaps.cupHead_cons2 {n : Nat}
  {a b c d : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a d)
  (h : Obelisk.Readings.Pairing.PairingIsing.Charges.Edge a b)
  (k : Obelisk.Readings.Pairing.PairingIsing.Charges.Edge b c)
  (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n c d) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.cupHead f
      (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons h
        (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons k p)) =
    if heq : c = a then Obelisk.Readings.Pairing.PairingIsing.Charges.cupWeight a * f (heq ▸ p) else 0
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathMaps.cupHead_cons2

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathMaps.capHead_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathMaps.capHead_apply

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathMaps.capHead_apply {n : Nat}
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 2) a b)
  (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n a b) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.capHead f p =
    Obelisk.Readings.Pairing.PairingIsing.Charges.capWeight a *
      Obelisk.Readings.Pairing.PairingIsing.Charges.neighborSum a
        fun (_c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge)
          (h : Obelisk.Readings.Pairing.PairingIsing.Charges.Edge a _c) =>
        f
          (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons h
            (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons ⋯ p))
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathMaps.capHead_apply

/--
info: def Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup : {n : Nat} →
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} →
    Fin (n + 1) →
      Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b →
        Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 2) a b :=
fun (x : Nat) (x_1 x_2 : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) (x_3 : Fin (x + 1))
    (x_4 : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec x x_1 x_2) =>
  Nat.brecOn (motive := fun (x : Nat) =>
    (x_5 x_6 : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) →
      Fin (x + 1) →
        Obelisk.Readings.Pairing.PairingIsing.Charges.Vec x x_5 x_6 →
          Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (x + 2) x_5 x_6)
    x Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup._f x_1 x_2 x_3 x_4
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup

/--
info: def Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap : {n : Nat} →
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} →
    Fin (n + 1) →
      Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 2) a b →
        Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b :=
fun (x : Nat) (x_1 x_2 : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) (x_3 : Fin (x + 1))
    (x_4 : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (x + 2) x_1 x_2) =>
  Nat.brecOn (motive := fun (x : Nat) =>
    (x_5 x_6 : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) →
      Fin (x + 1) →
        Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (x + 2) x_5 x_6 →
          Obelisk.Readings.Pairing.PairingIsing.Charges.Vec x x_5 x_6)
    x Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap._f x_1 x_2 x_3 x_4
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup_zero

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup_zero {n : Nat}
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup 0 f = Obelisk.Readings.Pairing.PairingIsing.PathMaps.cupHead f
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup_zero

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap_zero

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap_zero {n : Nat}
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 2) a b) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap 0 f = Obelisk.Readings.Pairing.PairingIsing.PathMaps.capHead f
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap_zero

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup_succ

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup_succ {n : Nat}
  {a b c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (i : Fin (n + 1))
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 1) a c)
  (h : Obelisk.Readings.Pairing.PairingIsing.Charges.Edge a b)
  (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path (n + 2) b c) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup i.succ f
      (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons h p) =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup i
      (fun (q : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n b c) =>
        f (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons h q))
      p
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup_succ

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap_succ

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap_succ {n : Nat}
  {a b c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (i : Fin (n + 1))
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 3) a c)
  (h : Obelisk.Readings.Pairing.PairingIsing.Charges.Edge a b)
  (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n b c) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap i.succ f
      (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons h p) =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap i
      (fun (q : Obelisk.Readings.Pairing.PairingIsing.Charges.Path (n + 2) b c) =>
        f (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons h q))
      p
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap_succ

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathMaps.cupHead_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathMaps.cupHead_return

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathMaps.cupHead_return {n : Nat}
  {a b c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a c)
  (h : Obelisk.Readings.Pairing.PairingIsing.Charges.Edge a b)
  (p : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n a c) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.cupHead f
      (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons h
        (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons ⋯ p)) =
    Obelisk.Readings.Pairing.PairingIsing.Charges.cupWeight a * f p
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathMaps.cupHead_return

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathMaps.cupHead_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathMaps.cupHead_add

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathMaps.cupHead_add {n : Nat}
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f g : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.cupHead (Obelisk.Readings.Pairing.PairingIsing.PathMaps.addVec f g) =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.addVec (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cupHead f)
      (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cupHead g)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathMaps.cupHead_add

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathMaps.cupHead_scale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathMaps.cupHead_scale

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathMaps.cupHead_scale {n : Nat}
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (z : Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.cupHead (Obelisk.Readings.Pairing.PairingIsing.PathMaps.scaleVec z f) =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.scaleVec z (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cupHead f)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathMaps.cupHead_scale

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathMaps.capHead_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathMaps.capHead_add

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathMaps.capHead_add {n : Nat}
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f g : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 2) a b) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.capHead (Obelisk.Readings.Pairing.PairingIsing.PathMaps.addVec f g) =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.addVec (Obelisk.Readings.Pairing.PairingIsing.PathMaps.capHead f)
      (Obelisk.Readings.Pairing.PairingIsing.PathMaps.capHead g)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathMaps.capHead_add

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathMaps.capHead_scale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathMaps.capHead_scale

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathMaps.capHead_scale {n : Nat}
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (z : Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 2) a b) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.capHead (Obelisk.Readings.Pairing.PairingIsing.PathMaps.scaleVec z f) =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.scaleVec z (Obelisk.Readings.Pairing.PairingIsing.PathMaps.capHead f)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathMaps.capHead_scale

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathMaps.capHead_cupHead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathMaps.capHead_cupHead

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathMaps.capHead_cupHead {n : Nat}
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.capHead (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cupHead f) =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.scaleVec Obelisk.Readings.Pairing.PairingIsing.Scalar.delta f
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathMaps.capHead_cupHead

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup_add

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup_add {n : Nat}
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (i : Fin (n + 1))
  (f g : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup i (Obelisk.Readings.Pairing.PairingIsing.PathMaps.addVec f g) =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.addVec (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup i f)
      (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup i g)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup_add

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup_scale

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup_scale {n : Nat}
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (i : Fin (n + 1))
  (z : Obelisk.Readings.Pairing.PairingIsing.Scalar) (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec n a b) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup i (Obelisk.Readings.Pairing.PairingIsing.PathMaps.scaleVec z f) =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.scaleVec z (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup i f)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup_scale

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap_add

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap_add {n : Nat}
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (i : Fin (n + 1))
  (f g : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 2) a b) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap i (Obelisk.Readings.Pairing.PairingIsing.PathMaps.addVec f g) =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.addVec (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap i f)
      (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap i g)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap_add

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap_scale

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap_scale {n : Nat}
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (i : Fin (n + 1))
  (z : Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (f : Obelisk.Readings.Pairing.PairingIsing.Charges.Vec (n + 2) a b) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap i (Obelisk.Readings.Pairing.PairingIsing.PathMaps.scaleVec z f) =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.scaleVec z (Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap i f)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap_scale

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup_zeroVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup_zeroVec

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup_zeroVec {n : Nat}
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (i : Fin (n + 1)) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup i Obelisk.Readings.Pairing.PairingIsing.PathMaps.zeroVec =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.zeroVec
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathMaps.cup_zeroVec

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap_zeroVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap_zeroVec

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap_zeroVec {n : Nat}
  {a b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (i : Fin (n + 1)) :
  Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap i Obelisk.Readings.Pairing.PairingIsing.PathMaps.zeroVec =
    Obelisk.Readings.Pairing.PairingIsing.PathMaps.zeroVec
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathMaps.cap_zeroVec
