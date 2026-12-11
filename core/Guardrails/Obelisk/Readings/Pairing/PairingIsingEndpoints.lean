import Obelisk.Readings.Pairing.PairingIsingEndpoints

/-! # Guard entries for `Obelisk.Readings.Pairing.PairingIsingEndpoints`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Pairing.PairingIsingEndpoints — `core/Obelisk/Readings/Pairing/PairingIsingEndpoints.lean` -/

/--
info: @[reducible] def Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState : Nat → Type :=
fun (n : Nat) => Obelisk.Readings.Pairing.PairingIsing.Cube n → Obelisk.Readings.Pairing.PairingIsing.Scalar
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Endpoint.scale : {n : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Scalar →
    Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState n → Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState n :=
fun {n : Nat} (a : Obelisk.Readings.Pairing.PairingIsing.Scalar)
    (f : Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState n) (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
  a * f x
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Endpoint.scale

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Endpoint.prepend : {n : Nat} →
  Bool → Obelisk.Readings.Pairing.PairingIsing.Cube n → Obelisk.Readings.Pairing.PairingIsing.Cube (n + 1) :=
fun {n : Nat} (b : Bool) (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) (i : Fin (n + 1)) => Fin.cases b x i
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Endpoint.prepend

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Endpoint.head : {n : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Cube (n + 1) → Bool :=
fun {n : Nat} (y : Obelisk.Readings.Pairing.PairingIsing.Cube (n + 1)) => y 0
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Endpoint.head

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Endpoint.tail : {n : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Cube (n + 1) → Obelisk.Readings.Pairing.PairingIsing.Cube n :=
fun {n : Nat} (y : Obelisk.Readings.Pairing.PairingIsing.Cube (n + 1)) (j : Fin n) => y j.succ
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Endpoint.tail

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Endpoint.head_prepend' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Endpoint.head_prepend

/--
info: Obelisk.Readings.Pairing.PairingIsing.Endpoint.head_prepend {n : Nat} (b : Bool)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  Obelisk.Readings.Pairing.PairingIsing.Endpoint.head (Obelisk.Readings.Pairing.PairingIsing.Endpoint.prepend b x) = b
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Endpoint.head_prepend

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Endpoint.tail_prepend' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Endpoint.tail_prepend

/--
info: Obelisk.Readings.Pairing.PairingIsing.Endpoint.tail_prepend {n : Nat} (b : Bool)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  Obelisk.Readings.Pairing.PairingIsing.Endpoint.tail (Obelisk.Readings.Pairing.PairingIsing.Endpoint.prepend b x) = x
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Endpoint.tail_prepend

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Endpoint.prepend_head_tail' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Endpoint.prepend_head_tail

/--
info: Obelisk.Readings.Pairing.PairingIsing.Endpoint.prepend_head_tail {n : Nat}
  (y : Obelisk.Readings.Pairing.PairingIsing.Cube (n + 1)) :
  Obelisk.Readings.Pairing.PairingIsing.Endpoint.prepend (Obelisk.Readings.Pairing.PairingIsing.Endpoint.head y)
      (Obelisk.Readings.Pairing.PairingIsing.Endpoint.tail y) =
    y
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Endpoint.prepend_head_tail

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Endpoint.switchHead : {n : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Cube (n + 1) → Obelisk.Readings.Pairing.PairingIsing.Cube (n + 1) :=
fun {n : Nat} (y : Obelisk.Readings.Pairing.PairingIsing.Cube (n + 1)) =>
  Obelisk.Readings.Pairing.PairingIsing.Endpoint.prepend (!Obelisk.Readings.Pairing.PairingIsing.Endpoint.head y)
    (Obelisk.Readings.Pairing.PairingIsing.Endpoint.tail y)
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Endpoint.switchHead

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Endpoint.switchHead_switchHead' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Endpoint.switchHead_switchHead

/--
info: Obelisk.Readings.Pairing.PairingIsing.Endpoint.switchHead_switchHead {n : Nat}
  (y : Obelisk.Readings.Pairing.PairingIsing.Cube (n + 1)) :
  Obelisk.Readings.Pairing.PairingIsing.Endpoint.switchHead
      (Obelisk.Readings.Pairing.PairingIsing.Endpoint.switchHead y) =
    y
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Endpoint.switchHead_switchHead

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCup : {n : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState n →
    Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState (n + 1) :=
fun {n : Nat} (f : Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState n)
    (y : Obelisk.Readings.Pairing.PairingIsing.Cube (n + 1)) =>
  match Obelisk.Readings.Pairing.PairingIsing.Endpoint.head y with
  | false =>
    Obelisk.Readings.Pairing.PairingIsing.Scalar.delta * f (Obelisk.Readings.Pairing.PairingIsing.Endpoint.tail y)
  | true => 0
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCup

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCap : {n : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState (n + 1) →
    Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState n :=
fun {n : Nat} (g : Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState (n + 1))
    (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
  g (Obelisk.Readings.Pairing.PairingIsing.Endpoint.prepend false x)
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCap

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCup : {n : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState n →
    Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState (n + 1) :=
fun {n : Nat} (f : Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState n)
    (y : Obelisk.Readings.Pairing.PairingIsing.Cube (n + 1)) =>
  f (Obelisk.Readings.Pairing.PairingIsing.Endpoint.tail y)
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCup

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCap : {n : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState (n + 1) →
    Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState n :=
fun {n : Nat} (g : Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState (n + 1))
    (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
  Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta *
    (g (Obelisk.Readings.Pairing.PairingIsing.Endpoint.prepend false x) +
      g (Obelisk.Readings.Pairing.PairingIsing.Endpoint.prepend true x))
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCap

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCup_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCup_smul

/--
info: Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCup_smul {n : Nat} (a : Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (f : Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState n) :
  Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCup (Obelisk.Readings.Pairing.PairingIsing.Endpoint.scale a f) =
    Obelisk.Readings.Pairing.PairingIsing.Endpoint.scale a (Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCup f)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCup_smul

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCup_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCup_smul

/--
info: Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCup_smul {n : Nat} (a : Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (f : Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState n) :
  Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCup (Obelisk.Readings.Pairing.PairingIsing.Endpoint.scale a f) =
    Obelisk.Readings.Pairing.PairingIsing.Endpoint.scale a (Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCup f)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCup_smul

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCap_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCap_smul

/--
info: Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCap_smul {n : Nat} (a : Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (g : Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState (n + 1)) :
  Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCap (Obelisk.Readings.Pairing.PairingIsing.Endpoint.scale a g) =
    Obelisk.Readings.Pairing.PairingIsing.Endpoint.scale a (Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCap g)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCap_smul

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCap_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCap_smul

/--
info: Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCap_smul {n : Nat} (a : Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (g : Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState (n + 1)) :
  Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCap (Obelisk.Readings.Pairing.PairingIsing.Endpoint.scale a g) =
    Obelisk.Readings.Pairing.PairingIsing.Endpoint.scale a (Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCap g)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCap_smul

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Endpoint.even_bubble' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Endpoint.even_bubble

/--
info: Obelisk.Readings.Pairing.PairingIsing.Endpoint.even_bubble {n : Nat}
  (f : Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState n) :
  Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCap (Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCup f) =
    Obelisk.Readings.Pairing.PairingIsing.Endpoint.scale Obelisk.Readings.Pairing.PairingIsing.Scalar.delta f
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Endpoint.even_bubble

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Endpoint.odd_bubble' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Endpoint.odd_bubble

/--
info: Obelisk.Readings.Pairing.PairingIsing.Endpoint.odd_bubble {n : Nat}
  (f : Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState n) :
  Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCap (Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCup f) =
    Obelisk.Readings.Pairing.PairingIsing.Endpoint.scale Obelisk.Readings.Pairing.PairingIsing.Scalar.delta f
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Endpoint.odd_bubble

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Endpoint.even_odd_bubble' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Endpoint.even_odd_bubble

/--
info: Obelisk.Readings.Pairing.PairingIsing.Endpoint.even_odd_bubble {n : Nat}
  (f : Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState n) :
  Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCap (Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCup f) = f
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Endpoint.even_odd_bubble

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Endpoint.odd_even_bubble' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Endpoint.odd_even_bubble

/--
info: Obelisk.Readings.Pairing.PairingIsing.Endpoint.odd_even_bubble {n : Nat}
  (f : Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState n) :
  Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCap (Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCup f) = f
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Endpoint.odd_even_bubble

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Endpoint.even_composite_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Endpoint.even_composite_square

/--
info: Obelisk.Readings.Pairing.PairingIsing.Endpoint.even_composite_square {n : Nat}
  (g : Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState (n + 1)) :
  Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCup
      (Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCap
        (Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCup
          (Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCap g))) =
    Obelisk.Readings.Pairing.PairingIsing.Endpoint.scale Obelisk.Readings.Pairing.PairingIsing.Scalar.delta
      (Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCup
        (Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCap g))
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Endpoint.even_composite_square

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Endpoint.odd_composite_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Endpoint.odd_composite_square

/--
info: Obelisk.Readings.Pairing.PairingIsing.Endpoint.odd_composite_square {n : Nat}
  (g : Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState (n + 1)) :
  Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCup
      (Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCap
        (Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCup
          (Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCap g))) =
    Obelisk.Readings.Pairing.PairingIsing.Endpoint.scale Obelisk.Readings.Pairing.PairingIsing.Scalar.delta
      (Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCup (Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCap g))
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Endpoint.odd_composite_square

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Endpoint.even_odd_even' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Endpoint.even_odd_even

/--
info: Obelisk.Readings.Pairing.PairingIsing.Endpoint.even_odd_even {n : Nat}
  (g : Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState (n + 1)) :
  Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCup
      (Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCap
        (Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCup
          (Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCap
            (Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCup
              (Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCap g))))) =
    Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCup (Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCap g)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Endpoint.even_odd_even

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Endpoint.odd_even_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Endpoint.odd_even_odd

/--
info: Obelisk.Readings.Pairing.PairingIsing.Endpoint.odd_even_odd {n : Nat}
  (g : Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState (n + 1)) :
  Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCup
      (Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCap
        (Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCup
          (Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCap
            (Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCup
              (Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCap g))))) =
    Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCup (Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCap g)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Endpoint.odd_even_odd

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Endpoint.headSign : {n : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Cube (n + 1) → Obelisk.Readings.Pairing.PairingIsing.Scalar :=
fun {n : Nat} (y : Obelisk.Readings.Pairing.PairingIsing.Cube (n + 1)) =>
  match Obelisk.Readings.Pairing.PairingIsing.Endpoint.head y with
  | false => 1
  | true => -1
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Endpoint.headSign

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Endpoint.even_composite_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Endpoint.even_composite_apply

/--
info: Obelisk.Readings.Pairing.PairingIsing.Endpoint.even_composite_apply {n : Nat}
  (g : Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState (n + 1))
  (y : Obelisk.Readings.Pairing.PairingIsing.Cube (n + 1)) :
  Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCup (Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCap g) y =
    match Obelisk.Readings.Pairing.PairingIsing.Endpoint.head y with
    | false => Obelisk.Readings.Pairing.PairingIsing.Scalar.delta * g y
    | true => 0
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Endpoint.even_composite_apply

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Endpoint.even_composite_normalized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Endpoint.even_composite_normalized

/--
info: Obelisk.Readings.Pairing.PairingIsing.Endpoint.even_composite_normalized {n : Nat}
  (g : Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState (n + 1))
  (y : Obelisk.Readings.Pairing.PairingIsing.Cube (n + 1)) :
  Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCup (Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCap g) y =
    Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta *
      (g y + Obelisk.Readings.Pairing.PairingIsing.Endpoint.headSign y * g y)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Endpoint.even_composite_normalized

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Endpoint.odd_composite_normalized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Endpoint.odd_composite_normalized

/--
info: Obelisk.Readings.Pairing.PairingIsing.Endpoint.odd_composite_normalized {n : Nat}
  (g : Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState (n + 1))
  (y : Obelisk.Readings.Pairing.PairingIsing.Cube (n + 1)) :
  Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCup (Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCap g) y =
    Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta *
      (g y + g (Obelisk.Readings.Pairing.PairingIsing.Endpoint.switchHead y))
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Endpoint.odd_composite_normalized

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Endpoint.cubeSum : (n : Nat) →
  Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState n → Obelisk.Readings.Pairing.PairingIsing.Scalar :=
fun (x : Nat) (x_1 : Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState x) =>
  Nat.brecOn (motive := fun (x : Nat) =>
    Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState x → Obelisk.Readings.Pairing.PairingIsing.Scalar) x
    Obelisk.Readings.Pairing.PairingIsing.Endpoint.cubeSum._f x_1
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Endpoint.cubeSum

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Endpoint.cubeSum_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Endpoint.cubeSum_zero

/--
info: Obelisk.Readings.Pairing.PairingIsing.Endpoint.cubeSum_zero (n : Nat) :
  (Obelisk.Readings.Pairing.PairingIsing.Endpoint.cubeSum n fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
      0) =
    0
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Endpoint.cubeSum_zero

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Endpoint.cubeSum_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Endpoint.cubeSum_add

/--
info: Obelisk.Readings.Pairing.PairingIsing.Endpoint.cubeSum_add (n : Nat)
  (f g : Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState n) :
  (Obelisk.Readings.Pairing.PairingIsing.Endpoint.cubeSum n fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
      f x + g x) =
    Obelisk.Readings.Pairing.PairingIsing.Endpoint.cubeSum n f +
      Obelisk.Readings.Pairing.PairingIsing.Endpoint.cubeSum n g
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Endpoint.cubeSum_add

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Endpoint.cubeSum_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Endpoint.cubeSum_smul

/--
info: Obelisk.Readings.Pairing.PairingIsing.Endpoint.cubeSum_smul (n : Nat) (a : Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (f : Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState n) :
  (Obelisk.Readings.Pairing.PairingIsing.Endpoint.cubeSum n fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
      a * f x) =
    a * Obelisk.Readings.Pairing.PairingIsing.Endpoint.cubeSum n f
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Endpoint.cubeSum_smul

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Endpoint.weight : Nat → Obelisk.Readings.Pairing.PairingIsing.Scalar :=
fun (x : Nat) => Nat.brecOn x Obelisk.Readings.Pairing.PairingIsing.Endpoint.weight._f
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Endpoint.weight

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Endpoint.pairing : (n : Nat) →
  Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState n →
    Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState n → Obelisk.Readings.Pairing.PairingIsing.Scalar :=
fun (n : Nat) (f g : Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState n) =>
  Obelisk.Readings.Pairing.PairingIsing.Endpoint.weight n *
    Obelisk.Readings.Pairing.PairingIsing.Endpoint.cubeSum n fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
      f x * g x
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Endpoint.pairing

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Endpoint.pairing_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Endpoint.pairing_symm

/--
info: Obelisk.Readings.Pairing.PairingIsing.Endpoint.pairing_symm (n : Nat)
  (f g : Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState n) :
  Obelisk.Readings.Pairing.PairingIsing.Endpoint.pairing n f g =
    Obelisk.Readings.Pairing.PairingIsing.Endpoint.pairing n g f
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Endpoint.pairing_symm

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Endpoint.pairing_add_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Endpoint.pairing_add_left

/--
info: Obelisk.Readings.Pairing.PairingIsing.Endpoint.pairing_add_left (n : Nat)
  (f g h : Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState n) :
  Obelisk.Readings.Pairing.PairingIsing.Endpoint.pairing n
      (fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) => f x + g x) h =
    Obelisk.Readings.Pairing.PairingIsing.Endpoint.pairing n f h +
      Obelisk.Readings.Pairing.PairingIsing.Endpoint.pairing n g h
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Endpoint.pairing_add_left

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Endpoint.pairing_smul_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Endpoint.pairing_smul_left

/--
info: Obelisk.Readings.Pairing.PairingIsing.Endpoint.pairing_smul_left (n : Nat)
  (a : Obelisk.Readings.Pairing.PairingIsing.Scalar) (f g : Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState n) :
  Obelisk.Readings.Pairing.PairingIsing.Endpoint.pairing n (Obelisk.Readings.Pairing.PairingIsing.Endpoint.scale a f)
      g =
    a * Obelisk.Readings.Pairing.PairingIsing.Endpoint.pairing n f g
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Endpoint.pairing_smul_left

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Endpoint.even_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Endpoint.even_adjoint

/--
info: Obelisk.Readings.Pairing.PairingIsing.Endpoint.even_adjoint {n : Nat}
  (f : Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState n)
  (g : Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState (n + 1)) :
  Obelisk.Readings.Pairing.PairingIsing.Endpoint.pairing (n + 1)
      (Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCup f) g =
    Obelisk.Readings.Pairing.PairingIsing.Endpoint.pairing n f
      (Obelisk.Readings.Pairing.PairingIsing.Endpoint.evenCap g)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Endpoint.even_adjoint

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Endpoint.odd_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Endpoint.odd_adjoint

/--
info: Obelisk.Readings.Pairing.PairingIsing.Endpoint.odd_adjoint {n : Nat}
  (f : Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState n)
  (g : Obelisk.Readings.Pairing.PairingIsing.Endpoint.QState (n + 1)) :
  Obelisk.Readings.Pairing.PairingIsing.Endpoint.pairing (n + 1)
      (Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCup f) g =
    Obelisk.Readings.Pairing.PairingIsing.Endpoint.pairing n f (Obelisk.Readings.Pairing.PairingIsing.Endpoint.oddCap g)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Endpoint.odd_adjoint
