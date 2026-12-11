import ObeliskV6.Bridges.PairingIsingLinear

/-! # Guard entries for `ObeliskV6.Bridges.PairingIsingLinear`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingIsingLinear — `core/ObeliskV6/Bridges/PairingIsingLinear.lean` -/

/--
info: structure ObeliskV6.Bridges.PairingIsingLinear.Matching (n : Nat) : Type
number of parameters: 1
fields:
  ObeliskV6.Bridges.PairingIsingLinear.Matching.raw : ObeliskV6.Bridges.PairingGram.Pairing
  ObeliskV6.Bridges.PairingIsingLinear.Matching.valid : ObeliskV6.Bridges.PairingGram.isPairing self.raw = true
  ObeliskV6.Bridges.PairingIsingLinear.Matching.nc : ObeliskV6.Bridges.PairingGram.nonCrossing self.raw = true
  ObeliskV6.Bridges.PairingIsingLinear.Matching.size : List.length self.raw = 2 * (n + 1)
constructor:
  ObeliskV6.Bridges.PairingIsingLinear.Matching.mk {n : Nat} (raw : ObeliskV6.Bridges.PairingGram.Pairing)
    (valid : ObeliskV6.Bridges.PairingGram.isPairing raw = true)
    (nc : ObeliskV6.Bridges.PairingGram.nonCrossing raw = true) (size : List.length raw = 2 * (n + 1)) :
    ObeliskV6.Bridges.PairingIsingLinear.Matching n
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingLinear.Matching

/--
info: def ObeliskV6.Bridges.PairingIsingLinear.state : (n : Nat) →
  ObeliskV6.Bridges.PairingIsingLinear.Matching n → Obelisk.Readings.Pairing.PairingIsing.Duality.Vector n :=
fun (n : Nat) (p : ObeliskV6.Bridges.PairingIsingLinear.Matching n) =>
  ObeliskV6.Bridges.PairingOperationalJoin.pairingState (n + 1) p.raw
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingLinear.state

/--
info: @[reducible] def ObeliskV6.Bridges.PairingIsingLinear.FormalSum : Nat → Type :=
fun (n : Nat) => List (Obelisk.Readings.Pairing.PairingIsing.Scalar × ObeliskV6.Bridges.PairingIsingLinear.Matching n)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingLinear.FormalSum

/--
info: def ObeliskV6.Bridges.PairingIsingLinear.realize : (n : Nat) →
  ObeliskV6.Bridges.PairingIsingLinear.FormalSum n → Obelisk.Readings.Pairing.PairingIsing.Duality.Vector n :=
fun (n : Nat) (x : ObeliskV6.Bridges.PairingIsingLinear.FormalSum n)
    (x_1 : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
  List.brecOn (motive := fun (x : ObeliskV6.Bridges.PairingIsingLinear.FormalSum n) =>
    Obelisk.Readings.Pairing.PairingIsing.Cube n → Obelisk.Readings.Pairing.PairingIsing.Scalar) x
    (ObeliskV6.Bridges.PairingIsingLinear.realize._f n) x_1
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingLinear.realize

/--
info: def ObeliskV6.Bridges.PairingIsingLinear.scale : (n : Nat) →
  Obelisk.Readings.Pairing.PairingIsing.Scalar →
    ObeliskV6.Bridges.PairingIsingLinear.FormalSum n → ObeliskV6.Bridges.PairingIsingLinear.FormalSum n :=
fun (n : Nat) (a : Obelisk.Readings.Pairing.PairingIsing.Scalar)
    (c : ObeliskV6.Bridges.PairingIsingLinear.FormalSum n) =>
  List.map
    (fun (x : Obelisk.Readings.Pairing.PairingIsing.Scalar × ObeliskV6.Bridges.PairingIsingLinear.Matching n) =>
      match x with
      | (b, p) => (a * b, p))
    c
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingLinear.scale

/--
info: def ObeliskV6.Bridges.PairingIsingLinear.loopEval : (n : Nat) →
  ObeliskV6.Bridges.PairingIsingLinear.FormalSum n →
    ObeliskV6.Bridges.PairingIsingLinear.Matching n → Obelisk.Readings.Pairing.PairingIsing.Scalar :=
fun (n : Nat) (x : ObeliskV6.Bridges.PairingIsingLinear.FormalSum n)
    (x_1 : ObeliskV6.Bridges.PairingIsingLinear.Matching n) =>
  List.brecOn (motive := fun (x : ObeliskV6.Bridges.PairingIsingLinear.FormalSum n) =>
    ObeliskV6.Bridges.PairingIsingLinear.Matching n → Obelisk.Readings.Pairing.PairingIsing.Scalar) x
    (ObeliskV6.Bridges.PairingIsingLinear.loopEval._f n) x_1
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingLinear.loopEval

/--
info: def ObeliskV6.Bridges.PairingIsingLinear.loopGram : (n : Nat) →
  ObeliskV6.Bridges.PairingIsingLinear.FormalSum n →
    ObeliskV6.Bridges.PairingIsingLinear.FormalSum n → Obelisk.Readings.Pairing.PairingIsing.Scalar :=
fun (n : Nat) (c x : ObeliskV6.Bridges.PairingIsingLinear.FormalSum n) =>
  List.brecOn x (ObeliskV6.Bridges.PairingIsingLinear.loopGram._f n c)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIsingLinear.loopGram

/--
info: 'ObeliskV6.Bridges.PairingIsingLinear.realize_nil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingLinear.realize_nil

/--
info: ObeliskV6.Bridges.PairingIsingLinear.realize_nil (n : Nat) :
  ObeliskV6.Bridges.PairingIsingLinear.realize n [] = fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) => 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingLinear.realize_nil

/--
info: 'ObeliskV6.Bridges.PairingIsingLinear.realize_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingLinear.realize_cons

/--
info: ObeliskV6.Bridges.PairingIsingLinear.realize_cons (n : Nat) (a : Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (p : ObeliskV6.Bridges.PairingIsingLinear.Matching n) (c : ObeliskV6.Bridges.PairingIsingLinear.FormalSum n) :
  ObeliskV6.Bridges.PairingIsingLinear.realize n ((a, p) :: c) =
    fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
    a * ObeliskV6.Bridges.PairingIsingLinear.state n p x + ObeliskV6.Bridges.PairingIsingLinear.realize n c x
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingLinear.realize_cons

/--
info: 'ObeliskV6.Bridges.PairingIsingLinear.realize_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingLinear.realize_single

/--
info: ObeliskV6.Bridges.PairingIsingLinear.realize_single (n : Nat) (a : Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (p : ObeliskV6.Bridges.PairingIsingLinear.Matching n) :
  ObeliskV6.Bridges.PairingIsingLinear.realize n [(a, p)] = fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
    a * ObeliskV6.Bridges.PairingIsingLinear.state n p x
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingLinear.realize_single

/--
info: 'ObeliskV6.Bridges.PairingIsingLinear.realize_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingLinear.realize_append

/--
info: ObeliskV6.Bridges.PairingIsingLinear.realize_append (n : Nat) (c d : ObeliskV6.Bridges.PairingIsingLinear.FormalSum n) :
  ObeliskV6.Bridges.PairingIsingLinear.realize n (c ++ d) = fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
    ObeliskV6.Bridges.PairingIsingLinear.realize n c x + ObeliskV6.Bridges.PairingIsingLinear.realize n d x
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingLinear.realize_append

/--
info: 'ObeliskV6.Bridges.PairingIsingLinear.realize_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingLinear.realize_scale

/--
info: ObeliskV6.Bridges.PairingIsingLinear.realize_scale (n : Nat) (a : Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (c : ObeliskV6.Bridges.PairingIsingLinear.FormalSum n) :
  ObeliskV6.Bridges.PairingIsingLinear.realize n (ObeliskV6.Bridges.PairingIsingLinear.scale n a c) =
    fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) => a * ObeliskV6.Bridges.PairingIsingLinear.realize n c x
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingLinear.realize_scale

/--
info: 'ObeliskV6.Bridges.PairingIsingLinear.realize_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingLinear.realize_sub

/--
info: ObeliskV6.Bridges.PairingIsingLinear.realize_sub (n : Nat) (c d : ObeliskV6.Bridges.PairingIsingLinear.FormalSum n) :
  ObeliskV6.Bridges.PairingIsingLinear.realize n (c ++ ObeliskV6.Bridges.PairingIsingLinear.scale n (-1) d) =
    fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
    ObeliskV6.Bridges.PairingIsingLinear.realize n c x - ObeliskV6.Bridges.PairingIsingLinear.realize n d x
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingLinear.realize_sub

/--
info: 'ObeliskV6.Bridges.PairingIsingLinear.state_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingLinear.state_form

/--
info: ObeliskV6.Bridges.PairingIsingLinear.state_form (n : Nat) (p q : ObeliskV6.Bridges.PairingIsingLinear.Matching n) :
  Obelisk.Readings.Pairing.PairingIsing.Duality.form n (ObeliskV6.Bridges.PairingIsingLinear.state n p)
      (ObeliskV6.Bridges.PairingIsingLinear.state n q) =
    Obelisk.Readings.Pairing.PairingIsing.Scalar.delta ^ ObeliskV6.Bridges.PairingGram.loops p.raw q.raw
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingLinear.state_form

/--
info: 'ObeliskV6.Bridges.PairingIsingLinear.loopEval_eq_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingLinear.loopEval_eq_form

/--
info: ObeliskV6.Bridges.PairingIsingLinear.loopEval_eq_form (n : Nat) (c : ObeliskV6.Bridges.PairingIsingLinear.FormalSum n)
  (q : ObeliskV6.Bridges.PairingIsingLinear.Matching n) :
  ObeliskV6.Bridges.PairingIsingLinear.loopEval n c q =
    Obelisk.Readings.Pairing.PairingIsing.Duality.form n (ObeliskV6.Bridges.PairingIsingLinear.realize n c)
      (ObeliskV6.Bridges.PairingIsingLinear.state n q)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingLinear.loopEval_eq_form

/--
info: 'ObeliskV6.Bridges.PairingIsingLinear.loopGram_eq_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingLinear.loopGram_eq_form

/--
info: ObeliskV6.Bridges.PairingIsingLinear.loopGram_eq_form (n : Nat)
  (c d : ObeliskV6.Bridges.PairingIsingLinear.FormalSum n) :
  ObeliskV6.Bridges.PairingIsingLinear.loopGram n c d =
    Obelisk.Readings.Pairing.PairingIsing.Duality.form n (ObeliskV6.Bridges.PairingIsingLinear.realize n c)
      (ObeliskV6.Bridges.PairingIsingLinear.realize n d)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingLinear.loopGram_eq_form

/--
info: 'ObeliskV6.Bridges.PairingIsingLinear.loopEval_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingLinear.loopEval_append

/--
info: ObeliskV6.Bridges.PairingIsingLinear.loopEval_append (n : Nat) (c d : ObeliskV6.Bridges.PairingIsingLinear.FormalSum n)
  (q : ObeliskV6.Bridges.PairingIsingLinear.Matching n) :
  ObeliskV6.Bridges.PairingIsingLinear.loopEval n (c ++ d) q =
    ObeliskV6.Bridges.PairingIsingLinear.loopEval n c q + ObeliskV6.Bridges.PairingIsingLinear.loopEval n d q
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingLinear.loopEval_append

/--
info: 'ObeliskV6.Bridges.PairingIsingLinear.loopEval_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingLinear.loopEval_scale

/--
info: ObeliskV6.Bridges.PairingIsingLinear.loopEval_scale (n : Nat) (a : Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (c : ObeliskV6.Bridges.PairingIsingLinear.FormalSum n) (q : ObeliskV6.Bridges.PairingIsingLinear.Matching n) :
  ObeliskV6.Bridges.PairingIsingLinear.loopEval n (ObeliskV6.Bridges.PairingIsingLinear.scale n a c) q =
    a * ObeliskV6.Bridges.PairingIsingLinear.loopEval n c q
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingLinear.loopEval_scale

/--
info: 'ObeliskV6.Bridges.PairingIsingLinear.loopGram_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingLinear.loopGram_symm

/--
info: ObeliskV6.Bridges.PairingIsingLinear.loopGram_symm (n : Nat) (c d : ObeliskV6.Bridges.PairingIsingLinear.FormalSum n) :
  ObeliskV6.Bridges.PairingIsingLinear.loopGram n c d = ObeliskV6.Bridges.PairingIsingLinear.loopGram n d c
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingLinear.loopGram_symm

/--
info: 'ObeliskV6.Bridges.PairingIsingLinear.loopGram_single_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingLinear.loopGram_single_right

/--
info: ObeliskV6.Bridges.PairingIsingLinear.loopGram_single_right (n : Nat)
  (c : ObeliskV6.Bridges.PairingIsingLinear.FormalSum n) (q : ObeliskV6.Bridges.PairingIsingLinear.Matching n) :
  ObeliskV6.Bridges.PairingIsingLinear.loopGram n c [(1, q)] = ObeliskV6.Bridges.PairingIsingLinear.loopEval n c q
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingLinear.loopGram_single_right

/--
info: 'ObeliskV6.Bridges.PairingIsingLinear.loopGram_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIsingLinear.loopGram_single

/--
info: ObeliskV6.Bridges.PairingIsingLinear.loopGram_single (n : Nat) (p q : ObeliskV6.Bridges.PairingIsingLinear.Matching n) :
  ObeliskV6.Bridges.PairingIsingLinear.loopGram n [(1, p)] [(1, q)] =
    Obelisk.Readings.Pairing.PairingIsing.Scalar.delta ^ ObeliskV6.Bridges.PairingGram.loops p.raw q.raw
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIsingLinear.loopGram_single
