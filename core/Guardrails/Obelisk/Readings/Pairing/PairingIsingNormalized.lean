import Obelisk.Readings.Pairing.PairingIsingNormalized

/-! # Guard entries for `Obelisk.Readings.Pairing.PairingIsingNormalized`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Pairing.PairingIsingNormalized — `core/Obelisk/Readings/Pairing/PairingIsingNormalized.lean` -/

/--
info: @[reducible] def Obelisk.Readings.Pairing.PairingIsing.Exact.State : Nat → Type :=
fun (n : Nat) => Obelisk.Readings.Pairing.PairingIsing.Cube n → Obelisk.Readings.Pairing.PairingIsing.Scalar
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Exact.State

/--
info: @[reducible] def Obelisk.Readings.Pairing.PairingIsing.Exact.Operator : Nat → Type :=
fun (n : Nat) =>
  Obelisk.Readings.Pairing.PairingIsing.Exact.State n → Obelisk.Readings.Pairing.PairingIsing.Exact.State n
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Exact.Operator

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Exact.smul : {n : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Scalar →
    Obelisk.Readings.Pairing.PairingIsing.Exact.State n → Obelisk.Readings.Pairing.PairingIsing.Exact.State n :=
fun {n : Nat} (a : Obelisk.Readings.Pairing.PairingIsing.Scalar)
    (f : Obelisk.Readings.Pairing.PairingIsing.Exact.State n) (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
  a * f x
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Exact.smul

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Exact.add : {n : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Exact.State n →
    Obelisk.Readings.Pairing.PairingIsing.Exact.State n → Obelisk.Readings.Pairing.PairingIsing.Exact.State n :=
fun {n : Nat} (f g : Obelisk.Readings.Pairing.PairingIsing.Exact.State n)
    (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
  f x + g x
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Exact.add

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Exact.sign : {n : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Generator n → Obelisk.Readings.Pairing.PairingIsing.Exact.Operator n :=
fun {n : Nat} (x : Obelisk.Readings.Pairing.PairingIsing.Generator n) =>
  match x with
  | Sum.inl j =>
    fun (f : Obelisk.Readings.Pairing.PairingIsing.Exact.State n) (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
    f (Obelisk.Readings.Pairing.PairingIsing.flip j x)
  | Sum.inr k =>
    fun (f : Obelisk.Readings.Pairing.PairingIsing.Exact.State n) (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
    Obelisk.Readings.Pairing.PairingIsing.Scalar.ofRat (Obelisk.Readings.Pairing.PairingIsing.bondSign k x) * f x
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Exact.sign

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Exact.T : {n : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Generator n → Obelisk.Readings.Pairing.PairingIsing.Exact.Operator n :=
fun {n : Nat} (i : Obelisk.Readings.Pairing.PairingIsing.Generator n)
    (f : Obelisk.Readings.Pairing.PairingIsing.Exact.State n) (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
  f x + Obelisk.Readings.Pairing.PairingIsing.Exact.sign i f x
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Exact.T

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Exact.T_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Exact.T_add

/--
info: Obelisk.Readings.Pairing.PairingIsing.Exact.T_add {n : Nat} (i : Obelisk.Readings.Pairing.PairingIsing.Generator n)
  (f g : Obelisk.Readings.Pairing.PairingIsing.Exact.State n) :
  Obelisk.Readings.Pairing.PairingIsing.Exact.T i (Obelisk.Readings.Pairing.PairingIsing.Exact.add f g) =
    Obelisk.Readings.Pairing.PairingIsing.Exact.add (Obelisk.Readings.Pairing.PairingIsing.Exact.T i f)
      (Obelisk.Readings.Pairing.PairingIsing.Exact.T i g)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Exact.T_add

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Exact.T_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Exact.T_smul

/--
info: Obelisk.Readings.Pairing.PairingIsing.Exact.T_smul {n : Nat} (i : Obelisk.Readings.Pairing.PairingIsing.Generator n)
  (a : Obelisk.Readings.Pairing.PairingIsing.Scalar) (f : Obelisk.Readings.Pairing.PairingIsing.Exact.State n) :
  Obelisk.Readings.Pairing.PairingIsing.Exact.T i (Obelisk.Readings.Pairing.PairingIsing.Exact.smul a f) =
    Obelisk.Readings.Pairing.PairingIsing.Exact.smul a (Obelisk.Readings.Pairing.PairingIsing.Exact.T i f)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Exact.T_smul

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Exact.T_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Exact.T_square

/--
info: Obelisk.Readings.Pairing.PairingIsing.Exact.T_square {n : Nat} (i : Obelisk.Readings.Pairing.PairingIsing.Generator n)
  (f : Obelisk.Readings.Pairing.PairingIsing.Exact.State n) :
  Obelisk.Readings.Pairing.PairingIsing.Exact.T i (Obelisk.Readings.Pairing.PairingIsing.Exact.T i f) =
    Obelisk.Readings.Pairing.PairingIsing.Exact.smul 2 (Obelisk.Readings.Pairing.PairingIsing.Exact.T i f)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Exact.T_square

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Exact.T_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Exact.T_adjacent

/--
info: Obelisk.Readings.Pairing.PairingIsing.Exact.T_adjacent {n : Nat}
  (i j : Obelisk.Readings.Pairing.PairingIsing.Generator n) (h : Obelisk.Readings.Pairing.PairingIsing.Adjacent i j)
  (f : Obelisk.Readings.Pairing.PairingIsing.Exact.State n) :
  Obelisk.Readings.Pairing.PairingIsing.Exact.T i
      (Obelisk.Readings.Pairing.PairingIsing.Exact.T j (Obelisk.Readings.Pairing.PairingIsing.Exact.T i f)) =
    Obelisk.Readings.Pairing.PairingIsing.Exact.smul 2 (Obelisk.Readings.Pairing.PairingIsing.Exact.T i f)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Exact.T_adjacent

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Exact.T_distant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Exact.T_distant

/--
info: Obelisk.Readings.Pairing.PairingIsing.Exact.T_distant {n : Nat}
  (i j : Obelisk.Readings.Pairing.PairingIsing.Generator n) (h : ¬Obelisk.Readings.Pairing.PairingIsing.Adjacent i j)
  (f : Obelisk.Readings.Pairing.PairingIsing.Exact.State n) :
  Obelisk.Readings.Pairing.PairingIsing.Exact.T i (Obelisk.Readings.Pairing.PairingIsing.Exact.T j f) =
    Obelisk.Readings.Pairing.PairingIsing.Exact.T j (Obelisk.Readings.Pairing.PairingIsing.Exact.T i f)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Exact.T_distant

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Exact.e : {n : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Generator n → Obelisk.Readings.Pairing.PairingIsing.Exact.Operator n :=
fun {n : Nat} (i : Obelisk.Readings.Pairing.PairingIsing.Generator n)
    (f : Obelisk.Readings.Pairing.PairingIsing.Exact.State n) =>
  Obelisk.Readings.Pairing.PairingIsing.Exact.smul Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta
    (Obelisk.Readings.Pairing.PairingIsing.Exact.T i f)
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Exact.e

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Exact.e_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Exact.e_add

/--
info: Obelisk.Readings.Pairing.PairingIsing.Exact.e_add {n : Nat} (i : Obelisk.Readings.Pairing.PairingIsing.Generator n)
  (f g : Obelisk.Readings.Pairing.PairingIsing.Exact.State n) :
  Obelisk.Readings.Pairing.PairingIsing.Exact.e i (Obelisk.Readings.Pairing.PairingIsing.Exact.add f g) =
    Obelisk.Readings.Pairing.PairingIsing.Exact.add (Obelisk.Readings.Pairing.PairingIsing.Exact.e i f)
      (Obelisk.Readings.Pairing.PairingIsing.Exact.e i g)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Exact.e_add

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Exact.e_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Exact.e_smul

/--
info: Obelisk.Readings.Pairing.PairingIsing.Exact.e_smul {n : Nat} (i : Obelisk.Readings.Pairing.PairingIsing.Generator n)
  (a : Obelisk.Readings.Pairing.PairingIsing.Scalar) (f : Obelisk.Readings.Pairing.PairingIsing.Exact.State n) :
  Obelisk.Readings.Pairing.PairingIsing.Exact.e i (Obelisk.Readings.Pairing.PairingIsing.Exact.smul a f) =
    Obelisk.Readings.Pairing.PairingIsing.Exact.smul a (Obelisk.Readings.Pairing.PairingIsing.Exact.e i f)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Exact.e_smul

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Exact.ising_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Exact.ising_square

/--
info: Obelisk.Readings.Pairing.PairingIsing.Exact.ising_square {n : Nat}
  (i : Obelisk.Readings.Pairing.PairingIsing.Generator n) (f : Obelisk.Readings.Pairing.PairingIsing.Exact.State n) :
  Obelisk.Readings.Pairing.PairingIsing.Exact.e i (Obelisk.Readings.Pairing.PairingIsing.Exact.e i f) =
    Obelisk.Readings.Pairing.PairingIsing.Exact.smul Obelisk.Readings.Pairing.PairingIsing.Scalar.delta
      (Obelisk.Readings.Pairing.PairingIsing.Exact.e i f)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Exact.ising_square

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Exact.ising_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Exact.ising_adjacent

/--
info: Obelisk.Readings.Pairing.PairingIsing.Exact.ising_adjacent {n : Nat}
  (i j : Obelisk.Readings.Pairing.PairingIsing.Generator n) (h : Obelisk.Readings.Pairing.PairingIsing.Adjacent i j)
  (f : Obelisk.Readings.Pairing.PairingIsing.Exact.State n) :
  Obelisk.Readings.Pairing.PairingIsing.Exact.e i
      (Obelisk.Readings.Pairing.PairingIsing.Exact.e j (Obelisk.Readings.Pairing.PairingIsing.Exact.e i f)) =
    Obelisk.Readings.Pairing.PairingIsing.Exact.e i f
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Exact.ising_adjacent

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Exact.ising_distant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Exact.ising_distant

/--
info: Obelisk.Readings.Pairing.PairingIsing.Exact.ising_distant {n : Nat}
  (i j : Obelisk.Readings.Pairing.PairingIsing.Generator n) (h : ¬Obelisk.Readings.Pairing.PairingIsing.Adjacent i j)
  (f : Obelisk.Readings.Pairing.PairingIsing.Exact.State n) :
  Obelisk.Readings.Pairing.PairingIsing.Exact.e i (Obelisk.Readings.Pairing.PairingIsing.Exact.e j f) =
    Obelisk.Readings.Pairing.PairingIsing.Exact.e j (Obelisk.Readings.Pairing.PairingIsing.Exact.e i f)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Exact.ising_distant

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Exact.ising_adjacent_positions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Exact.ising_adjacent_positions

/--
info: Obelisk.Readings.Pairing.PairingIsing.Exact.ising_adjacent_positions {n : Nat}
  (i j : Obelisk.Readings.Pairing.PairingIsing.Generator n)
  (h :
    Obelisk.Readings.Pairing.PairingIsing.position i + 1 = Obelisk.Readings.Pairing.PairingIsing.position j ∨
      Obelisk.Readings.Pairing.PairingIsing.position j + 1 = Obelisk.Readings.Pairing.PairingIsing.position i)
  (f : Obelisk.Readings.Pairing.PairingIsing.Exact.State n) :
  Obelisk.Readings.Pairing.PairingIsing.Exact.e i
      (Obelisk.Readings.Pairing.PairingIsing.Exact.e j (Obelisk.Readings.Pairing.PairingIsing.Exact.e i f)) =
    Obelisk.Readings.Pairing.PairingIsing.Exact.e i f
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Exact.ising_adjacent_positions

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Exact.ising_distant_positions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Exact.ising_distant_positions

/--
info: Obelisk.Readings.Pairing.PairingIsing.Exact.ising_distant_positions {n : Nat}
  (i j : Obelisk.Readings.Pairing.PairingIsing.Generator n)
  (h₁ : Obelisk.Readings.Pairing.PairingIsing.position i + 1 ≠ Obelisk.Readings.Pairing.PairingIsing.position j)
  (h₂ : Obelisk.Readings.Pairing.PairingIsing.position j + 1 ≠ Obelisk.Readings.Pairing.PairingIsing.position i)
  (f : Obelisk.Readings.Pairing.PairingIsing.Exact.State n) :
  Obelisk.Readings.Pairing.PairingIsing.Exact.e i (Obelisk.Readings.Pairing.PairingIsing.Exact.e j f) =
    Obelisk.Readings.Pairing.PairingIsing.Exact.e j (Obelisk.Readings.Pairing.PairingIsing.Exact.e i f)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Exact.ising_distant_positions

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Exact.projector : {n : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Generator n → Obelisk.Readings.Pairing.PairingIsing.Exact.Operator n :=
fun {n : Nat} (i : Obelisk.Readings.Pairing.PairingIsing.Generator n)
    (f : Obelisk.Readings.Pairing.PairingIsing.Exact.State n) =>
  Obelisk.Readings.Pairing.PairingIsing.Exact.smul Obelisk.Readings.Pairing.PairingIsing.Scalar.invDelta
    (Obelisk.Readings.Pairing.PairingIsing.Exact.e i f)
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Exact.projector

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Exact.projector_idempotent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Exact.projector_idempotent

/--
info: Obelisk.Readings.Pairing.PairingIsing.Exact.projector_idempotent {n : Nat}
  (i : Obelisk.Readings.Pairing.PairingIsing.Generator n) (f : Obelisk.Readings.Pairing.PairingIsing.Exact.State n) :
  Obelisk.Readings.Pairing.PairingIsing.Exact.projector i (Obelisk.Readings.Pairing.PairingIsing.Exact.projector i f) =
    Obelisk.Readings.Pairing.PairingIsing.Exact.projector i f
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Exact.projector_idempotent
