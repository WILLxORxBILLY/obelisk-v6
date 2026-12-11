import Obelisk.Readings.Pairing.PairingIsingDuality

/-! # Guard entries for `Obelisk.Readings.Pairing.PairingIsingDuality`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Pairing.PairingIsingDuality — `core/Obelisk/Readings/Pairing/PairingIsingDuality.lean` -/

/--
info: @[reducible] def Obelisk.Readings.Pairing.PairingIsing.Duality.Vector : Nat → Type :=
fun (n : Nat) => Obelisk.Readings.Pairing.PairingIsing.Cube n → Obelisk.Readings.Pairing.PairingIsing.Scalar
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Duality.Vector

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Duality.form : (n : Nat) →
  Obelisk.Readings.Pairing.PairingIsing.Duality.Vector n →
    Obelisk.Readings.Pairing.PairingIsing.Duality.Vector n → Obelisk.Readings.Pairing.PairingIsing.Scalar :=
fun (n : Nat) (u v : Obelisk.Readings.Pairing.PairingIsing.Duality.Vector n) =>
  Obelisk.Readings.Pairing.PairingIsing.Scalar.metricWeight (n + 1) *
    Obelisk.Readings.Pairing.PairingIsing.Endpoint.cubeSum n fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
      u x * v x
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Duality.form

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Duality.basisVector : (n : Nat) →
  Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → Obelisk.Readings.Pairing.PairingIsing.Duality.Vector n :=
fun (n : Nat) (s : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n)
    (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
  Obelisk.Readings.Pairing.PairingIsing.Basis.state n s (Obelisk.Readings.Pairing.PairingIsing.Basis.ofCube n x)
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Duality.basisVector

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Duality.form_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Duality.form_symm

/--
info: Obelisk.Readings.Pairing.PairingIsing.Duality.form_symm (n : Nat)
  (u v : Obelisk.Readings.Pairing.PairingIsing.Duality.Vector n) :
  Obelisk.Readings.Pairing.PairingIsing.Duality.form n u v = Obelisk.Readings.Pairing.PairingIsing.Duality.form n v u
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Duality.form_symm

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Duality.form_zero_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Duality.form_zero_right

/--
info: Obelisk.Readings.Pairing.PairingIsing.Duality.form_zero_right (n : Nat)
  (u : Obelisk.Readings.Pairing.PairingIsing.Duality.Vector n) :
  (Obelisk.Readings.Pairing.PairingIsing.Duality.form n u fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) => 0) =
    0
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Duality.form_zero_right

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Duality.form_zero_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Duality.form_zero_left

/--
info: Obelisk.Readings.Pairing.PairingIsing.Duality.form_zero_left (n : Nat)
  (u : Obelisk.Readings.Pairing.PairingIsing.Duality.Vector n) :
  Obelisk.Readings.Pairing.PairingIsing.Duality.form n (fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) => 0) u =
    0
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Duality.form_zero_left

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Duality.form_add_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Duality.form_add_right

/--
info: Obelisk.Readings.Pairing.PairingIsing.Duality.form_add_right (n : Nat)
  (u v w : Obelisk.Readings.Pairing.PairingIsing.Duality.Vector n) :
  (Obelisk.Readings.Pairing.PairingIsing.Duality.form n u fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
      v x + w x) =
    Obelisk.Readings.Pairing.PairingIsing.Duality.form n u v + Obelisk.Readings.Pairing.PairingIsing.Duality.form n u w
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Duality.form_add_right

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Duality.form_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Duality.form_add_left

/--
info: Obelisk.Readings.Pairing.PairingIsing.Duality.form_add_left (n : Nat)
  (u v w : Obelisk.Readings.Pairing.PairingIsing.Duality.Vector n) :
  Obelisk.Readings.Pairing.PairingIsing.Duality.form n
      (fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) => u x + v x) w =
    Obelisk.Readings.Pairing.PairingIsing.Duality.form n u w + Obelisk.Readings.Pairing.PairingIsing.Duality.form n v w
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Duality.form_add_left

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Duality.form_smul_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Duality.form_smul_right

/--
info: Obelisk.Readings.Pairing.PairingIsing.Duality.form_smul_right (n : Nat)
  (a : Obelisk.Readings.Pairing.PairingIsing.Scalar) (u v : Obelisk.Readings.Pairing.PairingIsing.Duality.Vector n) :
  (Obelisk.Readings.Pairing.PairingIsing.Duality.form n u fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
      a * v x) =
    a * Obelisk.Readings.Pairing.PairingIsing.Duality.form n u v
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Duality.form_smul_right

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Duality.form_smul_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Duality.form_smul_left

/--
info: Obelisk.Readings.Pairing.PairingIsing.Duality.form_smul_left (n : Nat)
  (a : Obelisk.Readings.Pairing.PairingIsing.Scalar) (u v : Obelisk.Readings.Pairing.PairingIsing.Duality.Vector n) :
  Obelisk.Readings.Pairing.PairingIsing.Duality.form n
      (fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) => a * u x) v =
    a * Obelisk.Readings.Pairing.PairingIsing.Duality.form n u v
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Duality.form_smul_left

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Duality.form_sub_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Duality.form_sub_right

/--
info: Obelisk.Readings.Pairing.PairingIsing.Duality.form_sub_right (n : Nat)
  (u v w : Obelisk.Readings.Pairing.PairingIsing.Duality.Vector n) :
  (Obelisk.Readings.Pairing.PairingIsing.Duality.form n u fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
      v x - w x) =
    Obelisk.Readings.Pairing.PairingIsing.Duality.form n u v - Obelisk.Readings.Pairing.PairingIsing.Duality.form n u w
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Duality.form_sub_right

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Duality.form_sub_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Duality.form_sub_left

/--
info: Obelisk.Readings.Pairing.PairingIsing.Duality.form_sub_left (n : Nat)
  (u v w : Obelisk.Readings.Pairing.PairingIsing.Duality.Vector n) :
  Obelisk.Readings.Pairing.PairingIsing.Duality.form n
      (fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) => u x - v x) w =
    Obelisk.Readings.Pairing.PairingIsing.Duality.form n u w - Obelisk.Readings.Pairing.PairingIsing.Duality.form n v w
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Duality.form_sub_left

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Duality.sumWords_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Duality.sumWords_zero

/--
info: Obelisk.Readings.Pairing.PairingIsing.Duality.sumWords_zero (k : Nat) :
  (Obelisk.Readings.Pairing.PairingIsing.Basis.sumWords k
      fun (x : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord k) => 0) =
    0
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Duality.sumWords_zero

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Duality.form_sumWords_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Duality.form_sumWords_right

/--
info: Obelisk.Readings.Pairing.PairingIsing.Duality.form_sumWords_right (n k : Nat)
  (u : Obelisk.Readings.Pairing.PairingIsing.Duality.Vector n)
  (v : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord k → Obelisk.Readings.Pairing.PairingIsing.Duality.Vector n) :
  (Obelisk.Readings.Pairing.PairingIsing.Duality.form n u fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
      Obelisk.Readings.Pairing.PairingIsing.Basis.sumWords k
        fun (s : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord k) => v s x) =
    Obelisk.Readings.Pairing.PairingIsing.Basis.sumWords k
      fun (s : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord k) =>
      Obelisk.Readings.Pairing.PairingIsing.Duality.form n u (v s)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Duality.form_sumWords_right

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Duality.form_sumWords_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Duality.form_sumWords_left

/--
info: Obelisk.Readings.Pairing.PairingIsing.Duality.form_sumWords_left (n k : Nat)
  (u : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord k → Obelisk.Readings.Pairing.PairingIsing.Duality.Vector n)
  (v : Obelisk.Readings.Pairing.PairingIsing.Duality.Vector n) :
  Obelisk.Readings.Pairing.PairingIsing.Duality.form n
      (fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
        Obelisk.Readings.Pairing.PairingIsing.Basis.sumWords k
          fun (s : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord k) => u s x)
      v =
    Obelisk.Readings.Pairing.PairingIsing.Basis.sumWords k
      fun (s : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord k) =>
      Obelisk.Readings.Pairing.PairingIsing.Duality.form n (u s) v
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Duality.form_sumWords_left

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Duality.form_list_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Duality.form_list_right

/--
info: Obelisk.Readings.Pairing.PairingIsing.Duality.form_list_right {α : Type} (n : Nat) (xs : List α)
  (u : Obelisk.Readings.Pairing.PairingIsing.Duality.Vector n)
  (v : α → Obelisk.Readings.Pairing.PairingIsing.Duality.Vector n) :
  (Obelisk.Readings.Pairing.PairingIsing.Duality.form n u fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
      Obelisk.Readings.Pairing.PairingIsing.Scalar.sum (List.map (fun (s : α) => v s x) xs)) =
    Obelisk.Readings.Pairing.PairingIsing.Scalar.sum
      (List.map (fun (s : α) => Obelisk.Readings.Pairing.PairingIsing.Duality.form n u (v s)) xs)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Duality.form_list_right

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Duality.form_list_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Duality.form_list_left

/--
info: Obelisk.Readings.Pairing.PairingIsing.Duality.form_list_left {α : Type} (n : Nat) (xs : List α)
  (u : α → Obelisk.Readings.Pairing.PairingIsing.Duality.Vector n)
  (v : Obelisk.Readings.Pairing.PairingIsing.Duality.Vector n) :
  Obelisk.Readings.Pairing.PairingIsing.Duality.form n
      (fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
        Obelisk.Readings.Pairing.PairingIsing.Scalar.sum (List.map (fun (s : α) => u s x) xs))
      v =
    Obelisk.Readings.Pairing.PairingIsing.Scalar.sum
      (List.map (fun (s : α) => Obelisk.Readings.Pairing.PairingIsing.Duality.form n (u s) v) xs)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Duality.form_list_left

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Duality.form_synthCube_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Duality.form_synthCube_right

/--
info: Obelisk.Readings.Pairing.PairingIsing.Duality.form_synthCube_right (n : Nat)
  (u : Obelisk.Readings.Pairing.PairingIsing.Duality.Vector n)
  (a : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → Obelisk.Readings.Pairing.PairingIsing.Scalar) :
  Obelisk.Readings.Pairing.PairingIsing.Duality.form n u (Obelisk.Readings.Pairing.PairingIsing.Basis.synthCube n a) =
    Obelisk.Readings.Pairing.PairingIsing.Basis.sumWords n
      fun (s : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) =>
      a s *
        Obelisk.Readings.Pairing.PairingIsing.Duality.form n u
          (Obelisk.Readings.Pairing.PairingIsing.Duality.basisVector n s)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Duality.form_synthCube_right

/--
info: def Obelisk.Readings.Pairing.PairingIsing.Duality.probe : (n : Nat) →
  Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → Obelisk.Readings.Pairing.PairingIsing.Duality.Vector n :=
fun (x : Nat) (x_1 : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord x)
    (x_2 : Obelisk.Readings.Pairing.PairingIsing.Cube x) =>
  Nat.brecOn (motive := fun (x : Nat) =>
    Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord x →
      Obelisk.Readings.Pairing.PairingIsing.Cube x → Obelisk.Readings.Pairing.PairingIsing.Scalar)
    x Obelisk.Readings.Pairing.PairingIsing.Duality.probe._f x_1 x_2
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.Duality.probe

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Duality.cubeSum_probe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Duality.cubeSum_probe

/--
info: Obelisk.Readings.Pairing.PairingIsing.Duality.cubeSum_probe (n : Nat)
  (u : Obelisk.Readings.Pairing.PairingIsing.Duality.Vector n)
  (w : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) :
  (Obelisk.Readings.Pairing.PairingIsing.Endpoint.cubeSum n fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
      u x * Obelisk.Readings.Pairing.PairingIsing.Duality.probe n w x) =
    u (Obelisk.Readings.Pairing.PairingIsing.Basis.toCube n w)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Duality.cubeSum_probe

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Duality.form_probe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Duality.form_probe

/--
info: Obelisk.Readings.Pairing.PairingIsing.Duality.form_probe (n : Nat)
  (u : Obelisk.Readings.Pairing.PairingIsing.Duality.Vector n)
  (w : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) :
  Obelisk.Readings.Pairing.PairingIsing.Duality.form n u (Obelisk.Readings.Pairing.PairingIsing.Duality.probe n w) =
    Obelisk.Readings.Pairing.PairingIsing.Scalar.metricWeight (n + 1) *
      u (Obelisk.Readings.Pairing.PairingIsing.Basis.toCube n w)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Duality.form_probe

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Duality.form_nondegenerate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Duality.form_nondegenerate

/--
info: Obelisk.Readings.Pairing.PairingIsing.Duality.form_nondegenerate (n : Nat)
  (u : Obelisk.Readings.Pairing.PairingIsing.Duality.Vector n)
  (h :
    ∀ (v : Obelisk.Readings.Pairing.PairingIsing.Duality.Vector n),
      Obelisk.Readings.Pairing.PairingIsing.Duality.form n u v = 0) :
  u = fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) => 0
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Duality.form_nondegenerate

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Duality.form_all_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Duality.form_all_zero_iff

/--
info: Obelisk.Readings.Pairing.PairingIsing.Duality.form_all_zero_iff (n : Nat)
  (u : Obelisk.Readings.Pairing.PairingIsing.Duality.Vector n) :
  (∀ (v : Obelisk.Readings.Pairing.PairingIsing.Duality.Vector n),
      Obelisk.Readings.Pairing.PairingIsing.Duality.form n u v = 0) ↔
    u = fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) => 0
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Duality.form_all_zero_iff

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.Duality.form_basis_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.Duality.form_basis_zero_iff

/--
info: Obelisk.Readings.Pairing.PairingIsing.Duality.form_basis_zero_iff (n : Nat)
  (u : Obelisk.Readings.Pairing.PairingIsing.Duality.Vector n) :
  (∀ (s : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n),
      Obelisk.Readings.Pairing.PairingIsing.Duality.form n u
          (Obelisk.Readings.Pairing.PairingIsing.Duality.basisVector n s) =
        0) ↔
    u = fun (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) => 0
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.Duality.form_basis_zero_iff
