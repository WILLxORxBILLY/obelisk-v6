import Obelisk.Readings.NonInvertibility

/-! # Guard entries for `Obelisk.Readings.NonInvertibility`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/NonInvertibility.lean` -/

/--
info: def Obelisk.Sandwich.sumBelow : (Nat → Nat) → Nat → Nat :=
fun (g : Nat → Nat) (x : Nat) => Nat.brecOn x (Obelisk.Sandwich.sumBelow._f g)
-/
#guard_msgs in
#print Obelisk.Sandwich.sumBelow

/--
info: 'Obelisk.Sandwich.sumBelow_ge_first' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Sandwich.sumBelow_ge_first

/--
info: Obelisk.Sandwich.sumBelow_ge_first (g : Nat → Nat) (m : Nat) : g 0 ≤ Obelisk.Sandwich.sumBelow g (m + 1)
-/
#guard_msgs in
#check Obelisk.Sandwich.sumBelow_ge_first

/--
info: 'Obelisk.Sandwich.sumBelow_eq_one_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Sandwich.sumBelow_eq_one_iff

/--
info: Obelisk.Sandwich.sumBelow_eq_one_iff (g : Nat → Nat) (h0 : g 0 = 1) (m : Nat) :
  Obelisk.Sandwich.sumBelow g (m + 1) = 1 ↔ ∀ (c : Nat), 0 < c → c < m + 1 → g c = 0
-/
#guard_msgs in
#check Obelisk.Sandwich.sumBelow_eq_one_iff

/--
info: def Obelisk.Sandwich.FusionRules.pairingDim : Obelisk.Sandwich.FusionRules → Nat → Nat :=
fun (F : Obelisk.Sandwich.FusionRules) (a : Nat) =>
  Obelisk.Sandwich.sumBelow (fun (c : Nat) => F.N a (F.dual a) c * F.N a (F.dual a) c) (F.rank + 1)
-/
#guard_msgs in
#print Obelisk.Sandwich.FusionRules.pairingDim

/--
info: def Obelisk.Sandwich.FusionRules.Invertible : Obelisk.Sandwich.FusionRules → Nat → Prop :=
fun (F : Obelisk.Sandwich.FusionRules) (a : Nat) => ∀ (c : Nat), 0 < c → c ≤ F.rank → F.N a (F.dual a) c = 0
-/
#guard_msgs in
#print Obelisk.Sandwich.FusionRules.Invertible

/--
info: 'Obelisk.Sandwich.pairingDim_eq_one_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Sandwich.pairingDim_eq_one_iff

/--
info: Obelisk.Sandwich.pairingDim_eq_one_iff (F : Obelisk.Sandwich.FusionRules) (a : Nat) (ha : a ≤ F.rank) :
  F.pairingDim a = 1 ↔ F.Invertible a
-/
#guard_msgs in
#check Obelisk.Sandwich.pairingDim_eq_one_iff

/--
info: def Obelisk.Sandwich.isingN : Nat → Nat → Nat → Nat :=
fun (x x_1 x_2 : Nat) =>
  match x, x_1, x_2 with
  | 0, b, c => if b = c then 1 else 0
  | a, 0, c => if a = c then 1 else 0
  | 1, 1, c => if c = 0 ∨ c = 2 then 1 else 0
  | 1, 2, c => if c = 1 then 1 else 0
  | 2, 1, c => if c = 1 then 1 else 0
  | 2, 2, c => if c = 0 then 1 else 0
  | x, x_3, x_4 => 0
-/
#guard_msgs in
#print Obelisk.Sandwich.isingN

/--
info: def Obelisk.Sandwich.ising : Obelisk.Sandwich.FusionRules :=
{ rank := 2, N := Obelisk.Sandwich.isingN, dual := id, unit_once := Obelisk.Sandwich.ising._proof_2 }
-/
#guard_msgs in
#print Obelisk.Sandwich.ising

/--
info: 'Obelisk.Sandwich.ising_pairingDims' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Sandwich.ising_pairingDims

/--
info: Obelisk.Sandwich.ising_pairingDims :
  Obelisk.Sandwich.ising.pairingDim 0 = 1 ∧
    Obelisk.Sandwich.ising.pairingDim 1 = 2 ∧ Obelisk.Sandwich.ising.pairingDim 2 = 1
-/
#guard_msgs in
#check Obelisk.Sandwich.ising_pairingDims

/--
info: 'Obelisk.Sandwich.ising_sigma_not_invertible' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Sandwich.ising_sigma_not_invertible

/--
info: Obelisk.Sandwich.ising_sigma_not_invertible : ¬Obelisk.Sandwich.ising.Invertible 1
-/
#guard_msgs in
#check Obelisk.Sandwich.ising_sigma_not_invertible

/--
info: 'Obelisk.Sandwich.ising_psi_invertible' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Sandwich.ising_psi_invertible

/--
info: Obelisk.Sandwich.ising_psi_invertible : Obelisk.Sandwich.ising.Invertible 2
-/
#guard_msgs in
#check Obelisk.Sandwich.ising_psi_invertible

/-! ## Obelisk.Readings.NonInvertibility — `Obelisk/Readings/NonInvertibility.lean` -/

/--
info: structure Obelisk.Sandwich.FusionRules : Type
number of parameters: 0
fields:
  Obelisk.Sandwich.FusionRules.rank : Nat
  Obelisk.Sandwich.FusionRules.N : Nat → Nat → Nat → Nat
  Obelisk.Sandwich.FusionRules.dual : Nat → Nat
  Obelisk.Sandwich.FusionRules.unit_once : ∀ (a : Nat), a ≤ self.rank → self.N a (self.dual a) 0 = 1
constructor:
  Obelisk.Sandwich.FusionRules.mk (rank : Nat) (N : Nat → Nat → Nat → Nat) (dual : Nat → Nat)
    (unit_once : ∀ (a : Nat), a ≤ rank → N a (dual a) 0 = 1) : Obelisk.Sandwich.FusionRules
-/
#guard_msgs in
#print Obelisk.Sandwich.FusionRules
