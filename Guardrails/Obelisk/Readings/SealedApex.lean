import Obelisk.Readings.SealedApex

/-! # Guard entries for `Obelisk.Readings.SealedApex`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/SealedApex.lean` -/

/--
info: def Obelisk.SealedApex.mode : {α : Type} → [Lean.Grind.Field α] → α → α → α → α :=
fun {α : Type} [Lean.Grind.Field α] (x _y z : α) => x * z
-/
#guard_msgs in
#print Obelisk.SealedApex.mode

/--
info: def Obelisk.SealedApex.wall : {α : Type} → [Lean.Grind.Field α] → α → α → α → α → α :=
fun {α : Type} [Lean.Grind.Field α] (k x y z : α) => x * x + y * y - k * k * z * z
-/
#guard_msgs in
#print Obelisk.SealedApex.wall

/--
info: def Obelisk.SealedApex.linearPart : {α : Type} → [Lean.Grind.Field α] → (α → α) → α :=
fun {α : Type} [Lean.Grind.Field α] (p : α → α) => (p 1 - p (-1)) / 2
-/
#guard_msgs in
#print Obelisk.SealedApex.linearPart

/--
info: def Obelisk.SealedApex.secondPart : {α : Type} → [Lean.Grind.Field α] → (α → α) → α :=
fun {α : Type} [Lean.Grind.Field α] (p : α → α) => p 1 - 2 * p 0 + p (-1)
-/
#guard_msgs in
#print Obelisk.SealedApex.secondPart

/--
info: 'Obelisk.SealedApex.harmonic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedApex.harmonic

/--
info: Obelisk.SealedApex.harmonic {α : Type} [Lean.Grind.Field α] (x y z : α) :
  (((Obelisk.SealedApex.secondPart fun (t : α) => Obelisk.SealedApex.mode (x + t) y z) +
        Obelisk.SealedApex.secondPart fun (t : α) => Obelisk.SealedApex.mode x (y + t) z) +
      Obelisk.SealedApex.secondPart fun (t : α) => Obelisk.SealedApex.mode x y (z + t)) =
    0
-/
#guard_msgs in
#check Obelisk.SealedApex.harmonic

/--
info: def Obelisk.SealedApex.flux : {α : Type} → [Lean.Grind.Field α] → α → α → α → α → α :=
fun {α : Type} [Lean.Grind.Field α] (k x y z : α) =>
  (((Obelisk.SealedApex.linearPart fun (t : α) => Obelisk.SealedApex.mode (x + t) y z) *
        Obelisk.SealedApex.linearPart fun (t : α) => Obelisk.SealedApex.wall k (x + t) y z) +
      (Obelisk.SealedApex.linearPart fun (t : α) => Obelisk.SealedApex.mode x (y + t) z) *
        Obelisk.SealedApex.linearPart fun (t : α) => Obelisk.SealedApex.wall k x (y + t) z) +
    (Obelisk.SealedApex.linearPart fun (t : α) => Obelisk.SealedApex.mode x y (z + t)) *
      Obelisk.SealedApex.linearPart fun (t : α) => Obelisk.SealedApex.wall k x y (z + t)
-/
#guard_msgs in
#print Obelisk.SealedApex.flux

/--
info: 'Obelisk.SealedApex.quadratic_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedApex.quadratic_coefficients

/--
info: Obelisk.SealedApex.quadratic_coefficients {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (a b c : α) :
  (Obelisk.SealedApex.linearPart fun (t : α) => a + b * t + c * t * t) = b ∧
    (Obelisk.SealedApex.secondPart fun (t : α) => a + b * t + c * t * t) = 2 * c
-/
#guard_msgs in
#check Obelisk.SealedApex.quadratic_coefficients

/--
info: 'Obelisk.SealedApex.flux_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedApex.flux_value

/--
info: Obelisk.SealedApex.flux_value {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (k x y z : α) :
  Obelisk.SealedApex.flux k x y z = 2 * x * z * (1 - k * k)
-/
#guard_msgs in
#check Obelisk.SealedApex.flux_value

/--
info: 'Obelisk.SealedApex.sealed_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedApex.sealed_iff

/--
info: Obelisk.SealedApex.sealed_iff {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (k : α) (hk : 0 < k) :
  (∀ (x y z : α), 0 < z → Obelisk.SealedApex.wall k x y z = 0 → Obelisk.SealedApex.flux k x y z = 0) ↔ k * k = 1
-/
#guard_msgs in
#check Obelisk.SealedApex.sealed_iff

/--
info: def Obelisk.SealedApex.bulkRow : Rat → Rat → Rat → (Rat → Rat → Rat) → Rat :=
fun (tau r z : Rat) (u : Rat → Rat → Rat) =>
  tau * ((r - 1 / 2) * (u r z - u (r - 1) z) + (r + 1 / 2) * (u r z - u (r + 1) z)) +
      r * (2 * u r z - u r (z - 1) - u r (z + 1)) +
    tau * (r * u r z) / (r * r)
-/
#guard_msgs in
#print Obelisk.SealedApex.bulkRow

/--
info: def Obelisk.SealedApex.sealRow : Rat → Rat → Rat → (Rat → Rat → Rat) → Rat :=
fun (tau r volume : Rat) (u : Rat → Rat → Rat) =>
  tau * (r - 1 / 2) * (u r r - u (r - 1) r) + r * (u r r - u r (r + 1)) + tau * (volume * u r r) / (r * r)
-/
#guard_msgs in
#print Obelisk.SealedApex.sealRow

/--
info: 'Obelisk.SealedApex.bulk_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedApex.bulk_harmonic

/--
info: Obelisk.SealedApex.bulk_harmonic (tau r z : Rat) (hr : 0 < r) :
  (Obelisk.SealedApex.bulkRow tau r z fun (a b : Rat) => a * b) = 0
-/
#guard_msgs in
#check Obelisk.SealedApex.bulk_harmonic

/--
info: 'Obelisk.SealedApex.seal_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedApex.seal_residual

/--
info: Obelisk.SealedApex.seal_residual (tau r volume : Rat) (hr : 0 < r) :
  (Obelisk.SealedApex.sealRow tau r volume fun (a b : Rat) => a * b) = tau * ((r - 1 / 2) * r + volume) - r * r
-/
#guard_msgs in
#check Obelisk.SealedApex.seal_residual

/--
info: 'Obelisk.SealedApex.equal_half_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedApex.equal_half_diagonal

/--
info: Obelisk.SealedApex.equal_half_diagonal (tau r : Rat) (hr : 0 < r) :
  (Obelisk.SealedApex.sealRow tau r (r / 2) fun (a b : Rat) => a * b) = (tau - 1) * r * r
-/
#guard_msgs in
#check Obelisk.SealedApex.equal_half_diagonal

/--
info: 'Obelisk.SealedApex.triangle_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedApex.triangle_diagonal

/--
info: Obelisk.SealedApex.triangle_diagonal (r : Rat) (hr : 0 < r) :
  (Obelisk.SealedApex.sealRow 1 r (r / 2 - 1 / 12) fun (a b : Rat) => a * b) = -1 / 12
-/
#guard_msgs in
#check Obelisk.SealedApex.triangle_diagonal

/--
info: def Obelisk.SealedApex.interiorRow : Nat → Nat → Nat → Bool → (Rat → Rat → Rat) → Rat :=
fun (n i j : Nat) (triangle : Bool) (u : Rat → Rat → Rat) =>
  have r := (↑i : Rat) + 1 / 2;
  have z := (↑j : Rat) + 1 / 2;
  have row :=
    if i = j then Obelisk.SealedApex.sealRow 1 r (if triangle = true then r / 2 - 1 / 12 else r / 2) u
    else Obelisk.SealedApex.bulkRow 1 r z u;
  if j + 1 < n then row else row - r * (u r z - u r (z + 1))
-/
#guard_msgs in
#print Obelisk.SealedApex.interiorRow

/--
info: 'Obelisk.SealedApex.lattice_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedApex.lattice_harmonic

/--
info: Obelisk.SealedApex.lattice_harmonic (n i j : Nat) :
  i ≤ j → ∀ (away : j + 1 < n), (Obelisk.SealedApex.interiorRow n i j false fun (a b : Rat) => a * b) = 0
-/
#guard_msgs in
#check Obelisk.SealedApex.lattice_harmonic

/--
info: 'Obelisk.SealedApex.integrated_lattice_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedApex.integrated_lattice_residual

/--
info: Obelisk.SealedApex.integrated_lattice_residual (n i : Nat) (away : i + 1 < n) :
  (Obelisk.SealedApex.interiorRow n i i true fun (a b : Rat) => a * b) = -1 / 12
-/
#guard_msgs in
#check Obelisk.SealedApex.integrated_lattice_residual
