import Obelisk.Plaquette

/-! # Guard entries for `Obelisk.Plaquette`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Pure gauge iff zero around every plaquette of cells — `Obelisk/Plaquette.lean` -/

/--
info: def Obelisk.Plaquette.Flat : Nat → Obelisk.EndpointKernel.Grid → Prop :=
fun (n : Nat) (f : Obelisk.EndpointKernel.Grid) =>
  ∀ (a b : Nat), a + 1 ≤ b → b + 1 < n → Obelisk.EndpointKernel.squareSum f a b = 0
-/
#guard_msgs in
#print Obelisk.Plaquette.Flat

/--
info: 'Obelisk.Plaquette.flat_iff_endpoint_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Plaquette.flat_iff_endpoint_sum

/--
info: Obelisk.Plaquette.flat_iff_endpoint_sum (n : Nat) (f : Obelisk.EndpointKernel.Grid) :
  Obelisk.Plaquette.Flat n f ↔ ∃ (F : Nat → Rat), ∃ (G : Nat → Rat), ∀ (a b : Nat), a ≤ b → b < n → f a b = F a + G b
-/
#guard_msgs in
#check Obelisk.Plaquette.flat_iff_endpoint_sum

/--
info: 'Obelisk.Plaquette.flat_iff_determined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Plaquette.flat_iff_determined

/--
info: Obelisk.Plaquette.flat_iff_determined (n : Nat) (f : Obelisk.EndpointKernel.Grid) :
  Obelisk.Plaquette.Flat n f ↔ Obelisk.EndpointKernel.determined n f
-/
#guard_msgs in
#check Obelisk.Plaquette.flat_iff_determined

/--
info: 'Obelisk.Plaquette.flat_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Plaquette.flat_count

/--
info: Obelisk.Plaquette.flat_count (n : Nat) :
  (∀ (a b : Nat), (a, b) ∈ Obelisk.EndpointKernel.corners n ↔ 0 < a ∧ a < b ∧ b < n) ∧
    2 * (Obelisk.EndpointKernel.corners n).length = (n - 1) * (n - 2)
-/
#guard_msgs in
#check Obelisk.Plaquette.flat_count
