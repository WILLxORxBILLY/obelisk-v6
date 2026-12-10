import Obelisk.Readings.SmoothFold

/-! # Guard entries for `Obelisk.Readings.SmoothFold`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/SmoothFold.lean` -/

/--
info: def Obelisk.squaredFoldDifference : (Nat → Nat → Rat) → Nat → Nat → Rat :=
fun (c : Nat → Nat → Rat) (i j : Nat) => 2 * (c i (j + 1) - c (i + 1) j)
-/
#guard_msgs in
#print Obelisk.squaredFoldDifference

/--
info: 'Obelisk.squared_fold_kernel_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.squared_fold_kernel_iff

/--
info: Obelisk.squared_fold_kernel_iff (c : Nat → Nat → Rat) :
  (∀ (i j : Nat), Obelisk.squaredFoldDifference c i j = 0) ↔ ∀ (i j : Nat), c i j = c (i + j) 0
-/
#guard_msgs in
#check Obelisk.squared_fold_kernel_iff

/--
info: def Obelisk.foldHomogeneous : (Nat → Nat → Rat) → Rat → Rat → Nat → Nat → Nat → Rat :=
fun (c : Nat → Nat → Rat) (u v : Rat) (x x_1 x_2 : Nat) =>
  Nat.brecOn (motive := fun (x : Nat) => Nat → Nat → Rat) x (Obelisk.foldHomogeneous._f c u v) x_1 x_2
-/
#guard_msgs in
#print Obelisk.foldHomogeneous

/--
info: 'Obelisk.smooth_fold_layer_sqDistApex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.smooth_fold_layer_sqDistApex

/--
info: Obelisk.smooth_fold_layer_sqDistApex {Θ : Type} (p : Obelisk.Pt Rat Θ) (c : Nat → Nat → Rat)
  (safe : ∀ (i j : Nat), Obelisk.squaredFoldDifference c i j = 0) (k i j : Nat) :
  Obelisk.foldHomogeneous c ((1 - p.h) ^ 2) (p.r ^ 2) k i j = c (i + j + k) 0 * Obelisk.sqDistApex p ^ k
-/
#guard_msgs in
#check Obelisk.smooth_fold_layer_sqDistApex

/--
info: 'Obelisk.smooth_fold_axis_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.smooth_fold_axis_balance

/--
info: Obelisk.smooth_fold_axis_balance (y slope curvature : Rat) :
  2 * slope + (2 * slope + 4 * y ^ 2 * curvature) + 2 * slope = 4 * slope + (2 * slope + 4 * y ^ 2 * curvature)
-/
#guard_msgs in
#check Obelisk.smooth_fold_axis_balance
