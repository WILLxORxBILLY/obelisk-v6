import Obelisk.Readings.Dynamics.FoldMemory

/-! # Guard entries for `Obelisk.Readings.Dynamics.FoldMemory`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Dynamics.FoldMemory — `Obelisk/Readings/Dynamics/FoldMemory.lean` -/

/--
info: 'Obelisk.Readings.Dynamics.FoldMemory.applyCols_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.FoldMemory.applyCols_unit

/--
info: Obelisk.Readings.Dynamics.FoldMemory.applyCols_unit (n : Nat)
  (col : Obelisk.Readings.ProductChannel.Side → Nat → Nat → Obelisk.Readings.ProductChannel.Vec)
  (s₀ : Obelisk.Readings.ProductChannel.Side) (i₀ j₀ : Nat) (h : Obelisk.Readings.ProductChannel.validSite n s₀ i₀ j₀) :
  Obelisk.Readings.ProductChannel.applyCols n col (Obelisk.Readings.ProductChannel.unitVec s₀ i₀ j₀) = col s₀ i₀ j₀
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.FoldMemory.applyCols_unit

/--
info: def Obelisk.Readings.Dynamics.FoldMemory.escape : Bool → Nat → Obelisk.Readings.ProductChannel.Side → Nat → Nat → Rat :=
fun (ring : Bool) (n : Nat) (s : Obelisk.Readings.ProductChannel.Side) (i j : Nat) =>
  -Obelisk.Readings.ProductChannel.colL0 ring n s i j s i j
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.FoldMemory.escape

/--
info: 'Obelisk.Readings.Dynamics.FoldMemory.cone_fibre01_rates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.FoldMemory.cone_fibre01_rates

/--
info: Obelisk.Readings.Dynamics.FoldMemory.cone_fibre01_rates (n : Nat) (hn : 3 ≤ n) :
  Obelisk.Readings.Dynamics.FoldMemory.escape true n Obelisk.Readings.ProductChannel.Side.I 0 1 = 4 ∧
    Obelisk.Readings.Dynamics.FoldMemory.escape true n Obelisk.Readings.ProductChannel.Side.E 1 0 = 3
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.FoldMemory.cone_fibre01_rates

/--
info: 'Obelisk.Readings.Dynamics.FoldMemory.cone_fibre01_rates_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.FoldMemory.cone_fibre01_rates_two

/--
info: Obelisk.Readings.Dynamics.FoldMemory.cone_fibre01_rates_two :
  Obelisk.Readings.Dynamics.FoldMemory.escape true 2 Obelisk.Readings.ProductChannel.Side.I 0 1 = 3 ∧
    Obelisk.Readings.Dynamics.FoldMemory.escape true 2 Obelisk.Readings.ProductChannel.Side.E 1 0 = 5 / 3
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.FoldMemory.cone_fibre01_rates_two

/--
info: 'Obelisk.Readings.Dynamics.FoldMemory.flat_fibre01_rates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.FoldMemory.flat_fibre01_rates

/--
info: Obelisk.Readings.Dynamics.FoldMemory.flat_fibre01_rates (n : Nat) (hn : 3 ≤ n) :
  Obelisk.Readings.Dynamics.FoldMemory.escape false n Obelisk.Readings.ProductChannel.Side.I 0 1 = 3 ∧
    Obelisk.Readings.Dynamics.FoldMemory.escape false n Obelisk.Readings.ProductChannel.Side.E 1 0 = 3
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.FoldMemory.flat_fibre01_rates

/--
info: 'Obelisk.Readings.Dynamics.FoldMemory.fibre01_unlinked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.FoldMemory.fibre01_unlinked

/--
info: Obelisk.Readings.Dynamics.FoldMemory.fibre01_unlinked (ring : Bool) (n : Nat) :
  Obelisk.Readings.ProductChannel.colL0 ring n Obelisk.Readings.ProductChannel.Side.E 1 0
        Obelisk.Readings.ProductChannel.Side.I 0 1 =
      0 ∧
    Obelisk.Readings.ProductChannel.colL0 ring n Obelisk.Readings.ProductChannel.Side.I 0 1
        Obelisk.Readings.ProductChannel.Side.E 1 0 =
      0
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.FoldMemory.fibre01_unlinked

/--
info: def Obelisk.Readings.Dynamics.FoldMemory.prep01 : Rat → Obelisk.Readings.ProductChannel.Vec :=
fun (w : Rat) =>
  Obelisk.Readings.ProductChannel.addVec
    (Obelisk.Readings.ProductChannel.scaleVec w
      (Obelisk.Readings.ProductChannel.unitVec Obelisk.Readings.ProductChannel.Side.I 0 1))
    (Obelisk.Readings.ProductChannel.scaleVec (1 - w)
      (Obelisk.Readings.ProductChannel.unitVec Obelisk.Readings.ProductChannel.Side.E 1 0))
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.FoldMemory.prep01

/--
info: 'Obelisk.Readings.Dynamics.FoldMemory.L0_prep01' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.FoldMemory.L0_prep01

/--
info: Obelisk.Readings.Dynamics.FoldMemory.L0_prep01 (ring : Bool) (n : Nat) (hn : 2 ≤ n) (w : Rat) :
  Obelisk.Readings.ProductChannel.L0 ring n (Obelisk.Readings.Dynamics.FoldMemory.prep01 w)
        Obelisk.Readings.ProductChannel.Side.I 0 1 =
      -w * Obelisk.Readings.Dynamics.FoldMemory.escape ring n Obelisk.Readings.ProductChannel.Side.I 0 1 ∧
    Obelisk.Readings.ProductChannel.L0 ring n (Obelisk.Readings.Dynamics.FoldMemory.prep01 w)
        Obelisk.Readings.ProductChannel.Side.E 1 0 =
      -(1 - w) * Obelisk.Readings.Dynamics.FoldMemory.escape ring n Obelisk.Readings.ProductChannel.Side.E 1 0
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.FoldMemory.L0_prep01

/--
info: def Obelisk.Readings.Dynamics.FoldMemory.FibreCondition : Bool → Nat → Rat → Rat → Prop :=
fun (ring : Bool) (n : Nat) (w q : Rat) =>
  Obelisk.Readings.ProductChannel.L0 ring n (Obelisk.Readings.Dynamics.FoldMemory.prep01 w)
        Obelisk.Readings.ProductChannel.Side.I 0 1 =
      q * w ∧
    Obelisk.Readings.ProductChannel.L0 ring n (Obelisk.Readings.Dynamics.FoldMemory.prep01 w)
        Obelisk.Readings.ProductChannel.Side.E 1 0 =
      q * (1 - w)
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.FoldMemory.FibreCondition

/--
info: 'Obelisk.Readings.Dynamics.FoldMemory.cone_fold_no_preparation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.FoldMemory.cone_fold_no_preparation

/--
info: Obelisk.Readings.Dynamics.FoldMemory.cone_fold_no_preparation (n : Nat) (hn : 3 ≤ n) (w : Rat) (hw0 : 0 < w)
  (hw1 : w < 1) : ¬∃ (q : Rat), Obelisk.Readings.Dynamics.FoldMemory.FibreCondition true n w q
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.FoldMemory.cone_fold_no_preparation

/--
info: 'Obelisk.Readings.Dynamics.FoldMemory.flat_fold_preparation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.FoldMemory.flat_fold_preparation

/--
info: Obelisk.Readings.Dynamics.FoldMemory.flat_fold_preparation (n : Nat) (hn : 3 ≤ n) (w : Rat) :
  Obelisk.Readings.Dynamics.FoldMemory.FibreCondition false n w (-3)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.FoldMemory.flat_fold_preparation
