import Obelisk.Readings.Dynamics.Switching

/-! # Guard entries for `Obelisk.Readings.Dynamics.Switching`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Dynamics.Switching — `core/Obelisk/Readings/Dynamics/Switching.lean` -/

/--
info: def Obelisk.Readings.Dynamics.Switching.linksAt : Nat → Nat :=
fun (v : Nat) => if v = 0 then 7 else if v = 1 then 25 else if v = 2 then 42 else 52
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Switching.linksAt

/--
info: def Obelisk.Readings.Dynamics.Switching.flipAt : Nat → Nat → Nat :=
fun (v j : Nat) => j ^^^ Obelisk.Readings.Dynamics.Switching.linksAt v
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Switching.flipAt

/--
info: def Obelisk.Readings.Dynamics.Switching.flipSet : Nat → Nat :=
fun (g : Nat) =>
  (((if g % 2 = 1 then 7 else 0) ^^^ if g / 2 % 2 = 1 then 25 else 0) ^^^ if g / 4 % 2 = 1 then 42 else 0) ^^^
    if g / 8 % 2 = 1 then 52 else 0
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Switching.flipSet

/--
info: def Obelisk.Readings.Dynamics.Switching.loops : Nat → Nat :=
fun (j : Nat) =>
  (Obelisk.Readings.Dynamics.Switching.bit✝ j 0 + Obelisk.Readings.Dynamics.Switching.bit✝ j 3 +
          Obelisk.Readings.Dynamics.Switching.bit✝ j 1) %
        2 +
      2 *
        ((Obelisk.Readings.Dynamics.Switching.bit✝ j 0 + Obelisk.Readings.Dynamics.Switching.bit✝ j 4 +
            Obelisk.Readings.Dynamics.Switching.bit✝ j 2) %
          2) +
    4 *
      ((Obelisk.Readings.Dynamics.Switching.bit✝ j 1 + Obelisk.Readings.Dynamics.Switching.bit✝ j 5 +
          Obelisk.Readings.Dynamics.Switching.bit✝ j 2) %
        2)
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Switching.loops

/--
info: 'Obelisk.Readings.Dynamics.Switching.flip_keeps' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Switching.flip_keeps

/--
info: Obelisk.Readings.Dynamics.Switching.flip_keeps (v : Nat) :
  v < 4 →
    ∀ (j : Nat),
      j < 64 →
        Obelisk.Readings.Dynamics.Switching.loops (Obelisk.Readings.Dynamics.Switching.flipAt v j) =
          Obelisk.Readings.Dynamics.Switching.loops j
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Switching.flip_keeps

/--
info: def Obelisk.Readings.Dynamics.Switching.loopRep : Nat → Nat :=
fun (k : Nat) => 8 * (k % 2) + 16 * (k / 2 % 2) + 32 * (k / 4 % 2)
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Switching.loopRep

/--
info: 'Obelisk.Readings.Dynamics.Switching.loopRep_loops' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Switching.loopRep_loops

/--
info: Obelisk.Readings.Dynamics.Switching.loopRep_loops (k : Nat) :
  k < 8 → Obelisk.Readings.Dynamics.Switching.loops (Obelisk.Readings.Dynamics.Switching.loopRep k) = k
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Switching.loopRep_loops

/--
info: 'Obelisk.Readings.Dynamics.Switching.to_rep' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Switching.to_rep

/--
info: Obelisk.Readings.Dynamics.Switching.to_rep (j : Nat) :
  j < 64 →
    ∃ (g : Nat),
      g < 16 ∧
        j ^^^ Obelisk.Readings.Dynamics.Switching.flipSet g =
          Obelisk.Readings.Dynamics.Switching.loopRep (Obelisk.Readings.Dynamics.Switching.loops j)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Switching.to_rep

/--
info: 'Obelisk.Readings.Dynamics.Switching.loops_complete' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Switching.loops_complete

/--
info: Obelisk.Readings.Dynamics.Switching.loops_complete (j j' : Nat) (hj : j < 64) (hj' : j' < 64) :
  Obelisk.Readings.Dynamics.Switching.loops j = Obelisk.Readings.Dynamics.Switching.loops j' ↔
    ∃ (g : Nat), g < 16 ∧ j' = j ^^^ Obelisk.Readings.Dynamics.Switching.flipSet g
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Switching.loops_complete

/--
info: 'Obelisk.Readings.Dynamics.Switching.loops_count' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Switching.loops_count

/--
info: Obelisk.Readings.Dynamics.Switching.loops_count :
  Obelisk.Readings.Dynamics.Consolidation.countValues 64 Obelisk.Readings.Dynamics.Switching.loops = 8
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Switching.loops_count

/--
info: 'Obelisk.Readings.Dynamics.Switching.memory_bound' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Switching.memory_bound

/--
info: Obelisk.Readings.Dynamics.Switching.memory_bound (q : Nat → Nat)
  (hq :
    ∀ (j j' : Nat),
      j < 64 →
        j' < 64 →
          q j = q j' → Obelisk.Readings.Dynamics.Switching.loops j = Obelisk.Readings.Dynamics.Switching.loops j')
  (k k' : Nat) :
  k < 8 →
    k' < 8 →
      k ≠ k' → q (Obelisk.Readings.Dynamics.Switching.loopRep k) ≠ q (Obelisk.Readings.Dynamics.Switching.loopRep k')
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Switching.memory_bound

/--
info: def Obelisk.Readings.Dynamics.Switching.count : Nat → Nat :=
fun (j : Nat) => j % 2 + j / 2 % 2
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Switching.count

/--
info: def Obelisk.Readings.Dynamics.Switching.swapAgents : Nat → Nat :=
fun (j : Nat) => 2 * (j % 2) + j / 2 % 2
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Switching.swapAgents

/--
info: def Obelisk.Readings.Dynamics.Switching.toggleBoth : Nat → Nat :=
fun (j : Nat) => j ^^^ 3
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Switching.toggleBoth

/--
info: def Obelisk.Readings.Dynamics.Switching.toggleOne : Nat → Nat :=
fun (j : Nat) => j ^^^ 1
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Switching.toggleOne

/--
info: 'Obelisk.Readings.Dynamics.Switching.swap_descends' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Switching.swap_descends

/--
info: Obelisk.Readings.Dynamics.Switching.swap_descends :
  Obelisk.Readings.Dynamics.Observed.Descends 4 Obelisk.Readings.Dynamics.Switching.count
    Obelisk.Readings.Dynamics.Switching.swapAgents
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Switching.swap_descends

/--
info: 'Obelisk.Readings.Dynamics.Switching.toggleBoth_descends' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Switching.toggleBoth_descends

/--
info: Obelisk.Readings.Dynamics.Switching.toggleBoth_descends :
  Obelisk.Readings.Dynamics.Observed.Descends 4 Obelisk.Readings.Dynamics.Switching.count
    Obelisk.Readings.Dynamics.Switching.toggleBoth
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Switching.toggleBoth_descends

/--
info: 'Obelisk.Readings.Dynamics.Switching.toggleOne_not_descends' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Switching.toggleOne_not_descends

/--
info: Obelisk.Readings.Dynamics.Switching.toggleOne_not_descends :
  ¬Obelisk.Readings.Dynamics.Observed.Descends 4 Obelisk.Readings.Dynamics.Switching.count
      Obelisk.Readings.Dynamics.Switching.toggleOne
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Switching.toggleOne_not_descends
