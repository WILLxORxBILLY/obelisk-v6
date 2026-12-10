import Obelisk.Readings.Dynamics.Consolidation

/-! # Guard entries for `Obelisk.Readings.Dynamics.Consolidation`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Dynamics.Consolidation — `core/Obelisk/Readings/Dynamics/Consolidation.lean` -/

/--
info: 'Obelisk.Readings.Dynamics.Consolidation.steps_lt' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Consolidation.steps_lt

/--
info: Obelisk.Readings.Dynamics.Consolidation.steps_lt (N : Nat) (T : Nat → Nat) (hT : ∀ (j : Nat), j < N → T j < N)
  (k j : Nat) (hj : j < N) : Obelisk.Readings.Dynamics.Observed.steps T k j < N
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Consolidation.steps_lt

/--
info: 'Obelisk.Readings.Dynamics.Consolidation.closed_refines_orbit' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Consolidation.closed_refines_orbit

/--
info: Obelisk.Readings.Dynamics.Consolidation.closed_refines_orbit (N : Nat) (q q' T : Nat → Nat)
  (hT : ∀ (j : Nat), j < N → T j < N) (href : ∀ (j j' : Nat), j < N → j' < N → q' j = q' j' → q j = q j')
  (hD : Obelisk.Readings.Dynamics.Observed.Descends N q' T) (k j j' : Nat) :
  j < N →
    j' < N →
      q' j = q' j' →
        q (Obelisk.Readings.Dynamics.Observed.steps T k j) = q (Obelisk.Readings.Dynamics.Observed.steps T k j')
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Consolidation.closed_refines_orbit

/--
info: def Obelisk.Readings.Dynamics.Consolidation.refl : Nat → Nat → Nat :=
fun (x y : Nat) => (2 * x + 4 - y % 4) % 4
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Consolidation.refl

/--
info: def Obelisk.Readings.Dynamics.Consolidation.braid : Nat → Nat :=
fun (j : Nat) => 4 * Obelisk.Readings.Dynamics.Consolidation.refl (j / 4) (j % 4) + j / 4
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Consolidation.braid

/--
info: def Obelisk.Readings.Dynamics.Consolidation.mark0 : Nat → Nat :=
fun (a : Nat) => if a = 0 ∨ a = 3 then 1 else 0
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Consolidation.mark0

/--
info: def Obelisk.Readings.Dynamics.Consolidation.mark1 : Nat → Nat :=
fun (a : Nat) => if a = 2 ∨ a = 3 then 1 else 0
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Consolidation.mark1

/--
info: def Obelisk.Readings.Dynamics.Consolidation.rails : Nat → Nat :=
fun (j : Nat) =>
  3 * (Obelisk.Readings.Dynamics.Consolidation.mark0 (j / 4) + Obelisk.Readings.Dynamics.Consolidation.mark0 (j % 4)) +
    (Obelisk.Readings.Dynamics.Consolidation.mark1 (j / 4) + Obelisk.Readings.Dynamics.Consolidation.mark1 (j % 4))
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Consolidation.rails

/--
info: def Obelisk.Readings.Dynamics.Consolidation.countValues : Nat → (Nat → Nat) → Nat :=
fun (n : Nat) (f : Nat → Nat) => (List.map f (List.range n)).eraseDups.length
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Consolidation.countValues

/--
info: 'Obelisk.Readings.Dynamics.Consolidation.rails_count' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Consolidation.rails_count

/--
info: Obelisk.Readings.Dynamics.Consolidation.rails_count :
  Obelisk.Readings.Dynamics.Consolidation.countValues 16 Obelisk.Readings.Dynamics.Consolidation.rails = 9
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Consolidation.rails_count

/--
info: 'Obelisk.Readings.Dynamics.Consolidation.braid_lt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Consolidation.braid_lt

/--
info: Obelisk.Readings.Dynamics.Consolidation.braid_lt (j : Nat) :
  j < 16 → Obelisk.Readings.Dynamics.Consolidation.braid j < 16
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Consolidation.braid_lt

/--
info: 'Obelisk.Readings.Dynamics.Consolidation.braid_order' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Consolidation.braid_order

/--
info: Obelisk.Readings.Dynamics.Consolidation.braid_order :
  (∀ (j : Nat),
      j < 16 →
        Obelisk.Readings.Dynamics.Consolidation.braid
            (Obelisk.Readings.Dynamics.Consolidation.braid
              (Obelisk.Readings.Dynamics.Consolidation.braid (Obelisk.Readings.Dynamics.Consolidation.braid j))) =
          j) ∧
    Obelisk.Readings.Dynamics.Consolidation.braid (Obelisk.Readings.Dynamics.Consolidation.braid 1) ≠ 1
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Consolidation.braid_order

/--
info: 'Obelisk.Readings.Dynamics.Consolidation.twist_descends' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Consolidation.twist_descends

/--
info: Obelisk.Readings.Dynamics.Consolidation.twist_descends :
  Obelisk.Readings.Dynamics.Observed.Descends 16 Obelisk.Readings.Dynamics.Consolidation.rails fun (j : Nat) =>
    Obelisk.Readings.Dynamics.Consolidation.braid (Obelisk.Readings.Dynamics.Consolidation.braid j)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Consolidation.twist_descends

/--
info: 'Obelisk.Readings.Dynamics.Consolidation.braid_not_descends' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Consolidation.braid_not_descends

/--
info: Obelisk.Readings.Dynamics.Consolidation.braid_not_descends :
  ¬Obelisk.Readings.Dynamics.Observed.Descends 16 Obelisk.Readings.Dynamics.Consolidation.rails
      Obelisk.Readings.Dynamics.Consolidation.braid
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Consolidation.braid_not_descends

/--
info: def Obelisk.Readings.Dynamics.Consolidation.orbitRead : Nat → Nat :=
fun (j : Nat) =>
  Obelisk.Readings.Dynamics.Consolidation.rails j +
    9 *
      (Obelisk.Readings.Dynamics.Consolidation.rails (Obelisk.Readings.Dynamics.Consolidation.braid j) +
        9 *
          (Obelisk.Readings.Dynamics.Consolidation.rails
              (Obelisk.Readings.Dynamics.Consolidation.braid (Obelisk.Readings.Dynamics.Consolidation.braid j)) +
            9 *
              Obelisk.Readings.Dynamics.Consolidation.rails
                (Obelisk.Readings.Dynamics.Consolidation.braid
                  (Obelisk.Readings.Dynamics.Consolidation.braid (Obelisk.Readings.Dynamics.Consolidation.braid j)))))
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Consolidation.orbitRead

/--
info: 'Obelisk.Readings.Dynamics.Consolidation.orbit_count' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Consolidation.orbit_count

/--
info: Obelisk.Readings.Dynamics.Consolidation.orbit_count :
  Obelisk.Readings.Dynamics.Consolidation.countValues 16 Obelisk.Readings.Dynamics.Consolidation.orbitRead = 13
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Consolidation.orbit_count

/--
info: 'Obelisk.Readings.Dynamics.Consolidation.orbit_descends' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Consolidation.orbit_descends

/--
info: Obelisk.Readings.Dynamics.Consolidation.orbit_descends :
  Obelisk.Readings.Dynamics.Observed.Descends 16 Obelisk.Readings.Dynamics.Consolidation.orbitRead
    Obelisk.Readings.Dynamics.Consolidation.braid
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Consolidation.orbit_descends

/--
info: 'Obelisk.Readings.Dynamics.Consolidation.orbit_refines' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Consolidation.orbit_refines

/--
info: Obelisk.Readings.Dynamics.Consolidation.orbit_refines (j j' : Nat) :
  j < 16 →
    j' < 16 →
      Obelisk.Readings.Dynamics.Consolidation.orbitRead j = Obelisk.Readings.Dynamics.Consolidation.orbitRead j' →
        Obelisk.Readings.Dynamics.Consolidation.rails j = Obelisk.Readings.Dynamics.Consolidation.rails j'
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Consolidation.orbit_refines

/--
info: 'Obelisk.Readings.Dynamics.Consolidation.coarsest_closed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Consolidation.coarsest_closed

/--
info: Obelisk.Readings.Dynamics.Consolidation.coarsest_closed (q' : Nat → Nat)
  (href :
    ∀ (j j' : Nat),
      j < 16 →
        j' < 16 →
          q' j = q' j' →
            Obelisk.Readings.Dynamics.Consolidation.rails j = Obelisk.Readings.Dynamics.Consolidation.rails j')
  (hD : Obelisk.Readings.Dynamics.Observed.Descends 16 q' Obelisk.Readings.Dynamics.Consolidation.braid) (j j' : Nat) :
  j < 16 →
    j' < 16 →
      q' j = q' j' →
        Obelisk.Readings.Dynamics.Consolidation.orbitRead j = Obelisk.Readings.Dynamics.Consolidation.orbitRead j'
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Consolidation.coarsest_closed

/--
info: def Obelisk.Readings.Dynamics.Consolidation.edgesAt : Nat → Nat :=
fun (v : Nat) => if v = 0 then 5 else if v = 1 then 3 else 6
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Consolidation.edgesAt

/--
info: def Obelisk.Readings.Dynamics.Consolidation.gauge : Nat → Nat → Nat :=
fun (v j : Nat) => j ^^^ Obelisk.Readings.Dynamics.Consolidation.edgesAt v
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Consolidation.gauge

/--
info: def Obelisk.Readings.Dynamics.Consolidation.holonomy : Nat → Nat :=
fun (j : Nat) => (j % 2 + j / 2 % 2 + j / 4 % 2) % 2
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Consolidation.holonomy

/--
info: 'Obelisk.Readings.Dynamics.Consolidation.gauge_lt' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Consolidation.gauge_lt

/--
info: Obelisk.Readings.Dynamics.Consolidation.gauge_lt (v : Nat) :
  v < 3 → ∀ (j : Nat), j < 8 → Obelisk.Readings.Dynamics.Consolidation.gauge v j < 8
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Consolidation.gauge_lt

/--
info: 'Obelisk.Readings.Dynamics.Consolidation.gauge_keeps' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Consolidation.gauge_keeps

/--
info: Obelisk.Readings.Dynamics.Consolidation.gauge_keeps (v : Nat) :
  v < 3 →
    ∀ (j : Nat),
      j < 8 →
        Obelisk.Readings.Dynamics.Consolidation.holonomy (Obelisk.Readings.Dynamics.Consolidation.gauge v j) =
          Obelisk.Readings.Dynamics.Consolidation.holonomy j
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Consolidation.gauge_keeps

/--
info: 'Obelisk.Readings.Dynamics.Consolidation.gauge_orbits' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Consolidation.gauge_orbits

/--
info: Obelisk.Readings.Dynamics.Consolidation.gauge_orbits (j j' : Nat) :
  j < 8 →
    j' < 8 →
      (Obelisk.Readings.Dynamics.Consolidation.holonomy j = Obelisk.Readings.Dynamics.Consolidation.holonomy j' ↔
        j = j' ∨ ∃ (v : Nat), v < 3 ∧ j' = Obelisk.Readings.Dynamics.Consolidation.gauge v j)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Consolidation.gauge_orbits

/--
info: def Obelisk.Readings.Dynamics.Consolidation.walk : Obelisk.Readings.Dynamics.ChanceTable :=
fun (i j : Nat) =>
  if j < 8 then
    (((if i = Obelisk.Readings.Dynamics.Consolidation.gauge 0 j then 1 else 0) +
          if i = Obelisk.Readings.Dynamics.Consolidation.gauge 1 j then 1 else 0) +
        if i = Obelisk.Readings.Dynamics.Consolidation.gauge 2 j then 1 else 0) /
      3
  else 0
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Consolidation.walk

/--
info: 'Obelisk.Readings.Dynamics.Consolidation.walk_blockMass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Consolidation.walk_blockMass

/--
info: Obelisk.Readings.Dynamics.Consolidation.walk_blockMass (b j : Nat) (hj : j < 8) :
  Obelisk.Readings.Dynamics.blockMass 8 Obelisk.Readings.Dynamics.Consolidation.holonomy
      Obelisk.Readings.Dynamics.Consolidation.walk b j =
    if Obelisk.Readings.Dynamics.Consolidation.holonomy j = b then 1 else 0
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Consolidation.walk_blockMass

/--
info: 'Obelisk.Readings.Dynamics.Consolidation.walk_lumpable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Consolidation.walk_lumpable

/--
info: Obelisk.Readings.Dynamics.Consolidation.walk_lumpable :
  Obelisk.Readings.Dynamics.Lumpable 8 Obelisk.Readings.Dynamics.Consolidation.holonomy
    Obelisk.Readings.Dynamics.Consolidation.walk
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Consolidation.walk_lumpable

/--
info: 'Obelisk.Readings.Dynamics.Consolidation.walk_keeps_holonomy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Consolidation.walk_keeps_holonomy

/--
info: Obelisk.Readings.Dynamics.Consolidation.walk_keeps_holonomy (j : Nat) (hj : j < 8) :
  Obelisk.Readings.Dynamics.blockMass 8 Obelisk.Readings.Dynamics.Consolidation.holonomy
        Obelisk.Readings.Dynamics.Consolidation.walk (Obelisk.Readings.Dynamics.Consolidation.holonomy j) j =
      1 ∧
    ∀ (b : Nat),
      b ≠ Obelisk.Readings.Dynamics.Consolidation.holonomy j →
        Obelisk.Readings.Dynamics.blockMass 8 Obelisk.Readings.Dynamics.Consolidation.holonomy
            Obelisk.Readings.Dynamics.Consolidation.walk b j =
          0
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Consolidation.walk_keeps_holonomy

/--
info: 'Obelisk.Readings.Dynamics.Consolidation.walk_stochastic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Consolidation.walk_stochastic

/--
info: Obelisk.Readings.Dynamics.Consolidation.walk_stochastic :
  Obelisk.Readings.Dynamics.Stochastic 8 Obelisk.Readings.Dynamics.Consolidation.walk
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Consolidation.walk_stochastic
