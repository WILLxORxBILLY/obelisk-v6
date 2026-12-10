import Obelisk.Readings.Dynamics.Lumpable

/-! # Guard entries for `Obelisk.Readings.Dynamics.Lumpable`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Dynamics.Lumpable — `Obelisk/Readings/Dynamics/Lumpable.lean` -/

/--
info: def Obelisk.Readings.Dynamics.blockMass : Nat → (Nat → Nat) → Obelisk.Readings.Dynamics.ChanceTable → Nat → Nat → Rat :=
fun (N : Nat) (q : Nat → Nat) (K : Obelisk.Readings.Dynamics.ChanceTable) (b j : Nat) =>
  Obelisk.sumTo N fun (i : Nat) => if q i = b then K i j else 0
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.blockMass

/--
info: def Obelisk.Readings.Dynamics.Lumpable : Nat → (Nat → Nat) → Obelisk.Readings.Dynamics.ChanceTable → Prop :=
fun (N : Nat) (q : Nat → Nat) (K : Obelisk.Readings.Dynamics.ChanceTable) =>
  ∀ (b j j' : Nat),
    j < N →
      j' < N →
        q j = q j' → Obelisk.Readings.Dynamics.blockMass N q K b j = Obelisk.Readings.Dynamics.blockMass N q K b j'
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Lumpable

/--
info: def Obelisk.Readings.Dynamics.pool : Nat → (Nat → Nat) → (Nat → Rat) → Nat → Rat :=
fun (N : Nat) (q : Nat → Nat) (p : Nat → Rat) (c : Nat) => Obelisk.sumTo N fun (j : Nat) => if q j = c then p j else 0
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.pool

/--
info: def Obelisk.Readings.Dynamics.stepV : Nat → Obelisk.Readings.Dynamics.ChanceTable → (Nat → Rat) → Nat → Rat :=
fun (N : Nat) (K : Obelisk.Readings.Dynamics.ChanceTable) (p : Nat → Rat) (i : Nat) =>
  Obelisk.sumTo N fun (j : Nat) => K i j * p j
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.stepV

/--
info: def Obelisk.Readings.Dynamics.Closes : Nat → Nat → (Nat → Nat) → Obelisk.Readings.Dynamics.ChanceTable → Prop :=
fun (N B : Nat) (q : Nat → Nat) (K : Obelisk.Readings.Dynamics.ChanceTable) =>
  ∃ (M : Obelisk.Readings.Dynamics.ChanceTable),
    ∀ (p : Nat → Rat) (b : Nat),
      b < B →
        Obelisk.Readings.Dynamics.pool N q (Obelisk.Readings.Dynamics.stepV N K p) b =
          Obelisk.sumTo B fun (c : Nat) => M b c * Obelisk.Readings.Dynamics.pool N q p c
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Closes

/--
info: def Obelisk.Readings.Dynamics.unitAt : Nat → Nat → Rat :=
fun (j i : Nat) => if i = j then 1 else 0
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.unitAt

/--
info: 'Obelisk.Readings.Dynamics.stepV_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.stepV_unit

/--
info: Obelisk.Readings.Dynamics.stepV_unit (N : Nat) (K : Obelisk.Readings.Dynamics.ChanceTable) (j : Nat) (hj : j < N)
  (i : Nat) : Obelisk.Readings.Dynamics.stepV N K (Obelisk.Readings.Dynamics.unitAt j) i = K i j
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.stepV_unit

/--
info: 'Obelisk.Readings.Dynamics.pool_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.pool_unit

/--
info: Obelisk.Readings.Dynamics.pool_unit (N : Nat) (q : Nat → Nat) (j : Nat) (hj : j < N) (c : Nat) :
  Obelisk.Readings.Dynamics.pool N q (Obelisk.Readings.Dynamics.unitAt j) c = if q j = c then 1 else 0
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.pool_unit

/--
info: 'Obelisk.Readings.Dynamics.sum_blocks_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.sum_blocks_single

/--
info: Obelisk.Readings.Dynamics.sum_blocks_single (B : Nat) (f : Nat → Rat) (c₀ : Nat) (hc : c₀ < B) (x : Rat) :
  (Obelisk.sumTo B fun (c : Nat) => if c₀ = c then f c * x else 0) = f c₀ * x
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.sum_blocks_single

/--
info: 'Obelisk.Readings.Dynamics.lumpable_iff_closes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.lumpable_iff_closes

/--
info: Obelisk.Readings.Dynamics.lumpable_iff_closes (N B : Nat) (q : Nat → Nat) (K : Obelisk.Readings.Dynamics.ChanceTable)
  (hq : ∀ (j : Nat), j < N → q j < B) :
  Obelisk.Readings.Dynamics.Lumpable N q K ↔ Obelisk.Readings.Dynamics.Closes N B q K
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.lumpable_iff_closes
