import Obelisk.Readings.Dynamics.Observed

/-! # Guard entries for `Obelisk.Readings.Dynamics.Observed`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Dynamics.Observed — `core/Obelisk/Readings/Dynamics/Observed.lean` -/

/--
info: def Obelisk.Readings.Dynamics.Observed.hstep : Nat → Nat :=
fun (h : Nat) =>
  have x := h / 2;
  have k := h % 2;
  2 * ((x + (k + 1)) % 3) + (1 - k)
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Observed.hstep

/--
info: def Obelisk.Readings.Dynamics.Observed.hiddenT : Obelisk.Readings.Dynamics.ChanceTable :=
fun (i j : Nat) => if j < 6 ∧ i = Obelisk.Readings.Dynamics.Observed.hstep j then 1 else 0
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Observed.hiddenT

/--
info: def Obelisk.Readings.Dynamics.Observed.readX : Obelisk.Readings.Dynamics.ChanceTable :=
fun (x h : Nat) => if h < 6 ∧ h / 2 = x then 1 else 0
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Observed.readX

/--
info: def Obelisk.Readings.Dynamics.Observed.prepX : Obelisk.Readings.Dynamics.ChanceTable :=
fun (h x : Nat) => if h < 6 ∧ h / 2 = x then 1 / 2 else 0
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Observed.prepX

/--
info: def Obelisk.Readings.Dynamics.Observed.observed : Nat → Obelisk.Readings.Dynamics.ChanceTable :=
fun (t : Nat) =>
  Obelisk.Readings.Dynamics.tmul 6 Obelisk.Readings.Dynamics.Observed.readX
    (Obelisk.Readings.Dynamics.tmul 6 (Obelisk.Readings.Dynamics.iter 6 Obelisk.Readings.Dynamics.Observed.hiddenT t)
      Obelisk.Readings.Dynamics.Observed.prepX)
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Observed.observed

/--
info: def Obelisk.Readings.Dynamics.Observed.away : Obelisk.Readings.Dynamics.ChanceTable :=
fun (i j : Nat) => if i = j then 0 else 1 / 2
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Observed.away

/--
info: 'Obelisk.Readings.Dynamics.Observed.observed_tables' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Observed.observed_tables

/--
info: Obelisk.Readings.Dynamics.Observed.observed_tables :
  Obelisk.Readings.Dynamics.TEq 3 (Obelisk.Readings.Dynamics.Observed.observed 1)
      Obelisk.Readings.Dynamics.Observed.away ∧
    Obelisk.Readings.Dynamics.TEq 3 (Obelisk.Readings.Dynamics.Observed.observed 2) Obelisk.Readings.Dynamics.idT
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Observed.observed_tables

/--
info: 'Obelisk.Readings.Dynamics.Observed.hiddenT_stochastic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Observed.hiddenT_stochastic

/--
info: Obelisk.Readings.Dynamics.Observed.hiddenT_stochastic :
  Obelisk.Readings.Dynamics.Stochastic 6 Obelisk.Readings.Dynamics.Observed.hiddenT
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Observed.hiddenT_stochastic

/--
info: 'Obelisk.Readings.Dynamics.Observed.hidden_divisible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Observed.hidden_divisible

/--
info: Obelisk.Readings.Dynamics.Observed.hidden_divisible :
  Obelisk.Readings.Dynamics.Divisible 6 (Obelisk.Readings.Dynamics.iter 6 Obelisk.Readings.Dynamics.Observed.hiddenT)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Observed.hidden_divisible

/--
info: 'Obelisk.Readings.Dynamics.Observed.away_no_divider' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Observed.away_no_divider

/--
info: Obelisk.Readings.Dynamics.Observed.away_no_divider :
  ¬Obelisk.Readings.Dynamics.DividesFrom 3 Obelisk.Readings.Dynamics.Observed.away Obelisk.Readings.Dynamics.idT
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Observed.away_no_divider

/--
info: 'Obelisk.Readings.Dynamics.Observed.observed_no_divider' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Observed.observed_no_divider

/--
info: Obelisk.Readings.Dynamics.Observed.observed_no_divider :
  Obelisk.Readings.Dynamics.Indivisible 3 Obelisk.Readings.Dynamics.Observed.observed
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Observed.observed_no_divider

/--
info: 'Obelisk.Readings.Dynamics.Observed.observed_not_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Observed.observed_not_chain

/--
info: Obelisk.Readings.Dynamics.Observed.observed_not_chain :
  ¬∃ (P : Obelisk.Readings.Dynamics.ChanceTable),
      Obelisk.Readings.Dynamics.Stochastic 3 P ∧
        ∀ (k : Nat),
          Obelisk.Readings.Dynamics.TEq 3 (Obelisk.Readings.Dynamics.Observed.observed k)
            (Obelisk.Readings.Dynamics.iter 3 P k)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Observed.observed_not_chain

/--
info: def Obelisk.Readings.Dynamics.Observed.detT : Nat → (Nat → Nat) → Obelisk.Readings.Dynamics.ChanceTable :=
fun (N : Nat) (T : Nat → Nat) (i j : Nat) => if j < N ∧ i = T j then 1 else 0
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Observed.detT

/--
info: def Obelisk.Readings.Dynamics.Observed.Descends : Nat → (Nat → Nat) → (Nat → Nat) → Prop :=
fun (N : Nat) (q T : Nat → Nat) => ∀ (j j' : Nat), j < N → j' < N → q j = q j' → q (T j) = q (T j')
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Observed.Descends

/--
info: 'Obelisk.Readings.Dynamics.Observed.blockMass_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Observed.blockMass_det

/--
info: Obelisk.Readings.Dynamics.Observed.blockMass_det (N : Nat) (q T : Nat → Nat) (hT : ∀ (j : Nat), j < N → T j < N)
  (b j : Nat) (hj : j < N) :
  Obelisk.Readings.Dynamics.blockMass N q (Obelisk.Readings.Dynamics.Observed.detT N T) b j =
    if q (T j) = b then 1 else 0
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Observed.blockMass_det

/--
info: 'Obelisk.Readings.Dynamics.Observed.descends_iff_lumpable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Observed.descends_iff_lumpable

/--
info: Obelisk.Readings.Dynamics.Observed.descends_iff_lumpable (N : Nat) (q T : Nat → Nat)
  (hT : ∀ (j : Nat), j < N → T j < N) :
  Obelisk.Readings.Dynamics.Observed.Descends N q T ↔
    Obelisk.Readings.Dynamics.Lumpable N q (Obelisk.Readings.Dynamics.Observed.detT N T)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Observed.descends_iff_lumpable

/--
info: def Obelisk.Readings.Dynamics.Observed.steps : (Nat → Nat) → Nat → Nat → Nat :=
fun (T : Nat → Nat) (x x_1 : Nat) =>
  Nat.brecOn (motive := fun (x : Nat) => Nat → Nat) x (Obelisk.Readings.Dynamics.Observed.steps._f T) x_1
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Observed.steps

/--
info: 'Obelisk.Readings.Dynamics.Observed.invariant_persists' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Observed.invariant_persists

/--
info: Obelisk.Readings.Dynamics.Observed.invariant_persists (T q : Nat → Nat) (hq : ∀ (x : Nat), q (T x) = q x) (n x : Nat) :
  q (Obelisk.Readings.Dynamics.Observed.steps T n x) = q x
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Observed.invariant_persists

/--
info: 'Obelisk.Readings.Dynamics.Observed.invariant_closes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Observed.invariant_closes

/--
info: Obelisk.Readings.Dynamics.Observed.invariant_closes (N : Nat) (q T : Nat → Nat) (hT : ∀ (j : Nat), j < N → T j < N)
  (hq : ∀ (j : Nat), j < N → q (T j) = q j) :
  Obelisk.Readings.Dynamics.Lumpable N q (Obelisk.Readings.Dynamics.Observed.detT N T)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Observed.invariant_closes
