import Obelisk.Readings.Dynamics.Divisible

/-! # Guard entries for `Obelisk.Readings.Dynamics.Divisible`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Dynamics.Divisible — `Obelisk/Readings/Dynamics/Divisible.lean` -/

/--
info: @[reducible] def Obelisk.Readings.Dynamics.ChanceTable : Type :=
Nat → Nat → Rat
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.ChanceTable

/--
info: def Obelisk.Readings.Dynamics.tmul : Nat →
  Obelisk.Readings.Dynamics.ChanceTable →
    Obelisk.Readings.Dynamics.ChanceTable → Obelisk.Readings.Dynamics.ChanceTable :=
fun (m : Nat) (K A : Obelisk.Readings.Dynamics.ChanceTable) (i k : Nat) =>
  Obelisk.sumTo m fun (j : Nat) => K i j * A j k
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.tmul

/--
info: def Obelisk.Readings.Dynamics.TEq : Nat →
  Obelisk.Readings.Dynamics.ChanceTable → Obelisk.Readings.Dynamics.ChanceTable → Prop :=
fun (n : Nat) (A B : Obelisk.Readings.Dynamics.ChanceTable) => ∀ (i k : Nat), i < n → k < n → A i k = B i k
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.TEq

/--
info: def Obelisk.Readings.Dynamics.Stochastic : Nat → Obelisk.Readings.Dynamics.ChanceTable → Prop :=
fun (n : Nat) (A : Obelisk.Readings.Dynamics.ChanceTable) =>
  (∀ (i j : Nat), i < n → j < n → 0 ≤ A i j) ∧ ∀ (j : Nat), j < n → (Obelisk.sumTo n fun (i : Nat) => A i j) = 1
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Stochastic

/--
info: def Obelisk.Readings.Dynamics.Joins : Nat →
  Obelisk.Readings.Dynamics.ChanceTable →
    Obelisk.Readings.Dynamics.ChanceTable → Obelisk.Readings.Dynamics.ChanceTable → Prop :=
fun (n : Nat) (K A B : Obelisk.Readings.Dynamics.ChanceTable) =>
  Obelisk.Readings.Dynamics.TEq n B (Obelisk.Readings.Dynamics.tmul n K A)
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Joins

/--
info: def Obelisk.Readings.Dynamics.DividesFrom : Nat →
  Obelisk.Readings.Dynamics.ChanceTable → Obelisk.Readings.Dynamics.ChanceTable → Prop :=
fun (n : Nat) (A B : Obelisk.Readings.Dynamics.ChanceTable) =>
  ∃ (K : Obelisk.Readings.Dynamics.ChanceTable),
    Obelisk.Readings.Dynamics.Stochastic n K ∧ Obelisk.Readings.Dynamics.Joins n K A B
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.DividesFrom

/--
info: def Obelisk.Readings.Dynamics.Divisible : {τ : Type} →
  [LE τ] → Nat → (τ → Obelisk.Readings.Dynamics.ChanceTable) → Prop :=
fun {τ : Type} [LE τ] (n : Nat) (Γ : τ → Obelisk.Readings.Dynamics.ChanceTable) =>
  ∀ (s t : τ), s ≤ t → Obelisk.Readings.Dynamics.DividesFrom n (Γ s) (Γ t)
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Divisible

/--
info: def Obelisk.Readings.Dynamics.Indivisible : {τ : Type} →
  [LE τ] → Nat → (τ → Obelisk.Readings.Dynamics.ChanceTable) → Prop :=
fun {τ : Type} [LE τ] (n : Nat) (Γ : τ → Obelisk.Readings.Dynamics.ChanceTable) =>
  ¬Obelisk.Readings.Dynamics.Divisible n Γ
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Indivisible

/--
info: def Obelisk.Readings.Dynamics.Semigroup : Nat → (Nat → Obelisk.Readings.Dynamics.ChanceTable) → Prop :=
fun (n : Nat) (Γ : Nat → Obelisk.Readings.Dynamics.ChanceTable) =>
  ∀ (s t : Nat), Obelisk.Readings.Dynamics.TEq n (Γ (s + t)) (Obelisk.Readings.Dynamics.tmul n (Γ t) (Γ s))
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Semigroup

/--
info: 'Obelisk.Readings.Dynamics.Semigroup.divisible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Semigroup.divisible

/--
info: Obelisk.Readings.Dynamics.Semigroup.divisible (n : Nat) (Γ : Nat → Obelisk.Readings.Dynamics.ChanceTable)
  (hst : ∀ (t : Nat), Obelisk.Readings.Dynamics.Stochastic n (Γ t)) (h : Obelisk.Readings.Dynamics.Semigroup n Γ) :
  Obelisk.Readings.Dynamics.Divisible n Γ
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Semigroup.divisible

/--
info: 'Obelisk.Readings.Dynamics.joins_equal_columns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.joins_equal_columns

/--
info: Obelisk.Readings.Dynamics.joins_equal_columns (n : Nat) (K A : Obelisk.Readings.Dynamics.ChanceTable) (k k' : Nat)
  (hA : ∀ (j : Nat), j < n → A j k = A j k') (i : Nat) :
  Obelisk.Readings.Dynamics.tmul n K A i k = Obelisk.Readings.Dynamics.tmul n K A i k'
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.joins_equal_columns

/--
info: 'Obelisk.Readings.Dynamics.no_join_of_columns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.no_join_of_columns

/--
info: Obelisk.Readings.Dynamics.no_join_of_columns (n : Nat) (A B : Obelisk.Readings.Dynamics.ChanceTable) (k k' i : Nat)
  (hk : k < n) (hk' : k' < n) (hi : i < n) (hA : ∀ (j : Nat), j < n → A j k = A j k') (hB : B i k ≠ B i k') :
  ¬∃ (K : Obelisk.Readings.Dynamics.ChanceTable), Obelisk.Readings.Dynamics.Joins n K A B
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.no_join_of_columns

/--
info: def Obelisk.Readings.Dynamics.sym2 : Rat → Obelisk.Readings.Dynamics.ChanceTable :=
fun (μ : Rat) (i j : Nat) => if i = j then (1 + μ) / 2 else (1 - μ) / 2
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.sym2

/--
info: 'Obelisk.Readings.Dynamics.sym2_stochastic_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.sym2_stochastic_iff

/--
info: Obelisk.Readings.Dynamics.sym2_stochastic_iff (μ : Rat) :
  Obelisk.Readings.Dynamics.Stochastic 2 (Obelisk.Readings.Dynamics.sym2 μ) ↔ -1 ≤ μ ∧ μ ≤ 1
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.sym2_stochastic_iff

/--
info: 'Obelisk.Readings.Dynamics.sym2_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.sym2_mul

/--
info: Obelisk.Readings.Dynamics.sym2_mul (a b : Rat) :
  Obelisk.Readings.Dynamics.TEq 2
    (Obelisk.Readings.Dynamics.tmul 2 (Obelisk.Readings.Dynamics.sym2 a) (Obelisk.Readings.Dynamics.sym2 b))
    (Obelisk.Readings.Dynamics.sym2 (a * b))
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.sym2_mul

/--
info: 'Obelisk.Readings.Dynamics.sym2_divides_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.sym2_divides_iff

/--
info: Obelisk.Readings.Dynamics.sym2_divides_iff (μ₁ μ₂ : Rat) :
  Obelisk.Readings.Dynamics.DividesFrom 2 (Obelisk.Readings.Dynamics.sym2 μ₁) (Obelisk.Readings.Dynamics.sym2 μ₂) ↔
    ∃ (c : Rat), -1 ≤ c ∧ c ≤ 1 ∧ μ₂ = c * μ₁
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.sym2_divides_iff

/--
info: def Obelisk.Readings.Dynamics.twoCell : Nat → Obelisk.Readings.Dynamics.ChanceTable :=
fun (x : Nat) =>
  match x with
  | 0 => Obelisk.Readings.Dynamics.sym2 1
  | 1 => Obelisk.Readings.Dynamics.sym2 0
  | x => Obelisk.Readings.Dynamics.sym2 (-1)
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.twoCell

/--
info: 'Obelisk.Readings.Dynamics.twoCell_stochastic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.twoCell_stochastic

/--
info: Obelisk.Readings.Dynamics.twoCell_stochastic (t : Nat) :
  Obelisk.Readings.Dynamics.Stochastic 2 (Obelisk.Readings.Dynamics.twoCell t)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.twoCell_stochastic

/--
info: 'Obelisk.Readings.Dynamics.twoCell_tables' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.twoCell_tables

/--
info: Obelisk.Readings.Dynamics.twoCell_tables :
  (∀ (i k : Nat), Obelisk.Readings.Dynamics.twoCell 1 i k = 1 / 2) ∧
    ∀ (i k : Nat), Obelisk.Readings.Dynamics.twoCell 2 i k = if i = k then 0 else 1
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.twoCell_tables

/--
info: 'Obelisk.Readings.Dynamics.twoCell_no_join' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.twoCell_no_join

/--
info: Obelisk.Readings.Dynamics.twoCell_no_join :
  ¬∃ (K : Obelisk.Readings.Dynamics.ChanceTable),
      Obelisk.Readings.Dynamics.Joins 2 K (Obelisk.Readings.Dynamics.twoCell 1) (Obelisk.Readings.Dynamics.twoCell 2)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.twoCell_no_join

/--
info: 'Obelisk.Readings.Dynamics.twoCell_indivisible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.twoCell_indivisible

/--
info: Obelisk.Readings.Dynamics.twoCell_indivisible :
  Obelisk.Readings.Dynamics.Indivisible 2 Obelisk.Readings.Dynamics.twoCell
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.twoCell_indivisible

/--
info: 'Obelisk.Readings.Dynamics.twoCell_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.twoCell_ratio

/--
info: Obelisk.Readings.Dynamics.twoCell_ratio : ¬∃ (c : Rat), -1 ≤ c ∧ c ≤ 1 ∧ -1 = c * 0
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.twoCell_ratio

/--
info: def Obelisk.Readings.Dynamics.geom : Rat → Nat → Rat :=
fun (r : Rat) (x : Nat) => Nat.brecOn x (Obelisk.Readings.Dynamics.geom._f r)
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.geom

/--
info: 'Obelisk.Readings.Dynamics.geom_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.geom_add

/--
info: Obelisk.Readings.Dynamics.geom_add (r : Rat) (s t : Nat) :
  Obelisk.Readings.Dynamics.geom r (s + t) = Obelisk.Readings.Dynamics.geom r t * Obelisk.Readings.Dynamics.geom r s
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.geom_add

/--
info: 'Obelisk.Readings.Dynamics.geom_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.geom_unit

/--
info: Obelisk.Readings.Dynamics.geom_unit (r : Rat) (hr : -1 ≤ r ∧ r ≤ 1) (k : Nat) :
  -1 ≤ Obelisk.Readings.Dynamics.geom r k ∧ Obelisk.Readings.Dynamics.geom r k ≤ 1
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.geom_unit

/--
info: def Obelisk.Readings.Dynamics.geomProcess : Rat → Nat → Obelisk.Readings.Dynamics.ChanceTable :=
fun (r : Rat) (k : Nat) => Obelisk.Readings.Dynamics.sym2 (Obelisk.Readings.Dynamics.geom r k)
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.geomProcess

/--
info: 'Obelisk.Readings.Dynamics.geomProcess_semigroup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.geomProcess_semigroup

/--
info: Obelisk.Readings.Dynamics.geomProcess_semigroup (r : Rat) :
  Obelisk.Readings.Dynamics.Semigroup 2 (Obelisk.Readings.Dynamics.geomProcess r)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.geomProcess_semigroup

/--
info: 'Obelisk.Readings.Dynamics.geomProcess_divisible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.geomProcess_divisible

/--
info: Obelisk.Readings.Dynamics.geomProcess_divisible (r : Rat) (hr : -1 ≤ r ∧ r ≤ 1) :
  Obelisk.Readings.Dynamics.Divisible 2 (Obelisk.Readings.Dynamics.geomProcess r)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.geomProcess_divisible

/--
info: 'Obelisk.Readings.Dynamics.tmul_assoc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.tmul_assoc

/--
info: Obelisk.Readings.Dynamics.tmul_assoc (m : Nat) (A B C : Obelisk.Readings.Dynamics.ChanceTable) (i l : Nat) :
  Obelisk.Readings.Dynamics.tmul m (Obelisk.Readings.Dynamics.tmul m A B) C i l =
    Obelisk.Readings.Dynamics.tmul m A (Obelisk.Readings.Dynamics.tmul m B C) i l
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.tmul_assoc

/--
info: def Obelisk.Readings.Dynamics.idT : Obelisk.Readings.Dynamics.ChanceTable :=
fun (i j : Nat) => if i = j then 1 else 0
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.idT

/--
info: 'Obelisk.Readings.Dynamics.tmul_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.tmul_id

/--
info: Obelisk.Readings.Dynamics.tmul_id (m : Nat) (A : Obelisk.Readings.Dynamics.ChanceTable) (i k : Nat) (hk : k < m) :
  Obelisk.Readings.Dynamics.tmul m A Obelisk.Readings.Dynamics.idT i k = A i k
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.tmul_id

/--
info: 'Obelisk.Readings.Dynamics.sumTo_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.sumTo_nonneg

/--
info: Obelisk.Readings.Dynamics.sumTo_nonneg (m : Nat) (f : Nat → Rat) (h : ∀ (i : Nat), i < m → 0 ≤ f i) :
  0 ≤ Obelisk.sumTo m f
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.sumTo_nonneg

/--
info: 'Obelisk.Readings.Dynamics.tmul_stochastic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.tmul_stochastic

/--
info: Obelisk.Readings.Dynamics.tmul_stochastic (m : Nat) (K A : Obelisk.Readings.Dynamics.ChanceTable)
  (hK : Obelisk.Readings.Dynamics.Stochastic m K) (hA : Obelisk.Readings.Dynamics.Stochastic m A) :
  Obelisk.Readings.Dynamics.Stochastic m (Obelisk.Readings.Dynamics.tmul m K A)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.tmul_stochastic

/--
info: 'Obelisk.Readings.Dynamics.idT_stochastic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.idT_stochastic

/--
info: Obelisk.Readings.Dynamics.idT_stochastic (m : Nat) :
  Obelisk.Readings.Dynamics.Stochastic m Obelisk.Readings.Dynamics.idT
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.idT_stochastic

/--
info: def Obelisk.Readings.Dynamics.iter : Nat →
  Obelisk.Readings.Dynamics.ChanceTable → Nat → Obelisk.Readings.Dynamics.ChanceTable :=
fun (m : Nat) (A : Obelisk.Readings.Dynamics.ChanceTable) (x : Nat) =>
  Nat.brecOn x (Obelisk.Readings.Dynamics.iter._f m A)
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.iter

/--
info: 'Obelisk.Readings.Dynamics.iterate_semigroup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.iterate_semigroup

/--
info: Obelisk.Readings.Dynamics.iterate_semigroup (m : Nat) (A : Obelisk.Readings.Dynamics.ChanceTable) :
  Obelisk.Readings.Dynamics.Semigroup m (Obelisk.Readings.Dynamics.iter m A)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.iterate_semigroup

/--
info: def Obelisk.Readings.Dynamics.cycleStep : Obelisk.Readings.Dynamics.ChanceTable :=
fun (i j : Nat) => if i = (j + 1) % 4 then 1 else 0
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.cycleStep

/--
info: 'Obelisk.Readings.Dynamics.cycleStep_stochastic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.cycleStep_stochastic

/--
info: Obelisk.Readings.Dynamics.cycleStep_stochastic :
  Obelisk.Readings.Dynamics.Stochastic 4 Obelisk.Readings.Dynamics.cycleStep
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.cycleStep_stochastic

/--
info: def Obelisk.Readings.Dynamics.cycleLabel : Obelisk.Readings.Dynamics.ChanceTable :=
fun (i h : Nat) => if h / 2 = i then 1 else 0
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.cycleLabel

/--
info: def Obelisk.Readings.Dynamics.cyclePrep : Obelisk.Readings.Dynamics.ChanceTable :=
fun (h j : Nat) => if h / 2 = j ∧ h < 4 then 1 / 2 else 0
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.cyclePrep

/--
info: def Obelisk.Readings.Dynamics.cycleRead : Nat → Obelisk.Readings.Dynamics.ChanceTable :=
fun (k : Nat) =>
  Obelisk.Readings.Dynamics.tmul 4 Obelisk.Readings.Dynamics.cycleLabel
    (Obelisk.Readings.Dynamics.tmul 4 (Obelisk.Readings.Dynamics.iter 4 Obelisk.Readings.Dynamics.cycleStep k)
      Obelisk.Readings.Dynamics.cyclePrep)
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.cycleRead

/--
info: 'Obelisk.Readings.Dynamics.cycle_reproduces' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.cycle_reproduces

/--
info: Obelisk.Readings.Dynamics.cycle_reproduces (k : Nat) :
  k < 3 → Obelisk.Readings.Dynamics.TEq 2 (Obelisk.Readings.Dynamics.cycleRead k) (Obelisk.Readings.Dynamics.twoCell k)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.cycle_reproduces

/--
info: 'Obelisk.Readings.Dynamics.cycle_hidden_divisible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.cycle_hidden_divisible

/--
info: Obelisk.Readings.Dynamics.cycle_hidden_divisible :
  Obelisk.Readings.Dynamics.Divisible 4 (Obelisk.Readings.Dynamics.iter 4 Obelisk.Readings.Dynamics.cycleStep)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.cycle_hidden_divisible
