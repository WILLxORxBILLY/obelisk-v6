import Obelisk.Readings.Games.Congestion

/-! # Guard entries for `Obelisk.Readings.Games.Congestion`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Games.Congestion — `Obelisk/Readings/Games/Congestion.lean` -/

/--
info: def Obelisk.Games.ind : {P : Type} → [DecidableEq P] → P → P → Rat :=
fun {P : Type} [DecidableEq P] (v w : P) => if v = w then 1 else 0
-/
#guard_msgs in
#print Obelisk.Games.ind

/--
info: 'Obelisk.Games.sum_drop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.sum_drop

/--
info: Obelisk.Games.sum_drop (m i : Nat) (hi : i < m) (g : Nat → Rat) :
  (Obelisk.sumTo m fun (j : Nat) => if j = i then 0 else g j) = Obelisk.sumTo m g - g i
-/
#guard_msgs in
#check Obelisk.Games.sum_drop

/--
info: def Obelisk.Games.load : {P : Type} → [DecidableEq P] → Nat → (Nat → P) → P → Rat :=
fun {P : Type} [DecidableEq P] (m : Nat) (σ : Nat → P) (v : P) =>
  Obelisk.sumTo m fun (j : Nat) => Obelisk.Games.ind (σ j) v
-/
#guard_msgs in
#print Obelisk.Games.load

/--
info: def Obelisk.Games.cost : {P : Type} → [DecidableEq P] → Nat → (Nat → P) → Nat → Rat :=
fun {P : Type} [DecidableEq P] (m : Nat) (σ : Nat → P) (i : Nat) => Obelisk.Games.load m σ (σ i)
-/
#guard_msgs in
#print Obelisk.Games.cost

/--
info: def Obelisk.Games.pot : {P : Type} → [DecidableEq P] → Nat → (Nat → P) → Rat :=
fun {P : Type} [DecidableEq P] (m : Nat) (σ : Nat → P) => Obelisk.sumTo m fun (i : Nat) => Obelisk.Games.cost m σ i
-/
#guard_msgs in
#print Obelisk.Games.pot

/--
info: def Obelisk.Games.update : {P : Type} → (Nat → P) → Nat → P → Nat → P :=
fun {P : Type} (σ : Nat → P) (k : Nat) (w : P) (j : Nat) => if j = k then w else σ j
-/
#guard_msgs in
#print Obelisk.Games.update

/--
info: 'Obelisk.Games.rosenthal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.rosenthal

/--
info: Obelisk.Games.rosenthal {P : Type} [DecidableEq P] (m : Nat) (σ : Nat → P) (k : Nat) (hk : k < m) (w : P) :
  Obelisk.Games.pot m (Obelisk.Games.update σ k w) - Obelisk.Games.pot m σ =
    2 * (Obelisk.Games.cost m (Obelisk.Games.update σ k w) k - Obelisk.Games.cost m σ k)
-/
#guard_msgs in
#check Obelisk.Games.rosenthal

/--
info: def Obelisk.Games.on : {P : Type} → [DecidableEq P] → (Nat → P) → (Nat → P) → (Nat → Rat) → Nat → P → Rat :=
fun {P : Type} [DecidableEq P] (a b : Nat → P) (x : Nat → Rat) (j : Nat) (v : P) =>
  x j * Obelisk.Games.ind v (a j) + (1 - x j) * Obelisk.Games.ind v (b j)
-/
#guard_msgs in
#print Obelisk.Games.on

/--
info: def Obelisk.Games.ecost : {P : Type} → [DecidableEq P] → Nat → (Nat → P) → (Nat → P) → (Nat → Rat) → Nat → P → Rat :=
fun {P : Type} [DecidableEq P] (m : Nat) (a b : Nat → P) (x : Nat → Rat) (i : Nat) (v : P) =>
  Obelisk.sumTo m fun (j : Nat) => if j = i then 0 else Obelisk.Games.on a b x j v
-/
#guard_msgs in
#print Obelisk.Games.ecost

/--
info: def Obelisk.Games.deg : {P : Type} → [DecidableEq P] → Nat → (Nat → P) → (Nat → P) → P → Rat :=
fun {P : Type} [DecidableEq P] (m : Nat) (a b : Nat → P) (v : P) =>
  Obelisk.sumTo m fun (j : Nat) => Obelisk.Games.ind v (a j) + Obelisk.Games.ind v (b j)
-/
#guard_msgs in
#print Obelisk.Games.deg

/--
info: def Obelisk.Games.flow : {P : Type} → [DecidableEq P] → Nat → (Nat → P) → (Nat → P) → (Nat → Rat) → P → Rat :=
fun {P : Type} [DecidableEq P] (m : Nat) (a b : Nat → P) (y : Nat → Rat) (v : P) =>
  Obelisk.sumTo m fun (j : Nat) => y j * (Obelisk.Games.ind v (a j) - Obelisk.Games.ind v (b j))
-/
#guard_msgs in
#print Obelisk.Games.flow

/--
info: def Obelisk.Games.rep : {P : Type} → [DecidableEq P] → Nat → (Nat → P) → (Nat → P) → (Nat → Rat) → Nat → Rat :=
fun {P : Type} [DecidableEq P] (m : Nat) (a b : Nat → P) (x : Nat → Rat) (i : Nat) =>
  x i * (1 - x i) * (Obelisk.Games.ecost m a b x i (b i) - Obelisk.Games.ecost m a b x i (a i))
-/
#guard_msgs in
#print Obelisk.Games.rep

/--
info: 'Obelisk.Games.sum_on' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.sum_on

/--
info: Obelisk.Games.sum_on {P : Type} [DecidableEq P] (m : Nat) (a b : Nat → P) (ε : Rat) (y : Nat → Rat) (v : P) :
  (Obelisk.sumTo m fun (j : Nat) => Obelisk.Games.on a b (fun (j : Nat) => 1 / 2 + ε * y j) j v) =
    1 / 2 * Obelisk.Games.deg m a b v + ε * Obelisk.Games.flow m a b y v
-/
#guard_msgs in
#check Obelisk.Games.sum_on

/--
info: 'Obelisk.Games.ecost_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.ecost_shift

/--
info: Obelisk.Games.ecost_shift {P : Type} [DecidableEq P] (m : Nat) (a b : Nat → P) (ε : Rat) (y : Nat → Rat) (i : Nat)
  (hi : i < m) (v : P) :
  Obelisk.Games.ecost m a b (fun (j : Nat) => 1 / 2 + ε * y j) i v =
    1 / 2 * Obelisk.Games.deg m a b v + ε * Obelisk.Games.flow m a b y v -
      Obelisk.Games.on a b (fun (j : Nat) => 1 / 2 + ε * y j) i v
-/
#guard_msgs in
#check Obelisk.Games.ecost_shift

/--
info: 'Obelisk.Games.half_rest_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.half_rest_iff

/--
info: Obelisk.Games.half_rest_iff {P : Type} [DecidableEq P] (m : Nat) (a b : Nat → P) (hab : ∀ (i : Nat), a i ≠ b i) :
  (∀ (i : Nat),
      i < m →
        Obelisk.Games.ecost m a b (fun (x : Nat) => 1 / 2) i (a i) =
          Obelisk.Games.ecost m a b (fun (x : Nat) => 1 / 2) i (b i)) ↔
    ∀ (i : Nat), i < m → Obelisk.Games.deg m a b (a i) = Obelisk.Games.deg m a b (b i)
-/
#guard_msgs in
#check Obelisk.Games.half_rest_iff

/--
info: 'Obelisk.Games.half_breaks_along_cycles' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.half_breaks_along_cycles

/--
info: Obelisk.Games.half_breaks_along_cycles {P : Type} [DecidableEq P] (m : Nat) (a b : Nat → P)
  (hab : ∀ (i : Nat), a i ≠ b i)
  (hdeg : ∀ (i : Nat), i < m → Obelisk.Games.deg m a b (a i) = Obelisk.Games.deg m a b (b i)) (y : Nat → Rat)
  (hy : ∀ (v : P), Obelisk.Games.flow m a b y v = 0) (ε : Rat) (i : Nat) (hi : i < m) :
  Obelisk.Games.rep m a b (fun (j : Nat) => 1 / 2 + ε * y j) i = (1 / 4 - ε * ε * (y i * y i)) * (2 * ε * y i)
-/
#guard_msgs in
#check Obelisk.Games.half_breaks_along_cycles
