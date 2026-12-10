import Obelisk.Readings.Walk

/-! # Guard entries for `Obelisk.Readings.Walk`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/Walk.lean` -/

/--
info: @[reducible] def Obelisk.Amt : Type :=
Nat → Rat × Rat
-/
#guard_msgs in
#print Obelisk.Amt

/--
info: def Obelisk.walkInit : Rat → Rat → Obelisk.Amt :=
fun (pD pX : Rat) (k : Nat) => if k = 1 then (pD, 0) else if k = 0 then (0, pX) else (0, 0)
-/
#guard_msgs in
#print Obelisk.walkInit

/--
info: def Obelisk.walkStep : Rat → Obelisk.Amt → Obelisk.Amt :=
fun (a : Rat) (u : Obelisk.Amt) (k : Nat) =>
  (if k = 0 then 0 else (1 - a) * (u (k - 1)).fst + a * (u (k - 1)).snd, (1 - a) * (u k).snd + a * (u k).fst)
-/
#guard_msgs in
#print Obelisk.walkStep

/--
info: def Obelisk.walk : Rat → Rat → Rat → Nat → Obelisk.Amt :=
fun (a pD pX : Rat) (x : Nat) => Nat.brecOn x (Obelisk.walk._f a pD pX)
-/
#guard_msgs in
#print Obelisk.walk

/--
info: def Obelisk.tot : Obelisk.Amt → Nat → Rat :=
fun (u : Obelisk.Amt) (k : Nat) => (u k).fst + (u k).snd
-/
#guard_msgs in
#print Obelisk.tot

/--
info: def Obelisk.kappa : Rat → Rat → Rat → Nat → Nat → Rat :=
fun (a pD pX : Rat) (d : Nat) =>
  match (motive := Nat → Nat → Rat) d with
  | 0 => fun (m : Nat) => if m = 0 then pD + pX else 0
  | t.succ => Obelisk.tot (Obelisk.walk a pD pX t)
-/
#guard_msgs in
#print Obelisk.kappa

/--
info: 'Obelisk.walk_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.walk_support

/--
info: Obelisk.walk_support (a pD pX : Rat) (t k : Nat) (hk : t + 1 < k) : Obelisk.walk a pD pX t k = (0, 0)
-/
#guard_msgs in
#check Obelisk.walk_support

/--
info: 'Obelisk.kappa_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.kappa_support

/--
info: Obelisk.kappa_support (a pD pX : Rat) (d m : Nat) (hm : d < m) : Obelisk.kappa a pD pX d m = 0
-/
#guard_msgs in
#check Obelisk.kappa_support

/--
info: 'Obelisk.walkStep_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.walkStep_mass

/--
info: Obelisk.walkStep_mass (a : Rat) (u : Obelisk.Amt) (n : Nat) :
  Obelisk.sumTo (n + 1) (Obelisk.tot (Obelisk.walkStep a u)) =
    Obelisk.sumTo n (Obelisk.tot u) + ((1 - a) * (u n).snd + a * (u n).fst)
-/
#guard_msgs in
#check Obelisk.walkStep_mass

/--
info: 'Obelisk.walk_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.walk_mass

/--
info: Obelisk.walk_mass (a pD pX : Rat) (t : Nat) : Obelisk.sumTo (t + 2) (Obelisk.tot (Obelisk.walk a pD pX t)) = pD + pX
-/
#guard_msgs in
#check Obelisk.walk_mass

/--
info: 'Obelisk.kappa_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.kappa_sum

/--
info: Obelisk.kappa_sum (a pD pX : Rat) (d : Nat) : Obelisk.sumTo (d + 1) (Obelisk.kappa a pD pX d) = pD + pX
-/
#guard_msgs in
#check Obelisk.kappa_sum

/--
info: 'Obelisk.kappa_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.kappa_ne_zero

/--
info: Obelisk.kappa_ne_zero (a pD pX : Rat) (hp : pD + pX ≠ 0) (d : Nat) : ∃ (m : Nat), m ≤ d ∧ Obelisk.kappa a pD pX d m ≠ 0
-/
#guard_msgs in
#check Obelisk.kappa_ne_zero

/--
info: def Obelisk.arrivalBy : (Nat → Nat → Rat) → (Nat → Nat → Rat) → Nat → Nat → Rat :=
fun (κ e : Nat → Nat → Rat) (k s : Nat) => Obelisk.sumTo (k + 1) fun (i : Nat) => κ s (k - i) * e i (i + s)
-/
#guard_msgs in
#print Obelisk.arrivalBy

/--
info: def Obelisk.unitCell : Nat → Nat → Nat → Nat → Rat :=
fun (i j x y : Nat) => if x = i ∧ y = j then 1 else 0
-/
#guard_msgs in
#print Obelisk.unitCell

/--
info: 'Obelisk.walk_arrival_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.walk_arrival_outside

/--
info: Obelisk.walk_arrival_outside (a pD pX : Rat) (i j k s : Nat) (h : s ≠ j - i ∨ k < i ∨ j < k) :
  Obelisk.arrivalBy (Obelisk.kappa a pD pX) (Obelisk.unitCell i j) k s = 0
-/
#guard_msgs in
#check Obelisk.walk_arrival_outside

/--
info: 'Obelisk.table_arrival_steps_differ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.table_arrival_steps_differ

/--
info: Obelisk.table_arrival_steps_differ (a pD pX : Rat) :
  Obelisk.arrivalBy (Obelisk.kappa a pD pX) (Obelisk.ofTable Obelisk.prepI) 2 0 = 0 ∧
    Obelisk.arrivalBy (Obelisk.kappa a pD pX) (Obelisk.ofTable Obelisk.prepII) 2 0 = (pD + pX) / 2
-/
#guard_msgs in
#check Obelisk.table_arrival_steps_differ

/--
info: 'Obelisk.table_told_apart_by_arrivals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.table_told_apart_by_arrivals

/--
info: Obelisk.table_told_apart_by_arrivals (a pD pX : Rat) (hp : pD + pX ≠ 0) :
  ∃ (k : Nat),
    ∃ (s : Nat),
      Obelisk.arrivalBy (Obelisk.kappa a pD pX) (Obelisk.ofTable Obelisk.prepI) k s ≠
        Obelisk.arrivalBy (Obelisk.kappa a pD pX) (Obelisk.ofTable Obelisk.prepII) k s
-/
#guard_msgs in
#check Obelisk.table_told_apart_by_arrivals

/--
info: 'Obelisk.exists_first_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.exists_first_nonzero

/--
info: Obelisk.exists_first_nonzero (κ : Nat → Rat) (h : ∃ (m : Nat), κ m ≠ 0) :
  ∃ (m₀ : Nat), κ m₀ ≠ 0 ∧ ∀ (m : Nat), m < m₀ → κ m = 0
-/
#guard_msgs in
#check Obelisk.exists_first_nonzero

/--
info: 'Obelisk.arrivalBy_recovers_table' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.arrivalBy_recovers_table

/--
info: Obelisk.arrivalBy_recovers_table (κ : Nat → Nat → Rat) (hκ : ∀ (s : Nat), ∃ (m : Nat), κ s m ≠ 0)
  (e e' : Nat → Nat → Rat) (h : ∀ (k s : Nat), Obelisk.arrivalBy κ e k s = Obelisk.arrivalBy κ e' k s) (i j : Nat) :
  i ≤ j → e i j = e' i j
-/
#guard_msgs in
#check Obelisk.arrivalBy_recovers_table

/--
info: 'Obelisk.walk_arrival_recovers_table' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.walk_arrival_recovers_table

/--
info: Obelisk.walk_arrival_recovers_table (a pD pX : Rat) (hp : pD + pX ≠ 0) (e e' : Nat → Nat → Rat)
  (h :
    ∀ (k s : Nat), Obelisk.arrivalBy (Obelisk.kappa a pD pX) e k s = Obelisk.arrivalBy (Obelisk.kappa a pD pX) e' k s)
  (i j : Nat) : i ≤ j → e i j = e' i j
-/
#guard_msgs in
#check Obelisk.walk_arrival_recovers_table

/--
info: 'Obelisk.walk_arrival_blind_when_shares_cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.walk_arrival_blind_when_shares_cancel

/--
info: Obelisk.walk_arrival_blind_when_shares_cancel (a pD pX : Rat) (hp : pD + pX = 0) (k s : Nat) :
  Obelisk.arrivalBy (Obelisk.kappa a pD pX) (Obelisk.unitCell 0 0) k s =
    Obelisk.arrivalBy (Obelisk.kappa a pD pX) (fun (x x_1 : Nat) => 0) k s
-/
#guard_msgs in
#check Obelisk.walk_arrival_blind_when_shares_cancel
