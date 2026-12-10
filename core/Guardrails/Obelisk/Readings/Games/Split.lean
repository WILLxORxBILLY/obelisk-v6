import Obelisk.Readings.Games.Split

/-! # Guard entries for `Obelisk.Readings.Games.Split`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Games.Split — `Obelisk/Readings/Games/Split.lean` -/

/--
info: 'Obelisk.Games.sumTo_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.sumTo_congr

/--
info: Obelisk.Games.sumTo_congr (n : Nat) (f g : Nat → Rat) (h : ∀ (i : Nat), i < n → f i = g i) :
  Obelisk.sumTo n f = Obelisk.sumTo n g
-/
#guard_msgs in
#check Obelisk.Games.sumTo_congr

/--
info: 'Obelisk.Games.sumTo_add'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.sumTo_add'

/--
info: Obelisk.Games.sumTo_add' (n : Nat) (f g : Nat → Rat) :
  (Obelisk.sumTo n fun (i : Nat) => f i + g i) = Obelisk.sumTo n f + Obelisk.sumTo n g
-/
#guard_msgs in
#check Obelisk.Games.sumTo_add'

/--
info: 'Obelisk.Games.sumTo_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.sumTo_neg

/--
info: Obelisk.Games.sumTo_neg (n : Nat) (f : Nat → Rat) : (Obelisk.sumTo n fun (i : Nat) => -f i) = -Obelisk.sumTo n f
-/
#guard_msgs in
#check Obelisk.Games.sumTo_neg

/--
info: 'Obelisk.Games.sumTo_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.sumTo_mul

/--
info: Obelisk.Games.sumTo_mul (n : Nat) (c : Rat) (f : Nat → Rat) :
  (Obelisk.sumTo n fun (i : Nat) => c * f i) = c * Obelisk.sumTo n f
-/
#guard_msgs in
#check Obelisk.Games.sumTo_mul

/--
info: 'Obelisk.Games.sumTo_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.sumTo_const

/--
info: Obelisk.Games.sumTo_const (n : Nat) (c : Rat) : (Obelisk.sumTo n fun (x : Nat) => c) = (↑n : Rat) * c
-/
#guard_msgs in
#check Obelisk.Games.sumTo_const

/--
info: 'Obelisk.Games.sumTo_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.sumTo_comm

/--
info: Obelisk.Games.sumTo_comm (n : Nat) (v : Nat → Nat → Rat) :
  (Obelisk.sumTo n fun (i : Nat) => Obelisk.sumTo n (v i)) =
    Obelisk.sumTo n fun (j : Nat) => Obelisk.sumTo n fun (i : Nat) => v i j
-/
#guard_msgs in
#check Obelisk.Games.sumTo_comm

/--
info: def Obelisk.Games.rating : Nat → (Nat → Nat → Rat) → Nat → Rat :=
fun (n : Nat) (G : Nat → Nat → Rat) (i : Nat) => Obelisk.sumTo n (G i) / (↑n : Rat)
-/
#guard_msgs in
#print Obelisk.Games.rating

/--
info: def Obelisk.Games.cyc : Nat → (Nat → Nat → Rat) → Nat → Nat → Rat :=
fun (n : Nat) (G : Nat → Nat → Rat) (i j : Nat) => G i j - (Obelisk.Games.rating n G i - Obelisk.Games.rating n G j)
-/
#guard_msgs in
#print Obelisk.Games.cyc

/--
info: 'Obelisk.Games.total_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.total_zero

/--
info: Obelisk.Games.total_zero (n : Nat) (G : Nat → Nat → Rat) (h : ∀ (i j : Nat), G i j + G j i = 0) :
  (Obelisk.sumTo n fun (i : Nat) => Obelisk.sumTo n (G i)) = 0
-/
#guard_msgs in
#check Obelisk.Games.total_zero

/--
info: 'Obelisk.Games.rating_sum_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.rating_sum_zero

/--
info: Obelisk.Games.rating_sum_zero (n : Nat) (G : Nat → Nat → Rat) (h : ∀ (i j : Nat), G i j + G j i = 0) :
  Obelisk.sumTo n (Obelisk.Games.rating n G) = 0
-/
#guard_msgs in
#check Obelisk.Games.rating_sum_zero

/--
info: 'Obelisk.Games.cyc_zeroSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.cyc_zeroSum

/--
info: Obelisk.Games.cyc_zeroSum (n : Nat) (G : Nat → Nat → Rat) (h : ∀ (i j : Nat), G i j + G j i = 0) (i j : Nat) :
  Obelisk.Games.cyc n G i j + Obelisk.Games.cyc n G j i = 0
-/
#guard_msgs in
#check Obelisk.Games.cyc_zeroSum

/--
info: 'Obelisk.Games.cyc_row_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.cyc_row_zero

/--
info: Obelisk.Games.cyc_row_zero (n : Nat) (G : Nat → Nat → Rat) (hn : 0 < n) (h : ∀ (i j : Nat), G i j + G j i = 0)
  (i : Nat) : Obelisk.sumTo n (Obelisk.Games.cyc n G i) = 0
-/
#guard_msgs in
#check Obelisk.Games.cyc_row_zero

/--
info: 'Obelisk.Games.split_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.split_orthogonal

/--
info: Obelisk.Games.split_orthogonal (n : Nat) (G : Nat → Nat → Rat) (hn : 0 < n) (h : ∀ (i j : Nat), G i j + G j i = 0) :
  (Obelisk.sumTo n fun (i : Nat) =>
      Obelisk.sumTo n fun (j : Nat) =>
        (Obelisk.Games.rating n G i - Obelisk.Games.rating n G j) * Obelisk.Games.cyc n G i j) =
    0
-/
#guard_msgs in
#check Obelisk.Games.split_orthogonal

/--
info: 'Obelisk.Games.triangle_sees_cyc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.triangle_sees_cyc

/--
info: Obelisk.Games.triangle_sees_cyc (n : Nat) (G : Nat → Nat → Rat) (i j k : Nat) :
  Obelisk.Games.triangle G i j k = Obelisk.Games.triangle (Obelisk.Games.cyc n G) i j k
-/
#guard_msgs in
#check Obelisk.Games.triangle_sees_cyc

/--
info: 'Obelisk.Games.gradient_iff_cyc_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.gradient_iff_cyc_zero

/--
info: Obelisk.Games.gradient_iff_cyc_zero (n : Nat) (G : Nat → Nat → Rat) (hn : 0 < n) :
  (∃ (r : Nat → Rat), ∀ (i j : Nat), i < n → j < n → G i j = r i - r j) ↔
    ∀ (i j : Nat), i < n → j < n → Obelisk.Games.cyc n G i j = 0
-/
#guard_msgs in
#check Obelisk.Games.gradient_iff_cyc_zero
