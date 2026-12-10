import Obelisk.Readings.Games.Cochains

/-! # Guard entries for `Obelisk.Readings.Games.Cochains`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Games.Cochains — `Obelisk/Readings/Games/Cochains.lean` -/

/--
info: 'Obelisk.Games.flat_iff_cyc_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.flat_iff_cyc_zero

/--
info: Obelisk.Games.flat_iff_cyc_zero (n : Nat) (hn : 0 < n) (G : Nat → Nat → Rat) :
  (∀ (i j k : Nat), i < n → j < n → k < n → G i j + G j k + G k i = 0) ↔
    ∀ (i j : Nat), i < n → j < n → Obelisk.Games.cyc n G i j = 0
-/
#guard_msgs in
#check Obelisk.Games.flat_iff_cyc_zero

/--
info: 'Obelisk.Games.sub_cyc_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.sub_cyc_coboundary

/--
info: Obelisk.Games.sub_cyc_coboundary (n : Nat) (G : Nat → Nat → Rat) (i j : Nat) :
  G i j - Obelisk.Games.cyc n G i j = Obelisk.Games.rating n G i - Obelisk.Games.rating n G j
-/
#guard_msgs in
#check Obelisk.Games.sub_cyc_coboundary

/--
info: 'Obelisk.Games.rating_cyc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.rating_cyc

/--
info: Obelisk.Games.rating_cyc (n : Nat) (hn : 0 < n) (G : Nat → Nat → Rat) (h : ∀ (i j : Nat), G i j + G j i = 0) (i : Nat) :
  Obelisk.Games.rating n (Obelisk.Games.cyc n G) i = 0
-/
#guard_msgs in
#check Obelisk.Games.rating_cyc

/--
info: 'Obelisk.Games.cyc_flat_iff_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.cyc_flat_iff_zero

/--
info: Obelisk.Games.cyc_flat_iff_zero (n : Nat) (hn : 0 < n) (G : Nat → Nat → Rat) (h : ∀ (i j : Nat), G i j + G j i = 0) :
  (∀ (i j k : Nat),
      i < n → j < n → k < n → Obelisk.Games.cyc n G i j + Obelisk.Games.cyc n G j k + Obelisk.Games.cyc n G k i = 0) ↔
    ∀ (i j : Nat), i < n → j < n → Obelisk.Games.cyc n G i j = 0
-/
#guard_msgs in
#check Obelisk.Games.cyc_flat_iff_zero
