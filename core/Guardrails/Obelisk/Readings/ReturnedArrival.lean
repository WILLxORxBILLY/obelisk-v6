import Obelisk.Readings.ReturnedArrival

/-! # Guard entries for `Obelisk.Readings.ReturnedArrival`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/ReturnedArrival.lean` -/

/--
info: 'Obelisk.ReturnedArrival.first_bin_arrival' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ReturnedArrival.first_bin_arrival

/--
info: Obelisk.ReturnedArrival.first_bin_arrival (e : Nat → Nat → Rat) (a pD pX : Rat) (empty0 : e 0 1 = 0)
  (empty1 : e 1 2 = 0) : Obelisk.arrivalBy (Obelisk.kappa a pD pX) e 2 1 = pX * e 2 3
-/
#guard_msgs in
#check Obelisk.ReturnedArrival.first_bin_arrival
