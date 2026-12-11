import Obelisk.Readings.Walk

/-! **Carried into v6** from the folder `obelisk-2031-research-2026-12-05` (`ReturnedArrival.lean`,
5–6 December 2026), which was in no repository. Proof unchanged; the import now points to
`Obelisk.Readings.Walk`, and the trailing `#print axioms` line is replaced by the guard. Adds nothing beyond the two-heading walk and bin-arrival law of `Obelisk.Readings.Walk`. -/

/-!
# The returned arrival at the first occupied bin (a reading of the step walk)

At the first occupied radial bin, the step-one arrival isolates its adjacent upper label. No
choice of switching probability is needed.
-/

namespace Obelisk.ReturnedArrival
open Lean.Grind

/-- At the first occupied radial bin, the step-one arrival isolates its
adjacent upper label. No choice of switching probability is needed. -/
theorem first_bin_arrival (e : Nat → Nat → Rat) (a pD pX : Rat)
    (empty0 : e 0 1 = 0) (empty1 : e 1 2 = 0) :
    arrivalBy (kappa a pD pX) e 2 1 = pX * e 2 3 := by
  simp [arrivalBy, sumTo, kappa, tot, walk, walkInit, empty0, empty1]
  grind

end Obelisk.ReturnedArrival
