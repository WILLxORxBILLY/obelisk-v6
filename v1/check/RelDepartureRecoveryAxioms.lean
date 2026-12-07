import Obelisk.RelDepartureRecovery

-- Exactly the four requested single-expression recoverability results.
#check Obelisk.Interior.strictMonoOn_F
#check Obelisk.Interior.injOn_F
#check Obelisk.Interior.relDeparture_eq_of_interior_share_eq
#check Obelisk.Interior.departure_eq_of_height_eq_of_interior_share_eq

-- Kernel axiom audit: only the standard Lean/Mathlib axioms are permitted.
#print axioms Obelisk.Interior.strictMonoOn_F
#print axioms Obelisk.Interior.injOn_F
#print axioms Obelisk.Interior.relDeparture_eq_of_interior_share_eq
#print axioms Obelisk.Interior.departure_eq_of_height_eq_of_interior_share_eq
