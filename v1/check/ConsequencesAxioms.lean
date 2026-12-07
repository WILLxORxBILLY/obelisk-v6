import Obelisk.Consequences

-- Kernel axioms of the consequences (E7a, E7c, E7d; Will's ruling W-012 on C-008).
#print axioms Obelisk.Consequences.symmDiff_cone_eq_residual
#print axioms Obelisk.Consequences.residualVolume_eq_symmDiff
#print axioms Obelisk.Consequences.gap_change_le
#print axioms Obelisk.Consequences.room_slice
#print axioms Obelisk.Consequences.room_slice_eq_hemisphere_slice
#print axioms Obelisk.Consequences.room_slice_volume
-- Obelisk.volume_room (declared in Geometry, used by E7c) is printed in check/Axioms.lean (tracker #71).
#print axioms Obelisk.Consequences.cone_iff_roundCone_one
#print axioms Obelisk.Consequences.dual_roundCone_slope
#print axioms Obelisk.Consequences.roundCone_one_selfDual
#print axioms Obelisk.Consequences.selfDual_only_slope_one
