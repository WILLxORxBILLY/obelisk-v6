import Obelisk.DepartureMeasures

-- work item 5, session 62d1a55c, 2026-11-10 (no tracker issue; run folder
-- records/runs/20261110-departure-measures/). Kernel axioms for every declaration of the module
-- comparing the two candidate measures of "relatively departed": departure over the cone's radius
-- d/(1-h) and over the room the cylinder allows d/h. ADDED candidate encodings; neither measure is
-- selected (Will: "i think that's an empirical question"). Expected: only propext,
-- Classical.choice, Quot.sound (or none).

#print axioms Obelisk.DepartureMeasures.relDepCone
#print axioms Obelisk.DepartureMeasures.relDepRoom
#print axioms Obelisk.DepartureMeasures.relDepCone_eq_relDep
#print axioms Obelisk.DepartureMeasures.room_eq_height
#print axioms Obelisk.DepartureMeasures.relDepRoom_eq
#print axioms Obelisk.DepartureMeasures.relDepRoom_nonneg
#print axioms Obelisk.DepartureMeasures.relDepRoom_le_one
#print axioms Obelisk.DepartureMeasures.relDepRoom_mem
#print axioms Obelisk.DepartureMeasures.relDepRoom_eq_one_iff
#print axioms Obelisk.DepartureMeasures.relDepRoom_eq_zero_iff
#print axioms Obelisk.DepartureMeasures.relDepCone_eq_zero_iff
#print axioms Obelisk.DepartureMeasures.relDepCone_le
#print axioms Obelisk.DepartureMeasures.relDepCone_onWall
#print axioms Obelisk.DepartureMeasures.measures_at_height_zero
#print axioms Obelisk.DepartureMeasures.measures_eq_iff
#print axioms Obelisk.DepartureMeasures.room_lt_cone_of_gt
#print axioms Obelisk.DepartureMeasures.cone_lt_room_of_lt
#print axioms Obelisk.DepartureMeasures.relDepCone_lt_iff_same_height
#print axioms Obelisk.DepartureMeasures.relDepRoom_lt_iff_same_height
#print axioms Obelisk.DepartureMeasures.measures_agree_same_height
#print axioms Obelisk.DepartureMeasures.room_follows_cone_toward_lower
#print axioms Obelisk.DepartureMeasures.cone_follows_room_toward_higher
#print axioms Obelisk.DepartureMeasures.disagreement_direction
#print axioms Obelisk.DepartureMeasures.equal_departure_opposite
#print axioms Obelisk.DepartureMeasures.halfPl_inWall
#print axioms Obelisk.DepartureMeasures.opposite_ranking_exists
#print axioms Obelisk.DepartureMeasures.opposite_ranking_exists_of_ne
