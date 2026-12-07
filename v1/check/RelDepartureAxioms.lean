import Obelisk.RelDeparture

-- Kernel axioms for milestone 1: the interior share depends only on relative departure.
-- Proves a consequence of the existing geometry, not empirical applicability.
#print axioms Obelisk.Interior.toPoint_in_cone_of_departure_zero
#print axioms Obelisk.Interior.iotaE_eq_zero_of_departure_zero
#print axioms Obelisk.Interior.interior_share_relDep
#print axioms Obelisk.Interior.segA_eq_aOf

-- 2026-11-11 (agent-written, seal, tracker #132): complete coverage. The lines below print every
-- theorem and lemma written in Obelisk/RelDeparture.lean that the lines above did not (1), found by an
-- environment scan of the module checked against the source. No private or auxiliary theorem is
-- written in this module, so none is left unprinted.
#print axioms Obelisk.Interior.relDeparture_pos
