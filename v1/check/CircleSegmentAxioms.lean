import Obelisk.CircleSegment

-- Kernel axioms for the single-expression circle-segment formula.
-- Proves a consequence of the existing geometry, not empirical applicability.
#print axioms Obelisk.Interior.volume_cap_e0
#print axioms Obelisk.Interior.volume_coneOver
#print axioms Obelisk.Interior.carvedClosed_eq_coneOver
#print axioms Obelisk.Interior.interior_share_single
#print axioms Obelisk.Interior.segA
#print axioms Obelisk.Interior.baseCap
#print axioms Obelisk.Interior.volume_baseCap

-- 2026-11-11 (agent-written, seal, tracker #132): complete coverage. The lines below print every
-- theorem and lemma written in Obelisk/CircleSegment.lean that the lines above did not (22), found by an
-- environment scan of the module checked against the source. No private or auxiliary theorem is
-- written in this module, so none is left unprinted.
#print axioms Obelisk.Interior.axisDist_eq
#print axioms Obelisk.Interior.baseCap_preimage_e0
#print axioms Obelisk.Interior.carved_pair
#print axioms Obelisk.Interior.conj_rotLin
#print axioms Obelisk.Interior.inner_e0
#print axioms Obelisk.Interior.integral_sqrt_cap
#print axioms Obelisk.Interior.isCompact_baseCap
#print axioms Obelisk.Interior.measurableSet_coneOver_of_isCompact
#print axioms Obelisk.Interior.measurePreserving_plane_ofLp_finTwo
#print axioms Obelisk.Interior.norm_sq_ofLp
#print axioms Obelisk.Interior.ofLp_sq_eq_one_of_norm
#print axioms Obelisk.Interior.rotFun_sq
#print axioms Obelisk.Interior.rotIsom_e0
#print axioms Obelisk.Interior.rotLin_conj
#print axioms Obelisk.Interior.rotLin_e0
#print axioms Obelisk.Interior.segA_lt_one
#print axioms Obelisk.Interior.segA_pos
#print axioms Obelisk.Interior.segment_area_nonneg
#print axioms Obelisk.Interior.volume_carved_eq_carvedClosed
#print axioms Obelisk.Interior.volume_graph_zero
#print axioms Obelisk.Interior.volume_region_between_cc_eq_integral
#print axioms Obelisk.Interior.volume_region_between_cc_eq_lintegral
