import Obelisk.WeekFacts

-- Kernel axioms for this week's candidate-rule facts (research packets #17, #18, #19 as corrected
-- by review; tracker #23). Candidate-rule facts only; adopts no definition and selects no drawing rule.
#print axioms Obelisk.Interior.vcone
#print axioms Obelisk.Interior.sweep
#print axioms Obelisk.Interior.towardA_eq_lineMap
#print axioms Obelisk.Interior.sweep_eq
#print axioms Obelisk.Interior.convex_vcone
#print axioms Obelisk.Interior.convex_sweep
#print axioms Obelisk.Interior.apex_mem_slab
#print axioms Obelisk.Interior.apex_mem_sweep
#print axioms Obelisk.Interior.mem_sweep_self
#print axioms Obelisk.Interior.distA_apex
#print axioms Obelisk.Interior.apex_mem_shadowOf
#print axioms Obelisk.Interior.apex_mem_Sec
#print axioms Obelisk.Interior.starConvex_cone
#print axioms Obelisk.Interior.starConvex_shadowOf
#print axioms Obelisk.Interior.starConvex_Sec
#print axioms Obelisk.Interior.starConvex_sweep
#print axioms Obelisk.Interior.starConvex_unionRule
#print axioms Obelisk.Interior.starConvex_unionRule_shadowOf
#print axioms Obelisk.Interior.starConvex_unionRule_Sec
#print axioms Obelisk.Interior.starConvex_unionRule_sweep
#print axioms Obelisk.Interior.starConvex_drawn_shadowCl
#print axioms Obelisk.Interior.starConvex_drawn_sectorCl
#print axioms Obelisk.Interior.iotaL_eq_iotaE
#print axioms Obelisk.Interior.mem_ray_of_starConvex
#print axioms Obelisk.Interior.mem_sweep_below
#print axioms Obelisk.Interior.sweep_hereditary
#print axioms Obelisk.Interior.sweep_cone
#print axioms Obelisk.Interior.unionRule_insert_subset
#print axioms Obelisk.Interior.straightDown_of_vertical
#print axioms Obelisk.Interior.sweep_straightDown
#print axioms Obelisk.Interior.volume_sweep_straightDown
#print axioms Obelisk.Interior.Sec_isGreatest
#print axioms Obelisk.Interior.ball_not_subset_Sec
#print axioms Obelisk.Interior.rim_mem_cone
#print axioms Obelisk.Interior.shadowOf_not_subset_Sec
#print axioms Obelisk.Interior.shadowOf_subset_Sec_iff
#print axioms Obelisk.Interior.not_convex_cone_union_Sec
#print axioms Obelisk.Interior.lpair
#print axioms Obelisk.Interior.reflectA
#print axioms Obelisk.Interior.reflectPt
#print axioms Obelisk.Interior.lpair_eq_pair_reflectA
#print axioms Obelisk.Interior.fromA_reflectPt
#print axioms Obelisk.Interior.reflectPt_reflectPt
#print axioms Obelisk.Interior.reflectPt_mem_cone_iff
#print axioms Obelisk.Interior.exprInteriorL
#print axioms Obelisk.Interior.exprInteriorL_eq_preimage
#print axioms Obelisk.Interior.carvedL_eq_image
#print axioms Obelisk.Interior.irvL
#print axioms Obelisk.Interior.reflectLin
#print axioms Obelisk.Interior.reflectLin_apply
#print axioms Obelisk.Interior.det_reflectLin
#print axioms Obelisk.Interior.volume_preimage_reflectPt
#print axioms Obelisk.Interior.irvL_eq_irv
-- §7, #31 T3 (tracker #33): the volume form of a "never" property equals its set form, abstractly,
-- under the explicit separation hypothesis NeighbourSeparates (the step #31 T3 derives from its facts 1-3). Research consequence encoded
-- with proof status only; the hypothesis is proved and the statements instantiated for the tent, the sector and the sweep
-- in Obelisk/NeverRaisesInstances.lean (tracker #42, check/NeverRaisesInstancesAxioms.lean).
#print axioms Obelisk.Interior.NeverRaises
#print axioms Obelisk.Interior.ContainsTargets
#print axioms Obelisk.Interior.NeighbourSeparates
#print axioms Obelisk.Interior.containsTargets_of_neverRaises
#print axioms Obelisk.Interior.neverRaises_of_containsTargets
#print axioms Obelisk.Interior.neverRaises_iff_containsTargets
#print axioms Obelisk.Interior.downTargets
#print axioms Obelisk.Interior.straightDown_iff_vertical
#print axioms Obelisk.Interior.sweep_neverRaises_down
