import Obelisk.Arrangement

-- Kernel axioms for the two-regime joint-share result: relative arrangement matters.
-- Proves a consequence of the existing geometry, not empirical applicability.
#print axioms Obelisk.Interior.carved_union_pair
#print axioms Obelisk.Interior.carved_subset_of_same_dir
#print axioms Obelisk.Interior.iotaE_pair_same_dir
#print axioms Obelisk.Interior.interior_share_pair_same_dir
#print axioms Obelisk.Interior.carved_disjoint_of_antipodal
#print axioms Obelisk.Interior.iotaE_pair_antipodal
#print axioms Obelisk.Interior.interior_share_pair_antipodal
#print axioms Obelisk.Interior.iotaE_single_pos
#print axioms Obelisk.Interior.arrangement_matters
#print axioms Obelisk.Interior.exists_pair_indistinguishable_by_singleton_share
#print axioms Obelisk.Interior.no_joint_share_from_singleton_shares

-- 2026-11-11 (agent-written, seal, tracker #132): complete coverage. The lines below print every
-- theorem and lemma written in Obelisk/Arrangement.lean that the lines above did not (15), found by an
-- environment scan of the module checked against the source. No private or auxiliary theorem is
-- written in this module, so none is left unprinted.
#print axioms Obelisk.Interior.F_one_pos
#print axioms Obelisk.Interior.carved_single_measurableSet
#print axioms Obelisk.Interior.dirVec_add_pi
#print axioms Obelisk.Interior.iotaE_single_mono
#print axioms Obelisk.Interior.localDir_eq_globalDir_add_pi
#print axioms Obelisk.Interior.wOpp_dep
#print axioms Obelisk.Interior.wOpp_outside
#print axioms Obelisk.Interior.wSame_dep
#print axioms Obelisk.Interior.wSame_outside
#print axioms Obelisk.Interior.witness_joint_ne
#print axioms Obelisk.Interior.witness_joint_opp
#print axioms Obelisk.Interior.witness_joint_same
#print axioms Obelisk.Interior.witness_single_plA
#print axioms Obelisk.Interior.witness_single_wOpp
#print axioms Obelisk.Interior.witness_single_wSame
