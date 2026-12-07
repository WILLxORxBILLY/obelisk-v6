import Obelisk.Wedges

-- Kernel axioms for the wedges module (tracker #66): every candidate drawing's region outside the
-- closed cone lies within arccos(1/R) of the cell's azimuth; apart wedges meet only inside the cone;
-- drawn volumes and gaps then add. Candidate-rule facts with proof status only; adopts no definition
-- and selects no drawing rule.
#print axioms Obelisk.Interior.tanHalf
#print axioms Obelisk.Interior.cone_subset_tanHalf
#print axioms Obelisk.Interior.convex_tanHalf
#print axioms Obelisk.Interior.TanClosed
#print axioms Obelisk.Interior.WedgeBounded
#print axioms Obelisk.Interior.shadowOf_tanClosed
#print axioms Obelisk.Interior.Sec_tanClosed
#print axioms Obelisk.Interior.sweep_tanClosed
#print axioms Obelisk.Interior.shadowOf_wedgeBounded
#print axioms Obelisk.Interior.Sec_wedgeBounded
#print axioms Obelisk.Interior.sweep_wedgeBounded
#print axioms Obelisk.Interior.wedge
#print axioms Obelisk.Interior.isOpen_wedge
#print axioms Obelisk.Interior.mem_wedge_of_tan
#print axioms Obelisk.Interior.diff_cone_subset_wedge
#print axioms Obelisk.Interior.shadowOf_diff_cone_subset_wedge
#print axioms Obelisk.Interior.Sec_diff_cone_subset_wedge
#print axioms Obelisk.Interior.sweep_diff_cone_subset_wedge
#print axioms Obelisk.Interior.halfWidth
#print axioms Obelisk.Interior.wedge_eq_empty_of_le
#print axioms Obelisk.Interior.mem_wedge_iff_angle
#print axioms Obelisk.Interior.angle_lt_halfWidth
#print axioms Obelisk.Interior.WedgesApart
#print axioms Obelisk.Interior.wedgesApart_comm
#print axioms Obelisk.Interior.wedge_inter_wedge_eq_empty
#print axioms Obelisk.Interior.inter_subset_cone
#print axioms Obelisk.Interior.shadowOf_inter_subset_cone
#print axioms Obelisk.Interior.Sec_inter_subset_cone
#print axioms Obelisk.Interior.sweep_inter_subset_cone
#print axioms Obelisk.Interior.measure_union_add_of_separated
#print axioms Obelisk.Interior.unionRule_union
#print axioms Obelisk.Interior.cone_subset_unionRule
#print axioms Obelisk.Interior.volume_unionRule_union
#print axioms Obelisk.Interior.volume_unionRule_pair
#print axioms Obelisk.Interior.shadowOf_volume_pair
#print axioms Obelisk.Interior.Sec_volume_pair
#print axioms Obelisk.Interior.sweep_volume_pair
#print axioms Obelisk.Interior.unionGap
#print axioms Obelisk.Interior.gapOf_shadowCl_eq
#print axioms Obelisk.Interior.gapOf_sectorCl_eq
#print axioms Obelisk.Interior.unionGap_empty
#print axioms Obelisk.Interior.volume_unionRule_union_ne_top
#print axioms Obelisk.Interior.unionGap_union
#print axioms Obelisk.Interior.unionGap_insert_lone
#print axioms Obelisk.Interior.volume_unionRule_ne_top_of_finite
#print axioms Obelisk.Interior.unionGap_biUnion
#print axioms Obelisk.Interior.unionGap_finset
#print axioms Obelisk.Interior.shadowOf_oneCell_ne_top
#print axioms Obelisk.Interior.Sec_oneCell_ne_top
#print axioms Obelisk.Interior.sweep_oneCell_ne_top
#print axioms Obelisk.Interior.shadowOf_gap_groups
#print axioms Obelisk.Interior.Sec_gap_groups
#print axioms Obelisk.Interior.sweep_gap_groups
#print axioms Obelisk.Interior.shadowOf_gap_finset
#print axioms Obelisk.Interior.Sec_gap_finset
#print axioms Obelisk.Interior.sweep_gap_finset
#print axioms Obelisk.Interior.shadowOf_gap_lone
#print axioms Obelisk.Interior.Sec_gap_lone
#print axioms Obelisk.Interior.sweep_gap_lone
