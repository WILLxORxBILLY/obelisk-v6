import Obelisk.Attraction

-- Kernel axioms for the attraction module (tracker #72): two cells never push apart. For the tent,
-- the sector and the sweep, turning one cell about the axis away from the other (same height, same
-- distance from the axis) never lowers the pair's drawn volume (research packet #30, T1); while the
-- wedges are apart the volume does not change at all. Candidate-rule facts with proof status only;
-- adopts no definition, selects no drawing rule, and does not encode W-030's law of motion.
#print axioms Obelisk.Interior.wallRefl
#print axioms Obelisk.Interior.inner_wallRefl_left
#print axioms Obelisk.Interior.inner_wallRefl_n
#print axioms Obelisk.Interior.wallRefl_wallRefl
#print axioms Obelisk.Interior.inner_wallRefl_comm
#print axioms Obelisk.Interior.inner_wallRefl_wallRefl
#print axioms Obelisk.Interior.norm_wallRefl
#print axioms Obelisk.Interior.wallRefl_of_inner_eq_zero
#print axioms Obelisk.Interior.wallReflLin
#print axioms Obelisk.Interior.wallRefl_sub
#print axioms Obelisk.Interior.wallRefl_smul
#print axioms Obelisk.Interior.wallReflIsom
#print axioms Obelisk.Interior.wallReflPt
#print axioms Obelisk.Interior.wallReflPt_wallReflPt
#print axioms Obelisk.Interior.wallReflEquiv
#print axioms Obelisk.Interior.measurePreserving_wallReflEquiv
#print axioms Obelisk.Interior.volume_preimage_wallReflPt
#print axioms Obelisk.Interior.wallReflPt_mem_cone
#print axioms Obelisk.Interior.norm_wallRefl_sub_le
#print axioms Obelisk.Interior.WallEquivariant
#print axioms Obelisk.Interior.WallPolarized
#print axioms Obelisk.Interior.mem_wallReflPt_iff
#print axioms Obelisk.Interior.preimage_oneCell_wallReflPt
#print axioms Obelisk.Interior.oneCell_polarized
#print axioms Obelisk.Interior.wallReflPtLin
#print axioms Obelisk.Interior.wallReflPtLin_apply
#print axioms Obelisk.Interior.shadowOf_wallEquivariant
#print axioms Obelisk.Interior.shadowOf_wallPolarized
#print axioms Obelisk.Interior.pair_fromA_wallReflPt_left
#print axioms Obelisk.Interior.pair_fromA_sub_wallReflPt
#print axioms Obelisk.Interior.distA_wallReflPt
#print axioms Obelisk.Interior.Cdir_wallEquivariant
#print axioms Obelisk.Interior.Sec_wallEquivariant
#print axioms Obelisk.Interior.Cdir_wallPolarized
#print axioms Obelisk.Interior.Sec_wallPolarized
#print axioms Obelisk.Interior.sweep_wallEquivariant
#print axioms Obelisk.Interior.sweep_wallPolarized
#print axioms Obelisk.Interior.exists_wall
#print axioms Obelisk.Interior.volume_oneCell_eq
#print axioms Obelisk.Interior.shadowOf_volume_oneCell_eq
#print axioms Obelisk.Interior.Sec_volume_oneCell_eq
#print axioms Obelisk.Interior.sweep_volume_oneCell_eq
#print axioms Obelisk.Interior.halfWidth_eq_of
#print axioms Obelisk.Interior.volume_pair_eq_of_apart
#print axioms Obelisk.Interior.shadowOf_volume_pair_eq_of_apart
#print axioms Obelisk.Interior.Sec_volume_pair_eq_of_apart
#print axioms Obelisk.Interior.sweep_volume_pair_eq_of_apart
#print axioms Obelisk.Interior.measure_union_add_inter_le_any
#print axioms Obelisk.Interior.volume_wall_split
#print axioms Obelisk.Interior.unionRule_pair
#print axioms Obelisk.Interior.volume_pair_le_wallRefl
#print axioms Obelisk.Interior.inner_le_inner_of_angle_le
#print axioms Obelisk.Interior.volume_pair_mono_angle
#print axioms Obelisk.Interior.volume_pair_mono_angle_left
#print axioms Obelisk.Interior.shadowOf_volume_pair_mono_angle
#print axioms Obelisk.Interior.Sec_volume_pair_mono_angle
#print axioms Obelisk.Interior.sweep_volume_pair_mono_angle
#print axioms Obelisk.Interior.unionGap_pair_mono_angle
#print axioms Obelisk.Interior.pair_volume_ne_top
#print axioms Obelisk.Interior.shadowOf_gap_pair_mono_angle
#print axioms Obelisk.Interior.Sec_gap_pair_mono_angle
#print axioms Obelisk.Interior.sweep_gap_pair_mono_angle
#print axioms Obelisk.Interior.volume_pair_le_of_apart
#print axioms Obelisk.Interior.shadowOf_volume_pair_le_of_apart
#print axioms Obelisk.Interior.Sec_volume_pair_le_of_apart
#print axioms Obelisk.Interior.sweep_volume_pair_le_of_apart
