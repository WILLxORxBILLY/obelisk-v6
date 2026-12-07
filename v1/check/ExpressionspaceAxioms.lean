import Obelisk.Expressionspace

-- work item 1 / 5, session 62d1a55c, 2026-11-10 (no tracker issue; run folder
-- records/runs/20261110-expressionspace/). Kernel axioms for every declaration of the
-- expressionspace module: the in-wall cell domain (straight cylinder of radius 1 rising from the
-- cone's bottom edge), its region, which moves keep a cell inside, and which can still raise the
-- tent, sector and sweep drawn volumes beside an in-wall neighbour. ADDED candidate encodings and
-- research consequences with proof status only; adopts nothing, selects no drawing and no motion.
-- Expected: only propext, Classical.choice, Quot.sound (or none).

#print axioms Obelisk.Expressionspace.InWall
#print axioms Obelisk.Expressionspace.InWallStrict
#print axioms Obelisk.Expressionspace.exprRegion
#print axioms Obelisk.Expressionspace.WallCells
#print axioms Obelisk.Expressionspace.mkPl
#print axioms Obelisk.Expressionspace.InWall.isCell
#print axioms Obelisk.Expressionspace.InWall.axisDist_le
#print axioms Obelisk.Expressionspace.toPoint_mem_exprRegion_iff
#print axioms Obelisk.Expressionspace.exprRegionStrict
#print axioms Obelisk.Expressionspace.toPoint_mem_exprRegionStrict_iff
#print axioms Obelisk.Expressionspace.exprRegion_subset_cylinder
#print axioms Obelisk.Expressionspace.exprRegion_diff_cone
#print axioms Obelisk.Expressionspace.exprRegion_inter_cone
#print axioms Obelisk.Expressionspace.volume_room_cited
#print axioms Obelisk.Expressionspace.WallCells.inWall
#print axioms Obelisk.Expressionspace.WallCells.placesAt_subset
#print axioms Obelisk.Expressionspace.InWall.departure_le_height
#print axioms Obelisk.Expressionspace.departure_eq_height_iff
#print axioms Obelisk.Expressionspace.InWall.departure_eq_zero_of_height_zero
#print axioms Obelisk.Expressionspace.InWall.axisDist_eq_one_of_height_zero
#print axioms Obelisk.Expressionspace.InWall.toPoint_mem_cone_of_height_zero
#print axioms Obelisk.Expressionspace.InWall.relDep_le
#print axioms Obelisk.Expressionspace.mvSlide_inWall
#print axioms Obelisk.Expressionspace.mvSlide_inWallStrict
#print axioms Obelisk.Expressionspace.mvToward_inWall_iff
#print axioms Obelisk.Expressionspace.mvToward_inWallStrict
#print axioms Obelisk.Expressionspace.mvTurn_inWall_iff
#print axioms Obelisk.Expressionspace.mvTurn_inWallStrict_iff
#print axioms Obelisk.Expressionspace.mvDown_inWall_iff
#print axioms Obelisk.Expressionspace.mvDown_inWall_iff'
#print axioms Obelisk.Expressionspace.mvRise_inWall_iff
#print axioms Obelisk.Expressionspace.mvRise_axisDist_le
#print axioms Obelisk.Expressionspace.mvRise_axisDist_lt
#print axioms Obelisk.Expressionspace.mvRise_inWallStrict
#print axioms Obelisk.Expressionspace.mvSlide_inWall_neverRaises
#print axioms Obelisk.Expressionspace.mvToward_inWall_neverRaises
#print axioms Obelisk.Expressionspace.downPl_not_inWall
#print axioms Obelisk.Expressionspace.downNbPl_not_inWall
#print axioms Obelisk.Expressionspace.downPl'_not_inWall
#print axioms Obelisk.Expressionspace.mem_shadowOf_below
#print axioms Obelisk.Expressionspace.mvDown_mem_shadowOf
#print axioms Obelisk.Expressionspace.mvDown_shadowOf_neverRaises_inWall
#print axioms Obelisk.Expressionspace.mvDown_shadowOf_lone_lt_inWall
#print axioms Obelisk.Expressionspace.mvDown_sweep_neverRaises_inWall
#print axioms Obelisk.Expressionspace.toPoint_mkPl_push
#print axioms Obelisk.Expressionspace.mkPl_isCell_of_gt
#print axioms Obelisk.Expressionspace.ne_of_axisDist_ne
#print axioms Obelisk.Expressionspace.ne_of_height_ne
#print axioms Obelisk.Expressionspace.mvDown_Sec_canRaise_inWall
#print axioms Obelisk.Expressionspace.mvTurn_shadowOf_canRaise_inWall
#print axioms Obelisk.Expressionspace.mvTurn_Sec_canRaise_inWall
#print axioms Obelisk.Expressionspace.mvTurn_sweep_canRaise_inWall
#print axioms Obelisk.Expressionspace.mvTurn_slideHalf_ne
#print axioms Obelisk.Expressionspace.canRaise_of_cover_tilt
#print axioms Obelisk.Expressionspace.canRaise_of_tilt_lt_inWall
#print axioms Obelisk.Expressionspace.canRaise_of_tilt_lt_above
#print axioms Obelisk.Expressionspace.shadowOf_canRaise_of_tilt_lt_inWall
#print axioms Obelisk.Expressionspace.Sec_canRaise_of_tilt_lt_inWall
#print axioms Obelisk.Expressionspace.sweep_canRaise_of_tilt_lt_inWall
#print axioms Obelisk.Expressionspace.shadowOf_canRaise_of_tilt_lt_above
#print axioms Obelisk.Expressionspace.sweep_canRaise_of_tilt_lt_above
#print axioms Obelisk.Expressionspace.mvRise_canRaise_inWall
#print axioms Obelisk.Expressionspace.mvRise_canRaise_above
#print axioms Obelisk.Expressionspace.Sec_onWall_cover_eq
#print axioms Obelisk.Expressionspace.Sec_onWall_cover_eq_place

-- tracker #132, 2026-11-11 (agent-written; ratchet for the Claude Code session 62d1a55c): the
-- lines below complete this report from an environment scan of the module (every constant the
-- module adds to the environment: definitions, structure fields and auxiliaries, generated
-- equation lemmas). The lines above already named every theorem and lemma written in the source.
set_option linter.auxLemma false

#print axioms Obelisk.Expressionspace.WallCells.mk
#print axioms Obelisk.Expressionspace.WallCells._sizeOf_1
#print axioms Obelisk.Expressionspace.WallCells._sizeOf_inst
#print axioms Obelisk.Expressionspace.WallCells.casesOn
#print axioms Obelisk.Expressionspace.WallCells.ctorIdx
#print axioms Obelisk.Expressionspace.WallCells.mk._flat_ctor
#print axioms Obelisk.Expressionspace.WallCells.mk.noConfusion
#print axioms Obelisk.Expressionspace.WallCells.noConfusion
#print axioms Obelisk.Expressionspace.WallCells.noConfusionType
#print axioms Obelisk.Expressionspace.WallCells.recOn
#print axioms Obelisk.Expressionspace.WallCells.toCells
#print axioms Obelisk.Expressionspace.exprRegion_subset_cylinder.match_1_1
#print axioms Obelisk.Expressionspace.WallCells.rec
#print axioms Obelisk.Expressionspace.Sec_onWall_cover_eq._simp_1_1
#print axioms Obelisk.Expressionspace.Sec_onWall_cover_eq._simp_1_2
#print axioms Obelisk.Expressionspace.Sec_onWall_cover_eq._simp_1_3
#print axioms Obelisk.Expressionspace.Sec_onWall_cover_eq._simp_1_4
#print axioms Obelisk.Expressionspace.Sec_onWall_cover_eq._simp_1_5
#print axioms Obelisk.Expressionspace.Sec_onWall_cover_eq._simp_1_6
#print axioms Obelisk.Expressionspace.Sec_onWall_cover_eq._simp_1_7
#print axioms Obelisk.Expressionspace.WallCells.inside_wall
#print axioms Obelisk.Expressionspace.WallCells.mk.inj
#print axioms Obelisk.Expressionspace.WallCells.mk.injEq
#print axioms Obelisk.Expressionspace.WallCells.mk.sizeOf_spec
