import Obelisk.ConeFolds

-- Agent-written (Claude Code subagent alpha-trion for the session e13cf057, 2026-11-12),
-- tracker #183 (records/runs/20261112-cone-folds/RESULTS.md). Kernel axioms for the cone folds:
-- at an even split the flat-slice cone with stores returns one surface profile used twice, and
-- its arrivals fold the triangle of places onto the cells; its resting states are exactly the
-- lifts of the solutions of one surface equation, unique and level exactly when the profile is;
-- an exact resting state that is not level on four cells (sc 1/4, uptake 1, loss 120/7, gain
-- 480/11, above the fold) and its four arrangements; for the family, gain at most four (sharper:
-- 4 (1 + c)^2 with c a lower bound of the patch numbers) gives only level resting states, a
-- resting state that is not level straddles the middle level state above the fold, two cells
-- give only level resting states, and the linear part at a level profile is s on level patterns
-- and s/2 on patterns of zero sum. Every definition in the module is an ADDED candidate encoding
-- and adopts nothing. Every declaration the module adds to the environment is listed, from an
-- environment scan of the module (proof auxiliaries and equation lemmas included;
-- 147 declarations).
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false
#print axioms Obelisk.ConeFolds.answer_lt_answer
#print axioms Obelisk.ConeFolds.answer_midB
#print axioms Obelisk.ConeFolds.answer_sub_le
#print axioms Obelisk.ConeFolds.answer_sub_le._simp_1_1
#print axioms Obelisk.ConeFolds.answer_sub_le._simp_1_2
#print axioms Obelisk.ConeFolds.answer_sub_le._simp_1_3
#print axioms Obelisk.ConeFolds.answer_sub_le._simp_1_4
#print axioms Obelisk.ConeFolds.answer_sub_le._simp_1_5
#print axioms Obelisk.ConeFolds.answer_sub_le._simp_1_6
#print axioms Obelisk.ConeFolds.answer_sub_le._simp_1_7
#print axioms Obelisk.ConeFolds.answer_upB
#print axioms Obelisk.ConeFolds.arrivals_half
#print axioms Obelisk.ConeFolds.arrivals_liftB
#print axioms Obelisk.ConeFolds.exA1
#print axioms Obelisk.ConeFolds.exA2
#print axioms Obelisk.ConeFolds.exA3
#print axioms Obelisk.ConeFolds.exB
#print axioms Obelisk.ConeFolds.exB._proof_1
#print axioms Obelisk.ConeFolds.exB._proof_2
#print axioms Obelisk.ConeFolds.exB.eq_1
#print axioms Obelisk.ConeFolds.exBack1
#print axioms Obelisk.ConeFolds.exBack2
#print axioms Obelisk.ConeFolds.exBc
#print axioms Obelisk.ConeFolds.exBc.eq_1
#print axioms Obelisk.ConeFolds.exBc_eq
#print axioms Obelisk.ConeFolds.exE
#print axioms Obelisk.ConeFolds.exE._proof_1
#print axioms Obelisk.ConeFolds.exE._proof_2
#print axioms Obelisk.ConeFolds.exE.eq_1
#print axioms Obelisk.ConeFolds.exK_pos
#print axioms Obelisk.ConeFolds.exLam_pos
#print axioms Obelisk.ConeFolds.ex_above_fold
#print axioms Obelisk.ConeFolds.ex_eMid_bounds
#print axioms Obelisk.ConeFolds.ex_fixed
#print axioms Obelisk.ConeFolds.ex_four
#print axioms Obelisk.ConeFolds.ex_kEff
#print axioms Obelisk.ConeFolds.ex_not_level
#print axioms Obelisk.ConeFolds.ex_positions
#print axioms Obelisk.ConeFolds.ex_sendings
#print axioms Obelisk.ConeFolds.ex_surf
#print axioms Obelisk.ConeFolds.famBack
#print axioms Obelisk.ConeFolds.famBackD
#print axioms Obelisk.ConeFolds.famBack_eq
#print axioms Obelisk.ConeFolds.famBack_lt
#print axioms Obelisk.ConeFolds.famBack_mono
#print axioms Obelisk.ConeFolds.famBack_nonneg
#print axioms Obelisk.ConeFolds.famBack_pos
#print axioms Obelisk.ConeFolds.famBack_sub_lt
#print axioms Obelisk.ConeFolds.fam_above_mid_upper
#print axioms Obelisk.ConeFolds.fam_le_four_family
#print axioms Obelisk.ConeFolds.fam_level_of_le_four
#print axioms Obelisk.ConeFolds.fam_nonlevel_gain
#print axioms Obelisk.ConeFolds.fam_nonlevel_gain._simp_1_1
#print axioms Obelisk.ConeFolds.fam_nonlevel_gain._simp_1_2
#print axioms Obelisk.ConeFolds.fam_nonlevel_gain._simp_1_3
#print axioms Obelisk.ConeFolds.fam_nonlevel_gain._simp_1_4
#print axioms Obelisk.ConeFolds.fam_nonlevel_gain._simp_1_5
#print axioms Obelisk.ConeFolds.fam_nonlevel_gain._simp_1_6
#print axioms Obelisk.ConeFolds.fam_nonlevel_gain._simp_1_7
#print axioms Obelisk.ConeFolds.fam_nonlevel_straddles
#print axioms Obelisk.ConeFolds.fam_nonlevel_straddles._simp_1_1
#print axioms Obelisk.ConeFolds.fam_nonlevel_straddles._simp_1_2
#print axioms Obelisk.ConeFolds.fam_nonlevel_straddles._simp_1_3
#print axioms Obelisk.ConeFolds.fam_nonlevel_straddles._simp_1_4
#print axioms Obelisk.ConeFolds.fam_nonlevel_straddles._simp_1_5
#print axioms Obelisk.ConeFolds.fam_nonlevel_straddles._simp_1_6
#print axioms Obelisk.ConeFolds.fam_nonlevel_straddles._simp_1_7
#print axioms Obelisk.ConeFolds.fam_profile
#print axioms Obelisk.ConeFolds.fam_surf
#print axioms Obelisk.ConeFolds.fam_surf._simp_1_1
#print axioms Obelisk.ConeFolds.fam_surf._simp_1_2
#print axioms Obelisk.ConeFolds.fam_surf._simp_1_3
#print axioms Obelisk.ConeFolds.fam_surf._simp_1_4
#print axioms Obelisk.ConeFolds.fam_surf._simp_1_5
#print axioms Obelisk.ConeFolds.fam_surf._simp_1_6
#print axioms Obelisk.ConeFolds.fam_surf._simp_1_7
#print axioms Obelisk.ConeFolds.fixed_iff_surface
#print axioms Obelisk.ConeFolds.fixed_of_surface
#print axioms Obelisk.ConeFolds.fixed_perm
#print axioms Obelisk.ConeFolds.hasDerivAt_famBack
#print axioms Obelisk.ConeFolds.hasDerivAt_hyp1
#print axioms Obelisk.ConeFolds.hyp1
#print axioms Obelisk.ConeFolds.hyp1.eq_1
#print axioms Obelisk.ConeFolds.level_iff_patch_level
#print axioms Obelisk.ConeFolds.liftB
#print axioms Obelisk.ConeFolds.liftB.eq_1
#print axioms Obelisk.ConeFolds.liftB_pl
#print axioms Obelisk.ConeFolds.midB
#print axioms Obelisk.ConeFolds.midB_pos
#print axioms Obelisk.ConeFolds.nonlevel_extremes
#print axioms Obelisk.ConeFolds.patchNum
#print axioms Obelisk.ConeFolds.patchNum.eq_1
#print axioms Obelisk.ConeFolds.patchNum_const
#print axioms Obelisk.ConeFolds.patchNum_liftB
#print axioms Obelisk.ConeFolds.patchNum_nonneg
#print axioms Obelisk.ConeFolds.pl
#print axioms Obelisk.ConeFolds.pl._proof_1
#print axioms Obelisk.ConeFolds.pl.eq_1
#print axioms Obelisk.ConeFolds.pl_comm
#print axioms Obelisk.ConeFolds.returnAt_half
#print axioms Obelisk.ConeFolds.sendMap_eq_liftB
#print axioms Obelisk.ConeFolds.sign_down
#print axioms Obelisk.ConeFolds.sign_up
#print axioms Obelisk.ConeFolds.sum_pl
#print axioms Obelisk.ConeFolds.sum_pl._simp_1_1
#print axioms Obelisk.ConeFolds.sum_pl._simp_1_2
#print axioms Obelisk.ConeFolds.surf
#print axioms Obelisk.ConeFolds.surf._proof_1
#print axioms Obelisk.ConeFolds.surf.eq_1
#print axioms Obelisk.ConeFolds.surfF
#print axioms Obelisk.ConeFolds.surfF.eq_1
#print axioms Obelisk.ConeFolds.surfF_deriv_level
#print axioms Obelisk.ConeFolds.surfF_deriv_level._simp_1_1
#print axioms Obelisk.ConeFolds.surfF_deriv_level._simp_1_2
#print axioms Obelisk.ConeFolds.surfF_deriv_level._simp_1_3
#print axioms Obelisk.ConeFolds.surfF_deriv_level._simp_1_4
#print axioms Obelisk.ConeFolds.surfF_deriv_level._simp_1_5
#print axioms Obelisk.ConeFolds.surfF_deriv_level._simp_1_6
#print axioms Obelisk.ConeFolds.surfF_deriv_level._simp_1_7
#print axioms Obelisk.ConeFolds.surfF_deriv_zeroSum
#print axioms Obelisk.ConeFolds.surfF_hasDerivAt
#print axioms Obelisk.ConeFolds.surfF_hasDerivAt._simp_1_1
#print axioms Obelisk.ConeFolds.surfF_hasDerivAt._simp_1_2
#print axioms Obelisk.ConeFolds.surfF_hasDerivAt._simp_1_3
#print axioms Obelisk.ConeFolds.surfF_hasDerivAt._simp_1_4
#print axioms Obelisk.ConeFolds.surfF_hasDerivAt._simp_1_5
#print axioms Obelisk.ConeFolds.surfF_hasDerivAt._simp_1_6
#print axioms Obelisk.ConeFolds.surfF_hasDerivAt._simp_1_7
#print axioms Obelisk.ConeFolds.surfF_hasDerivAt._simp_1_8
#print axioms Obelisk.ConeFolds.surf_eq_surfF
#print axioms Obelisk.ConeFolds.surf_hasDerivAt
#print axioms Obelisk.ConeFolds.surf_perm
#print axioms Obelisk.ConeFolds.surface_of_fixed
#print axioms Obelisk.ConeFolds.surface_unique
#print axioms Obelisk.ConeFolds.two_cells_level
#print axioms Obelisk.ConeFolds.two_ineq
#print axioms Obelisk.ConeFolds.two_ineq_st
#print axioms Obelisk.ConeFolds.two_key
#print axioms Obelisk.ConeFolds.two_key._simp_1_1
#print axioms Obelisk.ConeFolds.two_key._simp_1_2
#print axioms Obelisk.ConeFolds.two_key._simp_1_3
#print axioms Obelisk.ConeFolds.two_key._simp_1_4
#print axioms Obelisk.ConeFolds.two_key._simp_1_5
#print axioms Obelisk.ConeFolds.two_key._simp_1_6
#print axioms Obelisk.ConeFolds.two_key._simp_1_7
#print axioms Obelisk.ConeFolds.upB
#print axioms Obelisk.ConeFolds.weight_half
