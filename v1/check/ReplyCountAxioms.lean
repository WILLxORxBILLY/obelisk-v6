import Obelisk.ReplyCount

-- Agent-written (Claude Code subagent alpha-trion for the session e13cf057, 2026-11-12),
-- tracker #185 (records/runs/20261112-reply-count/RESULTS.md). Kernel axioms for the reply's
-- count: a reply shared out among the places that fed the patch returns the place weights times
-- the share (any lossless medium, any positive place weights), so the largest value is the share
-- and the switch is at gain times share one, in C-057's flat slice and in C-059's cone round the
-- axis alike; heard in full with every place one unit the surface form is n latA plus a half on
-- the diagonal, at an even split a quarter everywhere plus (n + 2)/4 on the diagonal with values
-- (n + 1)/2 = places / cells and (n + 2)/4, and for any lossless medium its largest value is at
-- least places / cells; the three thresholds side by side; and the cone with stores shared out,
-- whose level resting states are the one-place family's with the full gain at every split. Every
-- definition in the module is an ADDED candidate encoding and adopts nothing. Every declaration
-- the module adds to the environment is listed, from an environment scan of the module (proof
-- auxiliaries and equation lemmas included; 79 declarations).
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false
#print axioms Obelisk.ReplyCount.K_zero_of_feed
#print axioms Obelisk.ReplyCount.axis_contrast
#print axioms Obelisk.ReplyCount.card_place
#print axioms Obelisk.ReplyCount.card_place._simp_1_1
#print axioms Obelisk.ReplyCount.castK_diag
#print axioms Obelisk.ReplyCount.fam_level_rest_iff
#print axioms Obelisk.ReplyCount.feed_cancel
#print axioms Obelisk.ReplyCount.feed_cancel._simp_1_1
#print axioms Obelisk.ReplyCount.feed_cancel._simp_1_2
#print axioms Obelisk.ReplyCount.feed_cancel._simp_1_3
#print axioms Obelisk.ReplyCount.feed_cancel._simp_1_4
#print axioms Obelisk.ReplyCount.feed_cancel._simp_1_5
#print axioms Obelisk.ReplyCount.feed_cancel._simp_1_6
#print axioms Obelisk.ReplyCount.feed_cancel._simp_1_7
#print axioms Obelisk.ReplyCount.fold_gain_iff
#print axioms Obelisk.ReplyCount.fullT
#print axioms Obelisk.ReplyCount.fullT.eq_1
#print axioms Obelisk.ReplyCount.fullT_eq
#print axioms Obelisk.ReplyCount.full_switch
#print axioms Obelisk.ReplyCount.full_switch_any
#print axioms Obelisk.ReplyCount.full_switch_of
#print axioms Obelisk.ReplyCount.ind_eq
#print axioms Obelisk.ReplyCount.le_sum_rho
#print axioms Obelisk.ReplyCount.reach_nonneg
#print axioms Obelisk.ReplyCount.sharedSys
#print axioms Obelisk.ReplyCount.sharedSys.eq_1
#print axioms Obelisk.ReplyCount.sharedSys_arrivals_level
#print axioms Obelisk.ReplyCount.sharedSys_level
#print axioms Obelisk.ReplyCount.sharedSys_uniform
#print axioms Obelisk.ReplyCount.sharedT
#print axioms Obelisk.ReplyCount.sharedT_eig_abs_le
#print axioms Obelisk.ReplyCount.sharedT_eig_mem
#print axioms Obelisk.ReplyCount.sharedT_isTop
#print axioms Obelisk.ReplyCount.sharedT_left
#print axioms Obelisk.ReplyCount.sharedT_left_unif
#print axioms Obelisk.ReplyCount.sharedT_no_more
#print axioms Obelisk.ReplyCount.sharedT_nonneg
#print axioms Obelisk.ReplyCount.sharedT_right
#print axioms Obelisk.ReplyCount.sharedT_right_unif
#print axioms Obelisk.ReplyCount.shared_axis_level_fixed_iff
#print axioms Obelisk.ReplyCount.shared_axis_switch
#print axioms Obelisk.ReplyCount.shared_cone_level_fixed_iff
#print axioms Obelisk.ReplyCount.shared_flat_switch
#print axioms Obelisk.ReplyCount.shared_fold_above
#print axioms Obelisk.ReplyCount.shared_fold_at
#print axioms Obelisk.ReplyCount.shared_fold_below
#print axioms Obelisk.ReplyCount.shared_fold_low
#print axioms Obelisk.ReplyCount.shared_level_fixed_iff
#print axioms Obelisk.ReplyCount.shared_no_switch_of
#print axioms Obelisk.ReplyCount.shared_surface_top
#print axioms Obelisk.ReplyCount.shared_switch
#print axioms Obelisk.ReplyCount.shared_switch_of
#print axioms Obelisk.ReplyCount.shared_switch_surface
#print axioms Obelisk.ReplyCount.sum_K_mul_const
#print axioms Obelisk.ReplyCount.sum_rho_le
#print axioms Obelisk.ReplyCount.three_flat
#print axioms Obelisk.ReplyCount.unitForm
#print axioms Obelisk.ReplyCount.unitForm_eq
#print axioms Obelisk.ReplyCount.unitForm_eq._simp_1_1
#print axioms Obelisk.ReplyCount.unitForm_eq._simp_1_2
#print axioms Obelisk.ReplyCount.unitForm_eq._simp_1_3
#print axioms Obelisk.ReplyCount.unitForm_eq._simp_1_4
#print axioms Obelisk.ReplyCount.unitForm_eq._simp_1_5
#print axioms Obelisk.ReplyCount.unitForm_eq._simp_1_6
#print axioms Obelisk.ReplyCount.unitForm_eq._simp_1_7
#print axioms Obelisk.ReplyCount.unitForm_eq._simp_1_8
#print axioms Obelisk.ReplyCount.unitForm_half
#print axioms Obelisk.ReplyCount.unitForm_nonneg
#print axioms Obelisk.ReplyCount.unit_apply
#print axioms Obelisk.ReplyCount.unit_apply._simp_1_1
#print axioms Obelisk.ReplyCount.unit_apply._simp_1_2
#print axioms Obelisk.ReplyCount.unit_bound
#print axioms Obelisk.ReplyCount.unit_level
#print axioms Obelisk.ReplyCount.unit_level_iff
#print axioms Obelisk.ReplyCount.unit_lower
#print axioms Obelisk.ReplyCount.unit_spectrum
#print axioms Obelisk.ReplyCount.unit_top_eq
#print axioms Obelisk.ReplyCount.unit_zero_sum
#print axioms Obelisk.ReplyCount.wsum_pos
