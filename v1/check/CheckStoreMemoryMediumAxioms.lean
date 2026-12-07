import Obelisk.CheckStoreMemoryMedium

-- Agent-written (Claude Code session e13cf057, 2026-11-12), tracker #171
-- (records/runs/20261112-theorist-check-intake/RESULTS.md). Kernel axioms for the research
-- session's theorist check of the store, the memory family and the medium (sharpens C-045, C-049, C-042), tracker #163,
-- taken into the proof tree unchanged. Every definition in the module is an ADDED candidate
-- encoding and adopts nothing. Listed: every declaration the module adds to the environment,
-- from an environment scan of the built module (80 of 85; left out are 3 private
-- auxiliaries generated for pattern matches or notation and 2 code-generation auxiliaries,
-- which are not statements of the module).
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false

#print axioms Obelisk.InteriorStore.plainRate.eq_1
#print axioms Obelisk.TheoristCheck.T3.branch_condition
#print axioms Obelisk.TheoristCheck.T3.deviation_decay
#print axioms Obelisk.TheoristCheck.T3.fold_unique
#print axioms Obelisk.TheoristCheck.T3.fold_value
#print axioms Obelisk.TheoristCheck.T3.hardening_subadditive
#print axioms Obelisk.TheoristCheck.T3.hardening_vs_leak
#print axioms Obelisk.TheoristCheck.T3.headingPath
#print axioms Obelisk.TheoristCheck.T3.headingPath.eq_1
#print axioms Obelisk.TheoristCheck.T3.headingPath_area_zero
#print axioms Obelisk.TheoristCheck.T3.headingPath_closed
#print axioms Obelisk.TheoristCheck.T3.headingTot_step
#print axioms Obelisk.TheoristCheck.T3.heading_matrix_eigen
#print axioms Obelisk.TheoristCheck.T3.heading_matrix_stochastic
#print axioms Obelisk.TheoristCheck.T3.imbalance_even_split
#print axioms Obelisk.TheoristCheck.T3.leakIter
#print axioms Obelisk.TheoristCheck.T3.leakIter._f
#print axioms Obelisk.TheoristCheck.T3.leakIter._sunfold
#print axioms Obelisk.TheoristCheck.T3.leakIter.eq_1
#print axioms Obelisk.TheoristCheck.T3.leakIter.eq_2
#print axioms Obelisk.TheoristCheck.T3.leakIter.eq_def
#print axioms Obelisk.TheoristCheck.T3.leakIter_additive
#print axioms Obelisk.TheoristCheck.T3.leakIter_additive._simp_1_1
#print axioms Obelisk.TheoristCheck.T3.leakIter_conv
#print axioms Obelisk.TheoristCheck.T3.leakIter_conv._proof_1_4
#print axioms Obelisk.TheoristCheck.T3.leakIter_conv._proof_1_5
#print axioms Obelisk.TheoristCheck.T3.leak_conv
#print axioms Obelisk.TheoristCheck.T3.levyArea
#print axioms Obelisk.TheoristCheck.T3.levyArea._proof_1
#print axioms Obelisk.TheoristCheck.T3.levyArea_line
#print axioms Obelisk.TheoristCheck.T3.negative_gain_rest
#print axioms Obelisk.TheoristCheck.T3.noLoss_closed_form
#print axioms Obelisk.TheoristCheck.T3.noLoss_formula_solves
#print axioms Obelisk.TheoristCheck.T3.noLoss_formula_solves_integral
#print axioms Obelisk.TheoristCheck.T3.noLoss_only_total
#print axioms Obelisk.TheoristCheck.T3.nonsilent_det_sign
#print axioms Obelisk.TheoristCheck.T3.nonsilent_det_trace
#print axioms Obelisk.TheoristCheck.T3.nonsilent_exists_iff
#print axioms Obelisk.TheoristCheck.T3.patch_hasDerivAt_e
#print axioms Obelisk.TheoristCheck.T3.patch_hasDerivAt_ρ
#print axioms Obelisk.TheoristCheck.T3.place_hasDerivAt_e
#print axioms Obelisk.TheoristCheck.T3.place_hasDerivAt_ρ
#print axioms Obelisk.TheoristCheck.T3.plainIter
#print axioms Obelisk.TheoristCheck.T3.plainIter._f
#print axioms Obelisk.TheoristCheck.T3.plainIter._sunfold
#print axioms Obelisk.TheoristCheck.T3.plainIter.eq_1
#print axioms Obelisk.TheoristCheck.T3.plainIter.eq_2
#print axioms Obelisk.TheoristCheck.T3.plainIter.eq_def
#print axioms Obelisk.TheoristCheck.T3.plainIter.match_1
#print axioms Obelisk.TheoristCheck.T3.plainIter_closed
#print axioms Obelisk.TheoristCheck.T3.plainIter_no_decay
#print axioms Obelisk.TheoristCheck.T3.plainIter_tendsto
#print axioms Obelisk.TheoristCheck.T3.plainStep
#print axioms Obelisk.TheoristCheck.T3.plainStep_dev
#print axioms Obelisk.TheoristCheck.T3.plainStep_leaves
#print axioms Obelisk.TheoristCheck.T3.plainStep_mem
#print axioms Obelisk.TheoristCheck.T3.pos_of_params
#print axioms Obelisk.TheoristCheck.T3.removal_lowers
#print axioms Obelisk.TheoristCheck.T3.removal_total
#print axioms Obelisk.TheoristCheck.T3.rest_iff_nonneg_gain
#print axioms Obelisk.TheoristCheck.T3.room_times_speed
#print axioms Obelisk.TheoristCheck.T3.room_times_speed_same
#print axioms Obelisk.TheoristCheck.T3.roots_straddle
#print axioms Obelisk.TheoristCheck.T3.silence_det_trace
#print axioms Obelisk.TheoristCheck.T3.silence_partials
#print axioms Obelisk.TheoristCheck.T3.silence_rest
#print axioms Obelisk.TheoristCheck.T3.sq_fall_symmetric
#print axioms Obelisk.TheoristCheck.T3.steppedLoss
#print axioms Obelisk.TheoristCheck.T3.steppedLoss_order_matters
#print axioms Obelisk.TheoristCheck.T3.steppedNoLoss
#print axioms Obelisk.TheoristCheck.T3.steppedNoLoss.eq_1
#print axioms Obelisk.TheoristCheck.T3.steppedNoLoss_example
#print axioms Obelisk.TheoristCheck.T3.steppedNoLoss_perm
#print axioms Obelisk.TheoristCheck.T3.steppedNoLoss_prod
#print axioms Obelisk.TheoristCheck.T3.steppedNoLoss_split_matters
#print axioms Obelisk.TheoristCheck.T3.stepped_identity
#print axioms Obelisk.TheoristCheck.T3.three_identities
#print axioms Obelisk.TheoristCheck.T3.two_rests_exactly
#print axioms Obelisk.TheoristCheck.T3.two_slope_on_family
#print axioms Obelisk.TheoristCheck.T3.upper_stable_lower_saddle
