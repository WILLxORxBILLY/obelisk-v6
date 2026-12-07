import Obelisk.RecordSharpenings

-- Agent-written (Claude Code subagent alpha-trion for the session e13cf057, 2026-11-12),
-- tracker #165 (records/runs/20261112-record-sharpenings/RESULTS.md). Kernel axioms for the
-- research findings' candidate sharpenings of C-044 to C-050, checked: responses of the class and
-- the size just above the switch, the bound below it, the round trip as a table of inner
-- products, several non-zero states without coupling and the memory example outside the class,
-- the store's test, the fold, field-read laws balanced against nothing, balance as symmetry of
-- the weighted one-step table, readings at two moments, and a self-sustaining state read as
-- driven. Every definition in the module is an ADDED candidate encoding and adopts nothing.
-- Every declaration the module adds to the environment is listed, from an environment scan of the
-- module (proof auxiliaries and equation lemmas included; code-generation auxiliaries such as
-- `_redArg` and `_boxed` are not kernel declarations and are left out).
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false

#print axioms Obelisk.InteriorStore.plainRate.eq_1
#print axioms Obelisk.RecordSharpenings.answer_lit_iff
#print axioms Obelisk.RecordSharpenings.answer_lit_iff._simp_1_1
#print axioms Obelisk.RecordSharpenings.answer_lit_iff._simp_1_2
#print axioms Obelisk.RecordSharpenings.answer_lit_iff._simp_1_3
#print axioms Obelisk.RecordSharpenings.answer_lit_iff._simp_1_4
#print axioms Obelisk.RecordSharpenings.answer_lit_iff._simp_1_5
#print axioms Obelisk.RecordSharpenings.answer_lit_iff._simp_1_6
#print axioms Obelisk.RecordSharpenings.answer_lit_iff._simp_1_7
#print axioms Obelisk.RecordSharpenings.answer_lit_linear
#print axioms Obelisk.RecordSharpenings.answer_response
#print axioms Obelisk.RecordSharpenings.answer_response._simp_1_3
#print axioms Obelisk.RecordSharpenings.answer_response.match_1_1
#print axioms Obelisk.RecordSharpenings.balanced_iff_table_symm
#print axioms Obelisk.RecordSharpenings.below_switch_one
#print axioms Obelisk.RecordSharpenings.below_switch_weighted
#print axioms Obelisk.RecordSharpenings.below_switch_weighted_strict
#print axioms Obelisk.RecordSharpenings.bound_loose_example
#print axioms Obelisk.RecordSharpenings.diagT
#print axioms Obelisk.RecordSharpenings.diagT.eq_1
#print axioms Obelisk.RecordSharpenings.diag_three_states
#print axioms Obelisk.RecordSharpenings.diffRate1
#print axioms Obelisk.RecordSharpenings.diffRate1.eq_1
#print axioms Obelisk.RecordSharpenings.diffRate1_balanced_eq_zero
#print axioms Obelisk.RecordSharpenings.diffRate1_connected
#print axioms Obelisk.RecordSharpenings.diffRate1_loop_products
#print axioms Obelisk.RecordSharpenings.diffRate1_pos
#print axioms Obelisk.RecordSharpenings.diffRate_balanced
#print axioms Obelisk.RecordSharpenings.endsRate
#print axioms Obelisk.RecordSharpenings.endsRate.eq_1
#print axioms Obelisk.RecordSharpenings.endsRate_balanced_eq_zero
#print axioms Obelisk.RecordSharpenings.endsRate_connected
#print axioms Obelisk.RecordSharpenings.endsRate_loop_products
#print axioms Obelisk.RecordSharpenings.endsRate_pos
#print axioms Obelisk.RecordSharpenings.exF
#print axioms Obelisk.RecordSharpenings.exF._proof_1
#print axioms Obelisk.RecordSharpenings.exF._proof_2
#print axioms Obelisk.RecordSharpenings.exF.eq_1
#print axioms Obelisk.RecordSharpenings.exLam
#print axioms Obelisk.RecordSharpenings.exLam._proof_1
#print axioms Obelisk.RecordSharpenings.exLam._proof_2
#print axioms Obelisk.RecordSharpenings.exLam.eq_1
#print axioms Obelisk.RecordSharpenings.field3
#print axioms Obelisk.RecordSharpenings.field3._proof_1
#print axioms Obelisk.RecordSharpenings.field3.eq_1
#print axioms Obelisk.RecordSharpenings.flowStep_eq_table
#print axioms Obelisk.RecordSharpenings.flowStep_eq_table._simp_1_2
#print axioms Obelisk.RecordSharpenings.fold_above
#print axioms Obelisk.RecordSharpenings.fold_at
#print axioms Obelisk.RecordSharpenings.fold_below
#print axioms Obelisk.RecordSharpenings.fold_threshold
#print axioms Obelisk.RecordSharpenings.frac_root_mono
#print axioms Obelisk.RecordSharpenings.frac_sq_le_one
#print axioms Obelisk.RecordSharpenings.frac_sq_mono
#print axioms Obelisk.RecordSharpenings.law2
#print axioms Obelisk.RecordSharpenings.law2.eq_1
#print axioms Obelisk.RecordSharpenings.lit_looks_driven
#print axioms Obelisk.RecordSharpenings.lit_pow_ge
#print axioms Obelisk.RecordSharpenings.lit_pow_le
#print axioms Obelisk.RecordSharpenings.loopM_cancel
#print axioms Obelisk.RecordSharpenings.loopM_gram
#print axioms Obelisk.RecordSharpenings.loopM_quad_eq_zero_iff
#print axioms Obelisk.RecordSharpenings.loopM_quad_nonneg
#print axioms Obelisk.RecordSharpenings.loopMap_unit_iff
#print axioms Obelisk.RecordSharpenings.memEff
#print axioms Obelisk.RecordSharpenings.memEff._proof_1
#print axioms Obelisk.RecordSharpenings.memEff._proof_2
#print axioms Obelisk.RecordSharpenings.memEff_not_response
#print axioms Obelisk.RecordSharpenings.memEff_rests
#print axioms Obelisk.RecordSharpenings.nonneg_cancel_zero
#print axioms Obelisk.RecordSharpenings.one_moment_not_enough
#print axioms Obelisk.RecordSharpenings.ratio_balanced
#print axioms Obelisk.RecordSharpenings.read2
#print axioms Obelisk.RecordSharpenings.read2._proof_1
#print axioms Obelisk.RecordSharpenings.read2.eq_1
#print axioms Obelisk.RecordSharpenings.response_of
#print axioms Obelisk.RecordSharpenings.rest_low_gain
#print axioms Obelisk.RecordSharpenings.rootResp
#print axioms Obelisk.RecordSharpenings.rootResp.eq_1
#print axioms Obelisk.RecordSharpenings.rootResp_lit_bounds
#print axioms Obelisk.RecordSharpenings.rootResp_lit_bounds._simp_1_1
#print axioms Obelisk.RecordSharpenings.rootResp_lit_bounds._simp_1_2
#print axioms Obelisk.RecordSharpenings.rootResp_lit_bounds._simp_1_3
#print axioms Obelisk.RecordSharpenings.rootResp_lit_bounds._simp_1_4
#print axioms Obelisk.RecordSharpenings.rootResp_lit_bounds._simp_1_5
#print axioms Obelisk.RecordSharpenings.rootResp_lit_bounds._simp_1_6
#print axioms Obelisk.RecordSharpenings.rootResp_lit_bounds._simp_1_7
#print axioms Obelisk.RecordSharpenings.rootResp_lit_exists
#print axioms Obelisk.RecordSharpenings.rootResp_of_nonneg
#print axioms Obelisk.RecordSharpenings.rootResp_response
#print axioms Obelisk.RecordSharpenings.rootResp_response._simp_1_4
#print axioms Obelisk.RecordSharpenings.rootResp_response.match_1_2
#print axioms Obelisk.RecordSharpenings.root_den_pos
#print axioms Obelisk.RecordSharpenings.silent_rests
#print axioms Obelisk.RecordSharpenings.sqResp
#print axioms Obelisk.RecordSharpenings.sqResp.eq_1
#print axioms Obelisk.RecordSharpenings.sqResp_lit_iff
#print axioms Obelisk.RecordSharpenings.sqResp_lit_iff._simp_1_1
#print axioms Obelisk.RecordSharpenings.sqResp_lit_iff._simp_1_2
#print axioms Obelisk.RecordSharpenings.sqResp_lit_iff._simp_1_3
#print axioms Obelisk.RecordSharpenings.sqResp_lit_iff._simp_1_4
#print axioms Obelisk.RecordSharpenings.sqResp_lit_iff._simp_1_5
#print axioms Obelisk.RecordSharpenings.sqResp_lit_iff._simp_1_6
#print axioms Obelisk.RecordSharpenings.sqResp_lit_iff._simp_1_7
#print axioms Obelisk.RecordSharpenings.sqResp_lit_sq
#print axioms Obelisk.RecordSharpenings.sqResp_of_nonneg
#print axioms Obelisk.RecordSharpenings.sqResp_response
#print axioms Obelisk.RecordSharpenings.sqResp_response._simp_1_4
#print axioms Obelisk.RecordSharpenings.sqResp_response.match_1_2
#print axioms Obelisk.RecordSharpenings.sqrt_one_add_sq_pos
#print axioms Obelisk.RecordSharpenings.stackRead
#print axioms Obelisk.RecordSharpenings.stackRead._proof_1
#print axioms Obelisk.RecordSharpenings.stack_determines_iff
#print axioms Obelisk.RecordSharpenings.stack_static
#print axioms Obelisk.RecordSharpenings.stepTable
#print axioms Obelisk.RecordSharpenings.stepTable.eq_1
#print axioms Obelisk.RecordSharpenings.store_identity
#print axioms Obelisk.RecordSharpenings.store_rate_slope
#print axioms Obelisk.RecordSharpenings.store_return_rate
#print axioms Obelisk.RecordSharpenings.store_test
#print axioms Obelisk.RecordSharpenings.table_zero_symm
#print axioms Obelisk.RecordSharpenings.two_moments_determine
#print axioms Obelisk.SurfaceLoop.loopMap.eq_1
