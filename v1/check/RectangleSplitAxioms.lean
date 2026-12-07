import Obelisk.RectangleSplit

-- Agent-written (Claude Code subagent alpha-trion for the session e13cf057, 2026-11-12),
-- tracker #186 (records/runs/20261112-rectangle-split/RESULTS.md). Kernel axioms for sums on the
-- surface and products in the bulk on a full rectangle of places: the tick that is a step along
-- each direction (readings obey laws of their own; a product stays a product; zero readings stay
-- zero); the split into the product of the readings over the total plus a remainder, its run and
-- its uniqueness (and why the total must be nonzero); a product's unit-square difference; the
-- records' own stepping law on the rectangle (readings autonomous, zero readings kept, the exact
-- second-order defect on products, the sweeps as a tick, the remainder fed at second order); the
-- remainder dying under the records' convergence hypotheses along each direction; and the
-- three-cell triangle, where the down readings obey no law of their own. Every definition in the
-- module is an ADDED candidate encoding and adopts nothing. Every declaration the module adds to
-- the environment is listed, from an environment scan of the built module (proof auxiliaries and
-- equation lemmas included; 169 declarations named here).
-- 3 private auxiliaries cannot be named here; the declarations that use them are listed:
--   _private.Obelisk.RectangleSplit.0.Obelisk.RectangleSplit.tickRun.match_1.eq_1
--   _private.Obelisk.RectangleSplit.0.Obelisk.RectangleSplit.tickRun.match_1.eq_2
--   _private.Obelisk.RectangleSplit.0.Obelisk.RectangleSplit.tickRun.match_1.splitter
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false

#print axioms Obelisk.RectangleSplit.Conserving
#print axioms Obelisk.RectangleSplit.ZeroTotals
#print axioms Obelisk.RectangleSplit.act
#print axioms Obelisk.RectangleSplit.act.eq_1
#print axioms Obelisk.RectangleSplit.actRun
#print axioms Obelisk.RectangleSplit.actRun._f
#print axioms Obelisk.RectangleSplit.actRun._sunfold
#print axioms Obelisk.RectangleSplit.actRun._unsafe_rec
#print axioms Obelisk.RectangleSplit.actRun.eq_1
#print axioms Obelisk.RectangleSplit.actRun.eq_2
#print axioms Obelisk.RectangleSplit.actRun.eq_def
#print axioms Obelisk.RectangleSplit.act_zero
#print axioms Obelisk.RectangleSplit.alongI
#print axioms Obelisk.RectangleSplit.alongI.eq_1
#print axioms Obelisk.RectangleSplit.alongI_alongJ
#print axioms Obelisk.RectangleSplit.alongJ
#print axioms Obelisk.RectangleSplit.alongJ.eq_1
#print axioms Obelisk.RectangleSplit.alongJ_alongI
#print axioms Obelisk.RectangleSplit.colTot
#print axioms Obelisk.RectangleSplit.colTot.eq_1
#print axioms Obelisk.RectangleSplit.colTot_add
#print axioms Obelisk.RectangleSplit.colTot_flowStep_rect
#print axioms Obelisk.RectangleSplit.colTot_flowStep_rect._simp_1_2
#print axioms Obelisk.RectangleSplit.colTot_prod
#print axioms Obelisk.RectangleSplit.colTot_tick
#print axioms Obelisk.RectangleSplit.colTot_tickRun
#print axioms Obelisk.RectangleSplit.coneRate
#print axioms Obelisk.RectangleSplit.coneRate.eq_1
#print axioms Obelisk.RectangleSplit.flowStep_eq_act
#print axioms Obelisk.RectangleSplit.flowStep_eq_act._simp_1_3
#print axioms Obelisk.RectangleSplit.flowStep_eq_act._simp_1_4
#print axioms Obelisk.RectangleSplit.flowStep_rect_eq_sweeps
#print axioms Obelisk.RectangleSplit.flowStep_rect_prod
#print axioms Obelisk.RectangleSplit.flowStep_rect_zeroTotals
#print axioms Obelisk.RectangleSplit.flowStep_zero
#print axioms Obelisk.RectangleSplit.grand
#print axioms Obelisk.RectangleSplit.grand.eq_1
#print axioms Obelisk.RectangleSplit.grand_prod
#print axioms Obelisk.RectangleSplit.grand_remainder
#print axioms Obelisk.RectangleSplit.mixed
#print axioms Obelisk.RectangleSplit.mixed.eq_1
#print axioms Obelisk.RectangleSplit.nb3
#print axioms Obelisk.RectangleSplit.nb3.eq_1
#print axioms Obelisk.RectangleSplit.netFlow_lin
#print axioms Obelisk.RectangleSplit.netFlow_lin._simp_1_1
#print axioms Obelisk.RectangleSplit.netFlow_rect
#print axioms Obelisk.RectangleSplit.netFlow_rect._simp_1_2
#print axioms Obelisk.RectangleSplit.netFlow_smul'
#print axioms Obelisk.RectangleSplit.p00
#print axioms Obelisk.RectangleSplit.p00._proof_1
#print axioms Obelisk.RectangleSplit.p00._proof_2
#print axioms Obelisk.RectangleSplit.p00.eq_1
#print axioms Obelisk.RectangleSplit.p10
#print axioms Obelisk.RectangleSplit.p10._proof_1
#print axioms Obelisk.RectangleSplit.p10.eq_1
#print axioms Obelisk.RectangleSplit.prod
#print axioms Obelisk.RectangleSplit.prod.eq_1
#print axioms Obelisk.RectangleSplit.productPart
#print axioms Obelisk.RectangleSplit.productPart.eq_1
#print axioms Obelisk.RectangleSplit.productPart_apply
#print axioms Obelisk.RectangleSplit.productPart_prod
#print axioms Obelisk.RectangleSplit.rectRate
#print axioms Obelisk.RectangleSplit.rectRate.congr_simp
#print axioms Obelisk.RectangleSplit.rectRate.eq_1
#print axioms Obelisk.RectangleSplit.remainder
#print axioms Obelisk.RectangleSplit.remainder.eq_1
#print axioms Obelisk.RectangleSplit.remainder_flowStep_rect
#print axioms Obelisk.RectangleSplit.remainder_zeroTotals
#print axioms Obelisk.RectangleSplit.remainder_zeroTotals._simp_1_2
#print axioms Obelisk.RectangleSplit.remainder_zeroTotals._simp_1_3
#print axioms Obelisk.RectangleSplit.remainder_zeroTotals._simp_1_4
#print axioms Obelisk.RectangleSplit.remainder_zeroTotals._simp_1_5
#print axioms Obelisk.RectangleSplit.remainder_zeroTotals._simp_1_6
#print axioms Obelisk.RectangleSplit.remainder_zeroTotals._simp_1_7
#print axioms Obelisk.RectangleSplit.remainder_zeroTotals._simp_1_8
#print axioms Obelisk.RectangleSplit.rowTot
#print axioms Obelisk.RectangleSplit.rowTot.eq_1
#print axioms Obelisk.RectangleSplit.rowTot_add
#print axioms Obelisk.RectangleSplit.rowTot_flowStep_rect
#print axioms Obelisk.RectangleSplit.rowTot_flowStep_rect._simp_1_2
#print axioms Obelisk.RectangleSplit.rowTot_prod
#print axioms Obelisk.RectangleSplit.rowTot_tick
#print axioms Obelisk.RectangleSplit.rowTot_tickRun
#print axioms Obelisk.RectangleSplit.split_eq
#print axioms Obelisk.RectangleSplit.split_not_unique_total_zero
#print axioms Obelisk.RectangleSplit.split_unique
#print axioms Obelisk.RectangleSplit.split_unique._simp_1_2
#print axioms Obelisk.RectangleSplit.split_unique._simp_1_3
#print axioms Obelisk.RectangleSplit.split_unique._simp_1_4
#print axioms Obelisk.RectangleSplit.split_unique._simp_1_5
#print axioms Obelisk.RectangleSplit.split_unique._simp_1_6
#print axioms Obelisk.RectangleSplit.split_unique._simp_1_7
#print axioms Obelisk.RectangleSplit.split_unique._simp_1_8
#print axioms Obelisk.RectangleSplit.sqDiff
#print axioms Obelisk.RectangleSplit.sqDiff.eq_1
#print axioms Obelisk.RectangleSplit.sqDiff_log_prod
#print axioms Obelisk.RectangleSplit.sqDiff_prod
#print axioms Obelisk.RectangleSplit.sqDiff_prod_eq_zero_iff
#print axioms Obelisk.RectangleSplit.sqDiff_prod_eq_zero_iff._simp_1_1
#print axioms Obelisk.RectangleSplit.sqDiff_prod_eq_zero_iff._simp_1_2
#print axioms Obelisk.RectangleSplit.sqDiff_productPart
#print axioms Obelisk.RectangleSplit.sq_w0_p00
#print axioms Obelisk.RectangleSplit.sq_w0_p00._simp_1_3
#print axioms Obelisk.RectangleSplit.sq_w0_p00._simp_1_4
#print axioms Obelisk.RectangleSplit.sq_w0_p00._simp_1_5
#print axioms Obelisk.RectangleSplit.sq_w0_p10
#print axioms Obelisk.RectangleSplit.sq_w0_p10._simp_1_3
#print axioms Obelisk.RectangleSplit.sq_w0_p10._simp_1_4
#print axioms Obelisk.RectangleSplit.sq_w0_p10._simp_1_5
#print axioms Obelisk.RectangleSplit.stepMat
#print axioms Obelisk.RectangleSplit.stepMat.congr_simp
#print axioms Obelisk.RectangleSplit.stepMat.eq_1
#print axioms Obelisk.RectangleSplit.stepMat_conserving
#print axioms Obelisk.RectangleSplit.stepMat_conserving._simp_1_2
#print axioms Obelisk.RectangleSplit.stepMat_conserving._simp_1_3
#print axioms Obelisk.RectangleSplit.sum_colTot
#print axioms Obelisk.RectangleSplit.sum_netFlow_lin
#print axioms Obelisk.RectangleSplit.sum_netFlow_lin._simp_1_1
#print axioms Obelisk.RectangleSplit.sum_rowTot
#print axioms Obelisk.RectangleSplit.sweepI
#print axioms Obelisk.RectangleSplit.sweepI.eq_1
#print axioms Obelisk.RectangleSplit.sweepIRun
#print axioms Obelisk.RectangleSplit.sweepIRun.eq_1
#print axioms Obelisk.RectangleSplit.sweepIRun_succ
#print axioms Obelisk.RectangleSplit.sweepI_eq
#print axioms Obelisk.RectangleSplit.sweepI_sweepJRun
#print axioms Obelisk.RectangleSplit.sweepJ
#print axioms Obelisk.RectangleSplit.sweepJ.eq_1
#print axioms Obelisk.RectangleSplit.sweepJRun
#print axioms Obelisk.RectangleSplit.sweepJRun.eq_1
#print axioms Obelisk.RectangleSplit.sweepJRun_succ
#print axioms Obelisk.RectangleSplit.sweepJ_eq
#print axioms Obelisk.RectangleSplit.sweeps_comm
#print axioms Obelisk.RectangleSplit.sweeps_eq_tick
#print axioms Obelisk.RectangleSplit.tick
#print axioms Obelisk.RectangleSplit.tick.eq_1
#print axioms Obelisk.RectangleSplit.tickRun
#print axioms Obelisk.RectangleSplit.tickRun._f
#print axioms Obelisk.RectangleSplit.tickRun._sunfold
#print axioms Obelisk.RectangleSplit.tickRun._unsafe_rec
#print axioms Obelisk.RectangleSplit.tickRun.eq_1
#print axioms Obelisk.RectangleSplit.tickRun.eq_2
#print axioms Obelisk.RectangleSplit.tickRun.eq_def
#print axioms Obelisk.RectangleSplit.tickRun.match_1
#print axioms Obelisk.RectangleSplit.tickRun_add
#print axioms Obelisk.RectangleSplit.tickRun_prod
#print axioms Obelisk.RectangleSplit.tickRun_remainder_tendsto
#print axioms Obelisk.RectangleSplit.tickRun_smul
#print axioms Obelisk.RectangleSplit.tickRun_split
#print axioms Obelisk.RectangleSplit.tickRun_stepMat
#print axioms Obelisk.RectangleSplit.tickRun_tendsto
#print axioms Obelisk.RectangleSplit.tickRun_zeroTotals
#print axioms Obelisk.RectangleSplit.tick_add
#print axioms Obelisk.RectangleSplit.tick_prod
#print axioms Obelisk.RectangleSplit.tick_smul
#print axioms Obelisk.RectangleSplit.tick_zeroTotals
#print axioms Obelisk.RectangleSplit.triStep
#print axioms Obelisk.RectangleSplit.triStep.eq_1
#print axioms Obelisk.RectangleSplit.triStep_total
#print axioms Obelisk.RectangleSplit.tri_no_dn_law
#print axioms Obelisk.RectangleSplit.tri_sq_readings
#print axioms Obelisk.RectangleSplit.tri_step_dn0
#print axioms Obelisk.RectangleSplit.tri_step_dn0._simp_1_6
#print axioms Obelisk.RectangleSplit.tri_step_dn0._simp_1_7
#print axioms Obelisk.RectangleSplit.tri_step_dn0._simp_1_8
#print axioms Obelisk.RectangleSplit.w0
#print axioms Obelisk.RectangleSplit.w0._proof_1
#print axioms Obelisk.RectangleSplit.w0._proof_2
#print axioms Obelisk.RectangleSplit.w0.eq_1
