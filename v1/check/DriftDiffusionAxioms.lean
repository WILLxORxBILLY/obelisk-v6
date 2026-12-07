import Obelisk.DriftDiffusion

-- Agent-written (Claude Code session e13cf057, 2026-11-11), tracker #146
-- (records/runs/20261111-lattice-and-law/). Kernel axioms for the three candidate laws of change on a finite set of linked places.
-- Every definition in the module is an ADDED candidate encoding and adopts nothing. Every
-- declaration the module adds to the environment is listed, from an environment scan of the
-- module (records/runs/20261111-lattice-and-law/tests/env_scan.lean; structure auxiliaries,
-- generated equation lemmas and proof auxiliaries included).
-- 3 private auxiliaries cannot be named here; the declarations that use them are listed:
--   _private.Obelisk.DriftDiffusion.0.Obelisk.DriftDiffusion.flowRun.match_1.eq_1
--   _private.Obelisk.DriftDiffusion.0.Obelisk.DriftDiffusion.flowRun.match_1.eq_2
--   _private.Obelisk.DriftDiffusion.0.Obelisk.DriftDiffusion.flowRun.match_1.splitter
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false

#print axioms Obelisk.DriftDiffusion.Balanced
#print axioms Obelisk.DriftDiffusion.Balanced.settled
#print axioms Obelisk.DriftDiffusion.Connected
#print axioms Obelisk.DriftDiffusion.Linked
#print axioms Obelisk.DriftDiffusion.Linked.eq_1
#print axioms Obelisk.DriftDiffusion.Settled
#print axioms Obelisk.DriftDiffusion.Settled.flowRun_eq
#print axioms Obelisk.DriftDiffusion.Settled.smul
#print axioms Obelisk.DriftDiffusion.collectProfile
#print axioms Obelisk.DriftDiffusion.collectProfile.eq_1
#print axioms Obelisk.DriftDiffusion.collectProfile_pos
#print axioms Obelisk.DriftDiffusion.driftRate
#print axioms Obelisk.DriftDiffusion.driftRate._proof_1
#print axioms Obelisk.DriftDiffusion.driftRate.eq_1
#print axioms Obelisk.DriftDiffusion.driftRate_balanced
#print axioms Obelisk.DriftDiffusion.driftRate_connected
#print axioms Obelisk.DriftDiffusion.driftRate_linked_iff
#print axioms Obelisk.DriftDiffusion.driftRate_nonneg
#print axioms Obelisk.DriftDiffusion.driftRate_zero
#print axioms Obelisk.DriftDiffusion.drift_ease_settled_zero
#print axioms Obelisk.DriftDiffusion.drift_field_from_settled
#print axioms Obelisk.DriftDiffusion.drift_field_from_settled._simp_1_1
#print axioms Obelisk.DriftDiffusion.drift_field_from_settled._simp_1_2
#print axioms Obelisk.DriftDiffusion.drift_field_from_settled._simp_1_3
#print axioms Obelisk.DriftDiffusion.drift_field_from_settled._simp_1_4
#print axioms Obelisk.DriftDiffusion.drift_field_from_settled._simp_1_5
#print axioms Obelisk.DriftDiffusion.drift_field_from_settled._simp_1_6
#print axioms Obelisk.DriftDiffusion.drift_field_from_settled._simp_1_7
#print axioms Obelisk.DriftDiffusion.drift_settled
#print axioms Obelisk.DriftDiffusion.drift_settled_gt
#print axioms Obelisk.DriftDiffusion.drift_settled_log_gradient
#print axioms Obelisk.DriftDiffusion.drift_settled_lt
#print axioms Obelisk.DriftDiffusion.drift_settled_ratio
#print axioms Obelisk.DriftDiffusion.easeOf
#print axioms Obelisk.DriftDiffusion.easeOf_symm
#print axioms Obelisk.DriftDiffusion.easeRate
#print axioms Obelisk.DriftDiffusion.easeRate.eq_1
#print axioms Obelisk.DriftDiffusion.easeRate_balanced
#print axioms Obelisk.DriftDiffusion.ease_even_settled
#print axioms Obelisk.DriftDiffusion.ease_settled_even
#print axioms Obelisk.DriftDiffusion.flowRun
#print axioms Obelisk.DriftDiffusion.flowRun._f
#print axioms Obelisk.DriftDiffusion.flowRun._sunfold
#print axioms Obelisk.DriftDiffusion.flowRun._unsafe_rec
#print axioms Obelisk.DriftDiffusion.flowRun.eq_1
#print axioms Obelisk.DriftDiffusion.flowRun.eq_2
#print axioms Obelisk.DriftDiffusion.flowRun.eq_def
#print axioms Obelisk.DriftDiffusion.flowRun.match_1
#print axioms Obelisk.DriftDiffusion.flowRun_nonneg
#print axioms Obelisk.DriftDiffusion.flowStep
#print axioms Obelisk.DriftDiffusion.flowStep.eq_1
#print axioms Obelisk.DriftDiffusion.flowStep_eq
#print axioms Obelisk.DriftDiffusion.flowStep_eq._simp_1_3
#print axioms Obelisk.DriftDiffusion.flowStep_eq_self_iff
#print axioms Obelisk.DriftDiffusion.flowStep_eq_self_iff._simp_1_2
#print axioms Obelisk.DriftDiffusion.flowStep_eq_self_iff._simp_1_3
#print axioms Obelisk.DriftDiffusion.flowStep_nonneg
#print axioms Obelisk.DriftDiffusion.inPlaceRun
#print axioms Obelisk.DriftDiffusion.inPlaceRun._f
#print axioms Obelisk.DriftDiffusion.inPlaceRun._sunfold
#print axioms Obelisk.DriftDiffusion.inPlaceRun._unsafe_rec
#print axioms Obelisk.DriftDiffusion.inPlaceRun.eq_1
#print axioms Obelisk.DriftDiffusion.inPlaceRun.eq_2
#print axioms Obelisk.DriftDiffusion.inPlaceRun.eq_def
#print axioms Obelisk.DriftDiffusion.inPlaceRun_sub
#print axioms Obelisk.DriftDiffusion.inPlaceRun_tendsto
#print axioms Obelisk.DriftDiffusion.inPlaceStep
#print axioms Obelisk.DriftDiffusion.inPlaceStep.eq_1
#print axioms Obelisk.DriftDiffusion.inPlaceStep_eq_self_iff
#print axioms Obelisk.DriftDiffusion.inPlaceStep_eq_self_iff._simp_1_2
#print axioms Obelisk.DriftDiffusion.inPlaceStep_eq_self_iff._simp_1_3
#print axioms Obelisk.DriftDiffusion.inPlace_local
#print axioms Obelisk.DriftDiffusion.inPlace_total
#print axioms Obelisk.DriftDiffusion.inPlace_total._simp_1_3
#print axioms Obelisk.DriftDiffusion.inPlace_total_kept_iff
#print axioms Obelisk.DriftDiffusion.netFlow
#print axioms Obelisk.DriftDiffusion.netFlow.eq_1
#print axioms Obelisk.DriftDiffusion.netFlow_eq_ratio
#print axioms Obelisk.DriftDiffusion.netFlow_eq_ratio._simp_1_2
#print axioms Obelisk.DriftDiffusion.netFlow_eq_ratio._simp_1_3
#print axioms Obelisk.DriftDiffusion.netFlow_eq_ratio._simp_1_4
#print axioms Obelisk.DriftDiffusion.netFlow_eq_ratio._simp_1_5
#print axioms Obelisk.DriftDiffusion.netFlow_eq_ratio._simp_1_6
#print axioms Obelisk.DriftDiffusion.netFlow_eq_ratio._simp_1_7
#print axioms Obelisk.DriftDiffusion.netFlow_eq_ratio._simp_1_8
#print axioms Obelisk.DriftDiffusion.settled_eq_share
#print axioms Obelisk.DriftDiffusion.settled_eq_share._simp_1_2
#print axioms Obelisk.DriftDiffusion.settled_eq_share._simp_1_3
#print axioms Obelisk.DriftDiffusion.settled_eq_share._simp_1_4
#print axioms Obelisk.DriftDiffusion.settled_eq_share._simp_1_5
#print axioms Obelisk.DriftDiffusion.settled_eq_share._simp_1_6
#print axioms Obelisk.DriftDiffusion.settled_eq_share._simp_1_7
#print axioms Obelisk.DriftDiffusion.settled_eq_share._simp_1_8
#print axioms Obelisk.DriftDiffusion.settled_iff_smul
#print axioms Obelisk.DriftDiffusion.settled_iff_smul._simp_1_1
#print axioms Obelisk.DriftDiffusion.settled_iff_smul._simp_1_2
#print axioms Obelisk.DriftDiffusion.settled_iff_smul._simp_1_3
#print axioms Obelisk.DriftDiffusion.settled_iff_smul._simp_1_4
#print axioms Obelisk.DriftDiffusion.settled_iff_smul._simp_1_5
#print axioms Obelisk.DriftDiffusion.settled_iff_smul._simp_1_6
#print axioms Obelisk.DriftDiffusion.settled_iff_smul._simp_1_7
#print axioms Obelisk.DriftDiffusion.settled_ratio_link
#print axioms Obelisk.DriftDiffusion.settled_unique
#print axioms Obelisk.DriftDiffusion.sum_netFlow
#print axioms Obelisk.DriftDiffusion.total
#print axioms Obelisk.DriftDiffusion.total.eq_1
#print axioms Obelisk.DriftDiffusion.total_flowRun
#print axioms Obelisk.DriftDiffusion.total_flowStep
#print axioms Obelisk.DriftDiffusion.total_flowStep._simp_1_3
#print axioms Obelisk.DriftDiffusion.weightedSq
#print axioms Obelisk.DriftDiffusion.weightedSq.eq_1
#print axioms Obelisk.DriftDiffusion.weightedSq_flowStep_le
#print axioms Obelisk.DriftDiffusion.weightedSq_flowStep_le._simp_1_1
#print axioms Obelisk.DriftDiffusion.weightedSq_flowStep_le._simp_1_2
#print axioms Obelisk.DriftDiffusion.weightedSq_flowStep_le._simp_1_3
#print axioms Obelisk.DriftDiffusion.weightedSq_flowStep_le._simp_1_4
#print axioms Obelisk.DriftDiffusion.weightedSq_flowStep_le._simp_1_5
#print axioms Obelisk.DriftDiffusion.weightedSq_flowStep_le._simp_1_6
#print axioms Obelisk.DriftDiffusion.weightedSq_flowStep_le._simp_1_7
#print axioms Obelisk.DriftDiffusion.weightedSq_flowStep_le._simp_1_8
#print axioms Obelisk.DriftDiffusion.weightedSq_flowStep_le._simp_1_9
