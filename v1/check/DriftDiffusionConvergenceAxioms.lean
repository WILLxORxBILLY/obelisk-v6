import Obelisk.DriftDiffusionConvergence

-- Agent-written (Claude Code session e13cf057, 2026-11-11), tracker #146
-- (records/runs/20261111-lattice-and-law/). Kernel axioms for convergence of every run of a balanced law (written by an alpha-trion subagent).
-- Every definition in the module is an ADDED candidate encoding and adopts nothing. Every
-- declaration the module adds to the environment is listed, from an environment scan of the
-- module (records/runs/20261111-lattice-and-law/tests/env_scan.lean; structure auxiliaries,
-- generated equation lemmas and proof auxiliaries included).
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false

#print axioms Obelisk.DriftDiffusion.continuous_flowStep
#print axioms Obelisk.DriftDiffusion.continuous_weightedSq
#print axioms Obelisk.DriftDiffusion.eq_zero_of_weightedSq_eq
#print axioms Obelisk.DriftDiffusion.eq_zero_of_weightedSq_eq._simp_1_1
#print axioms Obelisk.DriftDiffusion.eq_zero_of_weightedSq_eq._simp_1_2
#print axioms Obelisk.DriftDiffusion.eq_zero_of_weightedSq_eq._simp_1_3
#print axioms Obelisk.DriftDiffusion.eq_zero_of_weightedSq_eq._simp_1_4
#print axioms Obelisk.DriftDiffusion.eq_zero_of_weightedSq_eq._simp_1_5
#print axioms Obelisk.DriftDiffusion.eq_zero_of_weightedSq_eq._simp_1_6
#print axioms Obelisk.DriftDiffusion.eq_zero_of_weightedSq_eq._simp_1_7
#print axioms Obelisk.DriftDiffusion.flowRun_sub_settled
#print axioms Obelisk.DriftDiffusion.flowRun_tendsto
#print axioms Obelisk.DriftDiffusion.flowStep_ratio
#print axioms Obelisk.DriftDiffusion.flowStep_ratio._simp_1_10
#print axioms Obelisk.DriftDiffusion.flowStep_ratio._simp_1_2
#print axioms Obelisk.DriftDiffusion.flowStep_ratio._simp_1_3
#print axioms Obelisk.DriftDiffusion.flowStep_ratio._simp_1_4
#print axioms Obelisk.DriftDiffusion.flowStep_ratio._simp_1_5
#print axioms Obelisk.DriftDiffusion.flowStep_ratio._simp_1_6
#print axioms Obelisk.DriftDiffusion.flowStep_ratio._simp_1_7
#print axioms Obelisk.DriftDiffusion.flowStep_ratio._simp_1_8
#print axioms Obelisk.DriftDiffusion.flowStep_ratio._simp_1_9
#print axioms Obelisk.DriftDiffusion.flowStep_smul
#print axioms Obelisk.DriftDiffusion.flowStep_sub_settled
#print axioms Obelisk.DriftDiffusion.netFlow_smul
#print axioms Obelisk.DriftDiffusion.netFlow_sub
#print axioms Obelisk.DriftDiffusion.netFlow_sub._simp_1_1
#print axioms Obelisk.DriftDiffusion.ratio_const_of_weightedSq_eq
#print axioms Obelisk.DriftDiffusion.ratio_link_of_weightedSq_eq
#print axioms Obelisk.DriftDiffusion.stepWeight
#print axioms Obelisk.DriftDiffusion.stepWeight.congr_simp
#print axioms Obelisk.DriftDiffusion.stepWeight.eq_1
#print axioms Obelisk.DriftDiffusion.stepWeight_nonneg
#print axioms Obelisk.DriftDiffusion.stepWeight_stat
#print axioms Obelisk.DriftDiffusion.stepWeight_stat._simp_1_2
#print axioms Obelisk.DriftDiffusion.stepWeight_sum
#print axioms Obelisk.DriftDiffusion.stepWeight_sum._simp_1_2
#print axioms Obelisk.DriftDiffusion.stepWeight_sum._simp_1_3
#print axioms Obelisk.DriftDiffusion.weightedSq_contract
#print axioms Obelisk.DriftDiffusion.weightedSq_contract._simp_1_1
#print axioms Obelisk.DriftDiffusion.weightedSq_nonneg
#print axioms Obelisk.DriftDiffusion.weightedSq_smul
#print axioms Obelisk.DriftDiffusion.weightedSq_sub_flowStep
#print axioms Obelisk.DriftDiffusion.weightedSq_sub_flowStep._simp_1_2
#print axioms Obelisk.DriftDiffusion.weightedSq_sub_flowStep._simp_1_3
#print axioms Obelisk.DriftDiffusion.weightedSq_sub_flowStep._simp_1_4
#print axioms Obelisk.DriftDiffusion.weightedSq_sub_flowStep._simp_1_5
#print axioms Obelisk.DriftDiffusion.weightedSq_sub_flowStep._simp_1_6
#print axioms Obelisk.DriftDiffusion.weightedSq_sub_flowStep._simp_1_7
#print axioms Obelisk.DriftDiffusion.weightedSq_sub_flowStep._simp_1_8
