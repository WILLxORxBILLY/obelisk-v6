import Obelisk.ConeWithStores

-- Agent-written (Claude Code subagent alpha-trion for the session e13cf057, 2026-11-12),
-- tracker #172 (records/runs/20261112-cone-with-stores/RESULTS.md). Kernel axioms for the cone
-- with its stores: the cone's own cast geometry (C-057) as a whole system of C-052, its agreement
-- with C-057's weighted round trip at a uniform share, level sendings at an even split, the level
-- resting states as the memory family's with effective constants, their place among C-052's least
-- and greatest resting states, the uneven split, and the level runs through C-056. Every
-- definition in the module is an ADDED candidate encoding and adopts nothing.
-- Every declaration the module adds to the environment is listed, from an environment scan of the
-- module (proof auxiliaries and equation lemmas included; code-generation auxiliaries such as
-- `_redArg`, `_boxed`, `_lam` and `_closed` are not kernel declarations and are left out).
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false

#print axioms Obelisk.ConeWithStores.Kw_nonneg
#print axioms Obelisk.ConeWithStores.answer_half
#print axioms Obelisk.ConeWithStores.answer_strictMonoOn
#print axioms Obelisk.ConeWithStores.arrivals_level
#print axioms Obelisk.ConeWithStores.coneA_coneK_sum
#print axioms Obelisk.ConeWithStores.coneA_coneK_sum._simp_1_1
#print axioms Obelisk.ConeWithStores.coneA_coneK_sum._simp_1_2
#print axioms Obelisk.ConeWithStores.coneA_coneK_sum._simp_1_3
#print axioms Obelisk.ConeWithStores.coneA_coneK_sum._simp_1_4
#print axioms Obelisk.ConeWithStores.coneA_coneK_sum._simp_1_5
#print axioms Obelisk.ConeWithStores.coneA_coneK_sum._simp_1_6
#print axioms Obelisk.ConeWithStores.coneA_coneK_sum._simp_1_7
#print axioms Obelisk.ConeWithStores.coneHyp
#print axioms Obelisk.ConeWithStores.coneK_apply
#print axioms Obelisk.ConeWithStores.coneSys
#print axioms Obelisk.ConeWithStores.coneSys.eq_1
#print axioms Obelisk.ConeWithStores.cone_greatest_above
#print axioms Obelisk.ConeWithStores.cone_greatest_below
#print axioms Obelisk.ConeWithStores.cone_greatest_level
#print axioms Obelisk.ConeWithStores.cone_least
#print axioms Obelisk.ConeWithStores.cone_lower_quarter
#print axioms Obelisk.ConeWithStores.cone_memory_above
#print axioms Obelisk.ConeWithStores.cone_only_silence_below
#print axioms Obelisk.ConeWithStores.cone_upper_quarter
#print axioms Obelisk.ConeWithStores.continuous_lift
#print axioms Obelisk.ConeWithStores.example_level_one
#print axioms Obelisk.ConeWithStores.example_level_three
#print axioms Obelisk.ConeWithStores.famPatch_pos
#print axioms Obelisk.ConeWithStores.fam_sentBack_eq
#print axioms Obelisk.ConeWithStores.fam_sentBack_eq._simp_1_1
#print axioms Obelisk.ConeWithStores.fam_sentBack_eq._simp_1_2
#print axioms Obelisk.ConeWithStores.fam_sentBack_eq._simp_1_3
#print axioms Obelisk.ConeWithStores.fam_sentBack_eq._simp_1_4
#print axioms Obelisk.ConeWithStores.fam_sentBack_eq._simp_1_5
#print axioms Obelisk.ConeWithStores.fam_sentBack_eq._simp_1_6
#print axioms Obelisk.ConeWithStores.fam_sentBack_eq._simp_1_7
#print axioms Obelisk.ConeWithStores.greatest_level
#print axioms Obelisk.ConeWithStores.half_level
#print axioms Obelisk.ConeWithStores.inBox_fam
#print axioms Obelisk.ConeWithStores.kEff
#print axioms Obelisk.ConeWithStores.kEff_pos
#print axioms Obelisk.ConeWithStores.level_eq_lift
#print axioms Obelisk.ConeWithStores.level_fixed_above
#print axioms Obelisk.ConeWithStores.level_fixed_at
#print axioms Obelisk.ConeWithStores.level_fixed_below
#print axioms Obelisk.ConeWithStores.level_fixed_iff
#print axioms Obelisk.ConeWithStores.level_fixed_iff_rest
#print axioms Obelisk.ConeWithStores.level_fixed_low
#print axioms Obelisk.ConeWithStores.level_run_level
#print axioms Obelisk.ConeWithStores.lift
#print axioms Obelisk.ConeWithStores.lift._proof_1
#print axioms Obelisk.ConeWithStores.place_nonempty
#print axioms Obelisk.ConeWithStores.retState_level_half
#print axioms Obelisk.ConeWithStores.retState_level_half._simp_1_2
#print axioms Obelisk.ConeWithStores.retState_level_half._simp_1_3
#print axioms Obelisk.ConeWithStores.retState_level_half._simp_1_4
#print axioms Obelisk.ConeWithStores.retState_level_half._simp_1_5
#print axioms Obelisk.ConeWithStores.retState_level_half._simp_1_6
#print axioms Obelisk.ConeWithStores.retState_level_half._simp_1_7
#print axioms Obelisk.ConeWithStores.retState_level_half._simp_1_8
#print axioms Obelisk.ConeWithStores.returnAt_level
#print axioms Obelisk.ConeWithStores.returnAt_uniform
#print axioms Obelisk.ConeWithStores.returnAt_uniform._simp_1_3
#print axioms Obelisk.ConeWithStores.returnAt_uniform._simp_1_4
#print axioms Obelisk.ConeWithStores.returnAt_uniform._simp_1_5
#print axioms Obelisk.ConeWithStores.returnAt_uniform._simp_1_6
#print axioms Obelisk.ConeWithStores.returnAt_uniform._simp_1_7
#print axioms Obelisk.ConeWithStores.returnAt_uniform._simp_1_8
#print axioms Obelisk.ConeWithStores.returnAt_uniform._simp_1_9
#print axioms Obelisk.ConeWithStores.run_lift
#print axioms Obelisk.ConeWithStores.sendMap_uniform
#print axioms Obelisk.ConeWithStores.sentBack_strict
#print axioms Obelisk.ConeWithStores.shareP
#print axioms Obelisk.ConeWithStores.shareP._proof_1
#print axioms Obelisk.ConeWithStores.shareP._proof_2
#print axioms Obelisk.ConeWithStores.shareP._proof_3
#print axioms Obelisk.ConeWithStores.shareP._proof_4
#print axioms Obelisk.ConeWithStores.shareP.congr_simp
#print axioms Obelisk.ConeWithStores.sharpDensity_half
#print axioms Obelisk.ConeWithStores.stepBound_fam
#print axioms Obelisk.ConeWithStores.step_lift
#print axioms Obelisk.ConeWithStores.storeRateW_level_half
#print axioms Obelisk.ConeWithStores.topStore_eq
#print axioms Obelisk.ConeWithStores.uneven_level_fixed_iff
#print axioms Obelisk.ConeWithStores.uneven_level_fixed_iff._proof_1_1
#print axioms Obelisk.ConeWithStores.uneven_not_level
#print axioms Obelisk.ConeWithStores.uneven_not_level._proof_1_1
#print axioms Obelisk.ConeWithStores.uneven_not_level._proof_1_2
