import Obelisk.ArrivalShare

-- Agent-written (Claude Code subagent alpha-trion for the session e13cf057, 2026-11-13 UTC),
-- tracker #202 (records/runs/20261113-arrival-share/RESULTS.md). Kernel axioms for a share sent
-- back that depends on the arrival as well as the store: the jump at a stepped rate; a fixed
-- capacity as a member and no store-only share as one; never two rests at one rate; the mix is
-- the law; pooled counts reading hardening as softening; rests that depend on the kind arriving.
-- Every definition in the module is an ADDED candidate encoding and adopts nothing. Every
-- declaration the module adds to the environment is listed, from an environment scan of the
-- built module (proof auxiliaries and equation lemmas included, and one equation lemma of
-- StoreRestRise.takenIn generated here; 106 declarations named here; no private auxiliaries).
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false

#print axioms Obelisk.ArrivalShare.allHard
#print axioms Obelisk.ArrivalShare.allHard.eq_1
#print axioms Obelisk.ArrivalShare.allSoft
#print axioms Obelisk.ArrivalShare.allSoft.eq_1
#print axioms Obelisk.ArrivalShare.capLevel_existsUnique
#print axioms Obelisk.ArrivalShare.capShare
#print axioms Obelisk.ArrivalShare.capShare_eq_max
#print axioms Obelisk.ArrivalShare.capShare_mem
#print axioms Obelisk.ArrivalShare.capShare_monotone
#print axioms Obelisk.ArrivalShare.capShare_takenIn
#print axioms Obelisk.ArrivalShare.capacity_flat
#print axioms Obelisk.ArrivalShare.capacity_rest
#print axioms Obelisk.ArrivalShare.capacity_rest._simp_1_1
#print axioms Obelisk.ArrivalShare.capacity_rest._simp_1_2
#print axioms Obelisk.ArrivalShare.capacity_rest._simp_1_3
#print axioms Obelisk.ArrivalShare.capacity_rest._simp_1_4
#print axioms Obelisk.ArrivalShare.capacity_rest._simp_1_5
#print axioms Obelisk.ArrivalShare.capacity_rest._simp_1_6
#print axioms Obelisk.ArrivalShare.capacity_rest._simp_1_7
#print axioms Obelisk.ArrivalShare.hardKind
#print axioms Obelisk.ArrivalShare.hardKind.eq_1
#print axioms Obelisk.ArrivalShare.hardKind_continuous
#print axioms Obelisk.ArrivalShare.hardKind_mem
#print axioms Obelisk.ArrivalShare.hardKind_monotone
#print axioms Obelisk.ArrivalShare.hardSoft
#print axioms Obelisk.ArrivalShare.hardSoft.eq_1
#print axioms Obelisk.ArrivalShare.kindRate
#print axioms Obelisk.ArrivalShare.kindRate.eq_1
#print axioms Obelisk.ArrivalShare.kindRateUptake
#print axioms Obelisk.ArrivalShare.kindRateUptake_eq_storeRate
#print axioms Obelisk.ArrivalShare.kindRateUptake_eq_storeRate._simp_1_1
#print axioms Obelisk.ArrivalShare.kindRateUptake_eq_storeRate._simp_1_2
#print axioms Obelisk.ArrivalShare.kindRateUptake_eq_storeRate._simp_1_3
#print axioms Obelisk.ArrivalShare.kindRateUptake_eq_storeRate._simp_1_4
#print axioms Obelisk.ArrivalShare.kindRateUptake_eq_storeRate._simp_1_5
#print axioms Obelisk.ArrivalShare.kindRateUptake_eq_storeRate._simp_1_6
#print axioms Obelisk.ArrivalShare.kindRateUptake_eq_storeRate._simp_1_7
#print axioms Obelisk.ArrivalShare.kindRate_eq_storeRate
#print axioms Obelisk.ArrivalShare.kindRate_eq_storeRate._simp_1_1
#print axioms Obelisk.ArrivalShare.kindRate_eq_storeRate._simp_1_2
#print axioms Obelisk.ArrivalShare.kindRate_eq_storeRate._simp_1_3
#print axioms Obelisk.ArrivalShare.kindRate_eq_storeRate._simp_1_4
#print axioms Obelisk.ArrivalShare.kindRate_eq_storeRate._simp_1_5
#print axioms Obelisk.ArrivalShare.kindRate_eq_storeRate._simp_1_6
#print axioms Obelisk.ArrivalShare.kindRate_eq_storeRate._simp_1_7
#print axioms Obelisk.ArrivalShare.kindRate_rest_le_one
#print axioms Obelisk.ArrivalShare.kindRate_rest_unique
#print axioms Obelisk.ArrivalShare.memory_depends_on_kind
#print axioms Obelisk.ArrivalShare.memory_mixed_ninetenths
#print axioms Obelisk.ArrivalShare.mix1
#print axioms Obelisk.ArrivalShare.mix1._proof_1
#print axioms Obelisk.ArrivalShare.mix1.eq_1
#print axioms Obelisk.ArrivalShare.mix2
#print axioms Obelisk.ArrivalShare.mix2._proof_1
#print axioms Obelisk.ArrivalShare.mix2._proof_2
#print axioms Obelisk.ArrivalShare.mix2._proof_3
#print axioms Obelisk.ArrivalShare.mix2._proof_4
#print axioms Obelisk.ArrivalShare.mix2.eq_1
#print axioms Obelisk.ArrivalShare.mixNineTenths
#print axioms Obelisk.ArrivalShare.mixNineTenths._proof_1
#print axioms Obelisk.ArrivalShare.mixNineTenths._proof_2
#print axioms Obelisk.ArrivalShare.mixNineTenths.eq_1
#print axioms Obelisk.ArrivalShare.plainShare_continuous
#print axioms Obelisk.ArrivalShare.plainShare_mem
#print axioms Obelisk.ArrivalShare.plainShare_monotone
#print axioms Obelisk.ArrivalShare.pooled
#print axioms Obelisk.ArrivalShare.pooled.eq_1
#print axioms Obelisk.ArrivalShare.pooledUptake
#print axioms Obelisk.ArrivalShare.pooled_continuous
#print axioms Obelisk.ArrivalShare.pooled_mem
#print axioms Obelisk.ArrivalShare.pooled_monotone
#print axioms Obelisk.ArrivalShare.pooled_mul_total
#print axioms Obelisk.ArrivalShare.pooled_mul_total._simp_1_1
#print axioms Obelisk.ArrivalShare.pooled_mul_total._simp_1_2
#print axioms Obelisk.ArrivalShare.pooled_mul_total._simp_1_3
#print axioms Obelisk.ArrivalShare.pooled_mul_total._simp_1_4
#print axioms Obelisk.ArrivalShare.pooled_mul_total._simp_1_5
#print axioms Obelisk.ArrivalShare.pooled_mul_total._simp_1_6
#print axioms Obelisk.ArrivalShare.pooled_mul_total._simp_1_7
#print axioms Obelisk.ArrivalShare.pooled_reverses
#print axioms Obelisk.ArrivalShare.rate_share_rest_le_one
#print axioms Obelisk.ArrivalShare.rate_share_rest_unique
#print axioms Obelisk.ArrivalShare.shareA
#print axioms Obelisk.ArrivalShare.shareA._proof_1
#print axioms Obelisk.ArrivalShare.shareA._proof_2
#print axioms Obelisk.ArrivalShare.shareA.eq_1
#print axioms Obelisk.ArrivalShare.shareB
#print axioms Obelisk.ArrivalShare.shareB._proof_1
#print axioms Obelisk.ArrivalShare.shareB.eq_1
#print axioms Obelisk.ArrivalShare.softKind
#print axioms Obelisk.ArrivalShare.softKind.eq_1
#print axioms Obelisk.ArrivalShare.softKind_antitone
#print axioms Obelisk.ArrivalShare.softKind_continuous
#print axioms Obelisk.ArrivalShare.softKind_mem
#print axioms Obelisk.ArrivalShare.stepRate
#print axioms Obelisk.ArrivalShare.stepRate.eq_1
#print axioms Obelisk.ArrivalShare.stepShare_continuousAt_iff
#print axioms Obelisk.ArrivalShare.stepShare_left
#print axioms Obelisk.ArrivalShare.stepShare_right
#print axioms Obelisk.ArrivalShare.storeOnly_equal_intake_zero
#print axioms Obelisk.ArrivalShare.storeOnly_share_continuousAt
#print axioms Obelisk.ArrivalShare.storeOnly_share_continuousAt_run
#print axioms Obelisk.ArrivalShare.storeOnly_two_rates_rest
#print axioms Obelisk.ArrivalShare.twoShares
#print axioms Obelisk.ArrivalShare.twoShares.eq_1
#print axioms Obelisk.StoreRestRise.takenIn.eq_1
