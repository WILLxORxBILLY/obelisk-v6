import Obelisk.InteriorStore

-- Agent-written (Claude Code session e13cf057, alpha-trion, 2026-11-11), tracker #160
-- (records/runs/20261111-formal-edition/InteriorStore-RESULTS.md). Kernel axioms for the
-- interior's store: plain saturation (H3), hardening (H8), preheating under the latch (B8),
-- gradient flows cannot pulse (B12). Every definition in the module is an ADDED candidate
-- encoding and adopts nothing. Every declaration the module adds to the environment is listed,
-- from an environment scan of the module (proof auxiliaries and equation lemmas included).
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false

#print axioms Obelisk.InteriorStore.IsGradientRun
#print axioms Obelisk.InteriorStore.IsGradientRun._proof_1
#print axioms Obelisk.InteriorStore.abs_le_of_sq_decay
#print axioms Obelisk.InteriorStore.antitoneOn_Ici_of_hasDerivAt
#print axioms Obelisk.InteriorStore.const_of_hasDerivAt_zero_Ici
#print axioms Obelisk.InteriorStore.gradient_energy_antitone
#print axioms Obelisk.InteriorStore.gradient_energy_deriv
#print axioms Obelisk.InteriorStore.gradient_no_pulse
#print axioms Obelisk.InteriorStore.gradient_small_often
#print axioms Obelisk.InteriorStore.gradient_small_often._simp_1_1
#print axioms Obelisk.InteriorStore.gradient_small_often._simp_1_2
#print axioms Obelisk.InteriorStore.gradient_small_often._simp_1_3
#print axioms Obelisk.InteriorStore.gradient_small_often._simp_1_4
#print axioms Obelisk.InteriorStore.gradient_small_often._simp_1_5
#print axioms Obelisk.InteriorStore.gradient_small_often._simp_1_6
#print axioms Obelisk.InteriorStore.gradient_small_often._simp_1_7
#print axioms Obelisk.InteriorStore.gradient_small_often_of_bounded
#print axioms Obelisk.InteriorStore.hypHard
#print axioms Obelisk.InteriorStore.hypHard.eq_1
#print axioms Obelisk.InteriorStore.hypHard_continuous
#print axioms Obelisk.InteriorStore.hypHard_mem
#print axioms Obelisk.InteriorStore.hypHard_monotone
#print axioms Obelisk.InteriorStore.hypHard_of_nonneg
#print axioms Obelisk.InteriorStore.hyp_more_lit_harder
#print axioms Obelisk.InteriorStore.hyp_rate_eq
#print axioms Obelisk.InteriorStore.linear_closed_form
#print axioms Obelisk.InteriorStore.plainRate
#print axioms Obelisk.InteriorStore.plainRate_eq
#print axioms Obelisk.InteriorStore.plainRest
#print axioms Obelisk.InteriorStore.plainRest_mem
#print axioms Obelisk.InteriorStore.plain_closed_form
#print axioms Obelisk.InteriorStore.plain_globally_stable
#print axioms Obelisk.InteriorStore.plain_rest_iff
#print axioms Obelisk.InteriorStore.preheat_front_iff
#print axioms Obelisk.InteriorStore.preheat_scaling
#print axioms Obelisk.InteriorStore.preheat_scaling._simp_1_1
#print axioms Obelisk.InteriorStore.preheat_scaling._simp_1_2
#print axioms Obelisk.InteriorStore.preheat_scaling._simp_1_3
#print axioms Obelisk.InteriorStore.preheat_scaling._simp_1_4
#print axioms Obelisk.InteriorStore.preheat_scaling._simp_1_5
#print axioms Obelisk.InteriorStore.preheat_scaling._simp_1_6
#print axioms Obelisk.InteriorStore.preheat_scaling._simp_1_7
#print axioms Obelisk.InteriorStore.push_crosses_iff
#print axioms Obelisk.InteriorStore.releaseOverPush
#print axioms Obelisk.InteriorStore.rest_unique_of_mild_softening
#print axioms Obelisk.InteriorStore.second_rest_needs_softening
#print axioms Obelisk.InteriorStore.sq_decay
#print axioms Obelisk.InteriorStore.stirRate
#print axioms Obelisk.InteriorStore.stirRate_eq
#print axioms Obelisk.InteriorStore.stir_closed_form
#print axioms Obelisk.InteriorStore.stir_le_max
#print axioms Obelisk.InteriorStore.stir_never_crosses
#print axioms Obelisk.InteriorStore.stir_rest_below_iff
#print axioms Obelisk.InteriorStore.storeRate
#print axioms Obelisk.InteriorStore.storeRate.eq_1
#print axioms Obelisk.InteriorStore.storeRate_strictAnti
#print axioms Obelisk.InteriorStore.storeRest_exists
#print axioms Obelisk.InteriorStore.storeRest_exists._simp_1_1
#print axioms Obelisk.InteriorStore.storeRest_exists._simp_1_2
#print axioms Obelisk.InteriorStore.storeRest_exists._simp_1_3
#print axioms Obelisk.InteriorStore.storeRest_exists._simp_1_4
#print axioms Obelisk.InteriorStore.storeRest_exists._simp_1_5
#print axioms Obelisk.InteriorStore.storeRest_exists._simp_1_6
#print axioms Obelisk.InteriorStore.storeRest_exists._simp_1_7
#print axioms Obelisk.InteriorStore.storeRest_mono_light
#print axioms Obelisk.InteriorStore.storeRest_nonneg
#print axioms Obelisk.InteriorStore.storeRest_strictMono_light
#print axioms Obelisk.InteriorStore.storeRest_unique
#print axioms Obelisk.InteriorStore.store_contract
#print axioms Obelisk.InteriorStore.store_globally_attracting
#print axioms Obelisk.InteriorStore.tendsto_exp_decay
#print axioms Obelisk.InteriorStore.tendsto_of_exp_bound
