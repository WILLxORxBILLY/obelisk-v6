import Obelisk.StoreRestRise

-- Agent-written (Claude Code subagent alpha-trion for the session e13cf057, 2026-11-13 UTC),
-- tracker #200 (records/runs/20261113-store-rest-rise/RESULTS.md). Kernel axioms for how little
-- the rest curve can rise under C-045 item 2: the rate taken in at rest equals the leak; the rest
-- curve never falls and rises by at most the extra arrivals times the share taken in; the band;
-- the ramp, its rest strictly inside the climb, and a rise as small as one likes; never nothing
-- (no fixed capacity, the share that jumps); same rate, same rest; the plain law fitted at a base
-- against a ramp. Every definition in the module is an ADDED candidate encoding and adopts
-- nothing. Every declaration the module adds to the environment is listed, from an environment
-- scan of the built module (proof auxiliaries and equation lemmas included; 70 declarations
-- named here; no private auxiliaries).
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false

#print axioms Obelisk.StoreRestRise.band_needs_nonneg
#print axioms Obelisk.StoreRestRise.const_one_takes_nothing
#print axioms Obelisk.StoreRestRise.jump
#print axioms Obelisk.StoreRestRise.jump.eq_1
#print axioms Obelisk.StoreRestRise.jump_mem
#print axioms Obelisk.StoreRestRise.jump_monotone
#print axioms Obelisk.StoreRestRise.jump_no_rest
#print axioms Obelisk.StoreRestRise.no_fixed_capacity
#print axioms Obelisk.StoreRestRise.plainFit
#print axioms Obelisk.StoreRestRise.plainIntake
#print axioms Obelisk.StoreRestRise.plainShare
#print axioms Obelisk.StoreRestRise.plainShare.eq_1
#print axioms Obelisk.StoreRestRise.plainShare_eq_ramp
#print axioms Obelisk.StoreRestRise.plain_fit_reproduces
#print axioms Obelisk.StoreRestRise.plain_fit_reproduces._simp_1_1
#print axioms Obelisk.StoreRestRise.plain_fit_reproduces._simp_1_2
#print axioms Obelisk.StoreRestRise.plain_fit_reproduces._simp_1_3
#print axioms Obelisk.StoreRestRise.plain_fit_reproduces._simp_1_4
#print axioms Obelisk.StoreRestRise.plain_fit_reproduces._simp_1_5
#print axioms Obelisk.StoreRestRise.plain_fit_reproduces._simp_1_6
#print axioms Obelisk.StoreRestRise.plain_fit_reproduces._simp_1_7
#print axioms Obelisk.StoreRestRise.plain_rise_pos
#print axioms Obelisk.StoreRestRise.plain_rise_pos._simp_1_1
#print axioms Obelisk.StoreRestRise.plain_rise_pos._simp_1_2
#print axioms Obelisk.StoreRestRise.plain_rise_pos._simp_1_3
#print axioms Obelisk.StoreRestRise.plain_rise_pos._simp_1_4
#print axioms Obelisk.StoreRestRise.plain_rise_pos._simp_1_5
#print axioms Obelisk.StoreRestRise.plain_rise_pos._simp_1_6
#print axioms Obelisk.StoreRestRise.plain_rise_pos._simp_1_7
#print axioms Obelisk.StoreRestRise.plain_takenIn
#print axioms Obelisk.StoreRestRise.plain_takenIn._simp_1_1
#print axioms Obelisk.StoreRestRise.plain_takenIn._simp_1_2
#print axioms Obelisk.StoreRestRise.plain_takenIn._simp_1_3
#print axioms Obelisk.StoreRestRise.plain_takenIn._simp_1_4
#print axioms Obelisk.StoreRestRise.plain_takenIn._simp_1_5
#print axioms Obelisk.StoreRestRise.plain_takenIn._simp_1_6
#print axioms Obelisk.StoreRestRise.plain_takenIn._simp_1_7
#print axioms Obelisk.StoreRestRise.ramp
#print axioms Obelisk.StoreRestRise.ramp.eq_1
#print axioms Obelisk.StoreRestRise.rampRest
#print axioms Obelisk.StoreRestRise.rampRest_eq_brief
#print axioms Obelisk.StoreRestRise.rampRest_eq_brief._simp_1_1
#print axioms Obelisk.StoreRestRise.rampRest_eq_brief._simp_1_2
#print axioms Obelisk.StoreRestRise.rampRest_eq_brief._simp_1_3
#print axioms Obelisk.StoreRestRise.rampRest_eq_brief._simp_1_4
#print axioms Obelisk.StoreRestRise.rampRest_eq_brief._simp_1_5
#print axioms Obelisk.StoreRestRise.rampRest_eq_brief._simp_1_6
#print axioms Obelisk.StoreRestRise.rampRest_eq_brief._simp_1_7
#print axioms Obelisk.StoreRestRise.ramp_beats_plain
#print axioms Obelisk.StoreRestRise.ramp_continuous
#print axioms Obelisk.StoreRestRise.ramp_mem
#print axioms Obelisk.StoreRestRise.ramp_monotone
#print axioms Obelisk.StoreRestRise.ramp_of_ge
#print axioms Obelisk.StoreRestRise.ramp_of_le
#print axioms Obelisk.StoreRestRise.ramp_of_mem
#print axioms Obelisk.StoreRestRise.ramp_rest
#print axioms Obelisk.StoreRestRise.rest_mem_band
#print axioms Obelisk.StoreRestRise.rest_mem_band01
#print axioms Obelisk.StoreRestRise.rise_arbitrarily_small
#print axioms Obelisk.StoreRestRise.same_rate_same_rest
#print axioms Obelisk.StoreRestRise.same_rate_same_rest_of_unique
#print axioms Obelisk.StoreRestRise.step_no_rest
#print axioms Obelisk.StoreRestRise.step_rest
#print axioms Obelisk.StoreRestRise.takenIn
#print axioms Obelisk.StoreRestRise.takenIn_band_diff
#print axioms Obelisk.StoreRestRise.takenIn_eq_leak
#print axioms Obelisk.StoreRestRise.takenIn_mono
#print axioms Obelisk.StoreRestRise.takenIn_rise_le
#print axioms Obelisk.StoreRestRise.takenIn_strictMono
#print axioms Obelisk.StoreRestRise.takenIn_strict_of_pos
