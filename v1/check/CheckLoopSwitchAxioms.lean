import Obelisk.CheckLoopSwitch

-- Agent-written (Claude Code session e13cf057, 2026-11-12), tracker #171
-- (records/runs/20261112-theorist-check-intake/RESULTS.md). Kernel axioms for the research
-- session's theorist check of the loop's switch (sharpens C-044, C-051), tracker #163,
-- taken into the proof tree unchanged. Every definition in the module is an ADDED candidate
-- encoding and adopts nothing. Listed: every declaration the module adds to the environment,
-- from an environment scan of the built module (93 of 93; left out are 0 private
-- auxiliaries generated for pattern matches or notation and 0 code-generation auxiliaries,
-- which are not statements of the module).
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false

#print axioms Obelisk.TheoristCheck.T1.added_law_deriv
#print axioms Obelisk.TheoristCheck.T1.at_most_one_lit
#print axioms Obelisk.TheoristCheck.T1.below_switch_bound
#print axioms Obelisk.TheoristCheck.T1.deriv_le_ratio
#print axioms Obelisk.TheoristCheck.T1.deriv_le_ratio._simp_1_1
#print axioms Obelisk.TheoristCheck.T1.deriv_le_ratio._simp_1_2
#print axioms Obelisk.TheoristCheck.T1.deriv_le_ratio._simp_1_3
#print axioms Obelisk.TheoristCheck.T1.deriv_le_ratio._simp_1_4
#print axioms Obelisk.TheoristCheck.T1.deriv_le_ratio._simp_1_5
#print axioms Obelisk.TheoristCheck.T1.deriv_le_ratio._simp_1_6
#print axioms Obelisk.TheoristCheck.T1.deriv_le_ratio._simp_1_7
#print axioms Obelisk.TheoristCheck.T1.deriv_le_ratio._simp_1_8
#print axioms Obelisk.TheoristCheck.T1.deriv_tanh
#print axioms Obelisk.TheoristCheck.T1.deriv_zero_eq
#print axioms Obelisk.TheoristCheck.T1.differentiable_tanh
#print axioms Obelisk.TheoristCheck.T1.hasDerivAt_tanh
#print axioms Obelisk.TheoristCheck.T1.le_zero_of_le_gain
#print axioms Obelisk.TheoristCheck.T1.lin_exists
#print axioms Obelisk.TheoristCheck.T1.lin_unique
#print axioms Obelisk.TheoristCheck.T1.lit_between
#print axioms Obelisk.TheoristCheck.T1.lit_order_one
#print axioms Obelisk.TheoristCheck.T1.lit_order_one._simp_1_1
#print axioms Obelisk.TheoristCheck.T1.lit_order_one._simp_1_2
#print axioms Obelisk.TheoristCheck.T1.lit_order_one._simp_1_3
#print axioms Obelisk.TheoristCheck.T1.lit_order_one._simp_1_4
#print axioms Obelisk.TheoristCheck.T1.lit_order_one._simp_1_5
#print axioms Obelisk.TheoristCheck.T1.lit_order_one._simp_1_6
#print axioms Obelisk.TheoristCheck.T1.lit_order_one._simp_1_7
#print axioms Obelisk.TheoristCheck.T1.lit_order_two
#print axioms Obelisk.TheoristCheck.T1.nondecr_from_zero
#print axioms Obelisk.TheoristCheck.T1.one_div_cosh_sq
#print axioms Obelisk.TheoristCheck.T1.onset_continuous
#print axioms Obelisk.TheoristCheck.T1.ratResp
#print axioms Obelisk.TheoristCheck.T1.ratResp.eq_1
#print axioms Obelisk.TheoristCheck.T1.ratResp_of_nonneg
#print axioms Obelisk.TheoristCheck.T1.rat_rate_lit
#print axioms Obelisk.TheoristCheck.T1.rat_rate_lit._simp_1_1
#print axioms Obelisk.TheoristCheck.T1.rat_rate_lit._simp_1_2
#print axioms Obelisk.TheoristCheck.T1.rat_rate_lit._simp_1_3
#print axioms Obelisk.TheoristCheck.T1.rat_rate_lit._simp_1_4
#print axioms Obelisk.TheoristCheck.T1.rat_rate_lit._simp_1_5
#print axioms Obelisk.TheoristCheck.T1.rat_rate_lit._simp_1_6
#print axioms Obelisk.TheoristCheck.T1.rat_rate_lit._simp_1_7
#print axioms Obelisk.TheoristCheck.T1.rat_ratio
#print axioms Obelisk.TheoristCheck.T1.rat_state
#print axioms Obelisk.TheoristCheck.T1.rate_at_silence
#print axioms Obelisk.TheoristCheck.T1.rate_driven_ge
#print axioms Obelisk.TheoristCheck.T1.rate_lit_nonneg
#print axioms Obelisk.TheoristCheck.T1.response_rat
#print axioms Obelisk.TheoristCheck.T1.response_rat._simp_1_2
#print axioms Obelisk.TheoristCheck.T1.response_root
#print axioms Obelisk.TheoristCheck.T1.response_root._simp_1_2
#print axioms Obelisk.TheoristCheck.T1.response_tanh
#print axioms Obelisk.TheoristCheck.T1.response_tanh._simp_1_1
#print axioms Obelisk.TheoristCheck.T1.response_tanh._simp_1_2
#print axioms Obelisk.TheoristCheck.T1.response_tanh._simp_1_3
#print axioms Obelisk.TheoristCheck.T1.response_tanh._simp_1_4
#print axioms Obelisk.TheoristCheck.T1.response_tanh._simp_1_5
#print axioms Obelisk.TheoristCheck.T1.response_tanh._simp_1_6
#print axioms Obelisk.TheoristCheck.T1.response_tanh._simp_1_7
#print axioms Obelisk.TheoristCheck.T1.response_tanh._simp_1_8
#print axioms Obelisk.TheoristCheck.T1.rootResp
#print axioms Obelisk.TheoristCheck.T1.rootResp.eq_1
#print axioms Obelisk.TheoristCheck.T1.rootResp_of_nonneg
#print axioms Obelisk.TheoristCheck.T1.root_state_bounds
#print axioms Obelisk.TheoristCheck.T1.root_state_iff
#print axioms Obelisk.TheoristCheck.T1.rows_lit_of_irreducible
#print axioms Obelisk.TheoristCheck.T1.swap_sum
#print axioms Obelisk.TheoristCheck.T1.tanh_div_strictAntiOn
#print axioms Obelisk.TheoristCheck.T1.tanh_div_strictAntiOn._simp_1_1
#print axioms Obelisk.TheoristCheck.T1.tanh_div_strictAntiOn._simp_1_2
#print axioms Obelisk.TheoristCheck.T1.tanh_div_strictAntiOn._simp_1_3
#print axioms Obelisk.TheoristCheck.T1.tanh_div_strictAntiOn._simp_1_4
#print axioms Obelisk.TheoristCheck.T1.tanh_div_strictAntiOn._simp_1_5
#print axioms Obelisk.TheoristCheck.T1.tanh_div_strictAntiOn._simp_1_6
#print axioms Obelisk.TheoristCheck.T1.tanh_div_strictAntiOn._simp_1_7
#print axioms Obelisk.TheoristCheck.T1.tanh_div_strictAntiOn._simp_1_8
#print axioms Obelisk.TheoristCheck.T1.tanh_le_self
#print axioms Obelisk.TheoristCheck.T1.tanh_lower
#print axioms Obelisk.TheoristCheck.T1.tanh_monotone
#print axioms Obelisk.TheoristCheck.T1.tanh_nonneg
#print axioms Obelisk.TheoristCheck.T1.tanh_rate_lit
#print axioms Obelisk.TheoristCheck.T1.tanh_rate_lit._simp_1_1
#print axioms Obelisk.TheoristCheck.T1.tanh_rate_lit._simp_1_2
#print axioms Obelisk.TheoristCheck.T1.tanh_rate_lit._simp_1_3
#print axioms Obelisk.TheoristCheck.T1.tanh_rate_lit._simp_1_4
#print axioms Obelisk.TheoristCheck.T1.tanh_rate_lit._simp_1_5
#print axioms Obelisk.TheoristCheck.T1.tanh_rate_lit._simp_1_6
#print axioms Obelisk.TheoristCheck.T1.tanh_rate_lit._simp_1_7
#print axioms Obelisk.TheoristCheck.T1.tanh_state_bounds
#print axioms Obelisk.TheoristCheck.T1.tanh_strictConcaveOn
#print axioms Obelisk.TheoristCheck.T1.tanh_strictConcaveOn._simp_1_1
#print axioms Obelisk.TheoristCheck.T1.tanh_upper
