import Obelisk.CheckWavesInsideCone

-- Agent-written (Claude Code session e13cf057, 2026-11-12), tracker #171
-- (records/runs/20261112-theorist-check-intake/RESULTS.md). Kernel axioms for the research
-- session's theorist check of waves, the inside and the cone (sharpens C-043, C-047, C-040, C-041), tracker #163,
-- taken into the proof tree unchanged. Every definition in the module is an ADDED candidate
-- encoding and adopts nothing. Listed: every declaration the module adds to the environment,
-- from an environment scan of the built module (74 of 74; left out are 0 private
-- auxiliaries generated for pattern matches or notation and 0 code-generation auxiliaries,
-- which are not statements of the module).
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false

#print axioms Obelisk.TheoristCheck.T5.InSlice
#print axioms Obelisk.TheoristCheck.T5.Q
#print axioms Obelisk.TheoristCheck.T5.Q_convex
#print axioms Obelisk.TheoristCheck.T5.RuleAt
#print axioms Obelisk.TheoristCheck.T5.RuleOnSlice
#print axioms Obelisk.TheoristCheck.T5.base_circle_in_Q
#print axioms Obelisk.TheoristCheck.T5.cell_off_axis
#print axioms Obelisk.TheoristCheck.T5.collect_rank_one
#print axioms Obelisk.TheoristCheck.T5.deform_ends
#print axioms Obelisk.TheoristCheck.T5.deform_stays
#print axioms Obelisk.TheoristCheck.T5.diffProduct
#print axioms Obelisk.TheoristCheck.T5.extend
#print axioms Obelisk.TheoristCheck.T5.extend._proof_1
#print axioms Obelisk.TheoristCheck.T5.extend._proof_2
#print axioms Obelisk.TheoristCheck.T5.extend._proof_3
#print axioms Obelisk.TheoristCheck.T5.first_dim_moments_iff
#print axioms Obelisk.TheoristCheck.T5.injective_iff_finrank_range
#print axioms Obelisk.TheoristCheck.T5.injective_iff_finrank_range._proof_1_1
#print axioms Obelisk.TheoristCheck.T5.isCell_iff
#print axioms Obelisk.TheoristCheck.T5.kernelMatrix
#print axioms Obelisk.TheoristCheck.T5.kernelMatrix.eq_1
#print axioms Obelisk.TheoristCheck.T5.later_moments_add_nothing
#print axioms Obelisk.TheoristCheck.T5.latticeRule_iff_unit_rectInc
#print axioms Obelisk.TheoristCheck.T5.lattice_three_way
#print axioms Obelisk.TheoristCheck.T5.loop_sum_zero
#print axioms Obelisk.TheoristCheck.T5.minor_zero_of_rank_le_one
#print axioms Obelisk.TheoristCheck.T5.minor_zero_of_rank_le_one._proof_1_1
#print axioms Obelisk.TheoristCheck.T5.mirror_pair_fails
#print axioms Obelisk.TheoristCheck.T5.one_le_rank_of_ne
#print axioms Obelisk.TheoristCheck.T5.pos_minors_iff_log_split
#print axioms Obelisk.TheoristCheck.T5.pos_rank_one_log_split
#print axioms Obelisk.TheoristCheck.T5.product_violates_rule
#print axioms Obelisk.TheoristCheck.T5.rank_le_two_not_split
#print axioms Obelisk.TheoristCheck.T5.reads_eq_mulVec
#print axioms Obelisk.TheoristCheck.T5.rectInc
#print axioms Obelisk.TheoristCheck.T5.rect_inc
#print axioms Obelisk.TheoristCheck.T5.rect_inc._proof_1_1
#print axioms Obelisk.TheoristCheck.T5.rect_inc._proof_1_2
#print axioms Obelisk.TheoristCheck.T5.rect_inc._proof_1_3
#print axioms Obelisk.TheoristCheck.T5.rect_inc._proof_1_4
#print axioms Obelisk.TheoristCheck.T5.ring_counterexample
#print axioms Obelisk.TheoristCheck.T5.ring_counterexample._proof_1_1
#print axioms Obelisk.TheoristCheck.T5.sliceIx_split
#print axioms Obelisk.TheoristCheck.T5.slice_explicit
#print axioms Obelisk.TheoristCheck.T5.slice_explicit._proof_1_1
#print axioms Obelisk.TheoristCheck.T5.slice_explicit._proof_1_2
#print axioms Obelisk.TheoristCheck.T5.slice_explicit._proof_1_3
#print axioms Obelisk.TheoristCheck.T5.slice_explicit._proof_1_4
#print axioms Obelisk.TheoristCheck.T5.slice_explicit._proof_1_5
#print axioms Obelisk.TheoristCheck.T5.slice_explicit._proof_1_6
#print axioms Obelisk.TheoristCheck.T5.slice_explicit._proof_1_7
#print axioms Obelisk.TheoristCheck.T5.slice_explicit._proof_1_8
#print axioms Obelisk.TheoristCheck.T5.slice_minors_iff_log_split
#print axioms Obelisk.TheoristCheck.T5.slice_minors_iff_log_split._proof_1_1
#print axioms Obelisk.TheoristCheck.T5.slice_minors_iff_log_split._proof_1_2
#print axioms Obelisk.TheoristCheck.T5.slice_rule_iff_split
#print axioms Obelisk.TheoristCheck.T5.slice_rule_iff_split._proof_1_1
#print axioms Obelisk.TheoristCheck.T5.slice_rule_iff_split._proof_1_2
#print axioms Obelisk.TheoristCheck.T5.split_iff_no_interaction
#print axioms Obelisk.TheoristCheck.T5.split_rank_le_two
#print axioms Obelisk.TheoristCheck.T5.stack_injective_iff_rank
#print axioms Obelisk.TheoristCheck.T5.stack_n_implies_dim
#print axioms Obelisk.TheoristCheck.T5.static_not_determined
#print axioms Obelisk.TheoristCheck.T5.static_not_determined._proof_1_1
#print axioms Obelisk.TheoristCheck.T5.static_not_determined._proof_1_2
#print axioms Obelisk.TheoristCheck.T5.stores_total
#print axioms Obelisk.TheoristCheck.T5.strip_inc
#print axioms Obelisk.TheoristCheck.T5.strip_inc._proof_1_1
#print axioms Obelisk.TheoristCheck.T5.strip_inc._proof_1_2
#print axioms Obelisk.TheoristCheck.T5.strip_inc._proof_1_3
#print axioms Obelisk.TheoristCheck.T5.strip_inc._proof_1_4
#print axioms Obelisk.TheoristCheck.T5.sum_field_rule_and_product
#print axioms Obelisk.TheoristCheck.T5.two_point_example
#print axioms Obelisk.TheoristCheck.T5.weights_determined_iff_rank
