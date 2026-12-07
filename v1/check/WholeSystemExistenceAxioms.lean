import Obelisk.WholeSystemExistence

-- Agent-written (Claude Code subagent alpha-trion for the session e13cf057, 2026-11-12),
-- tracker #178 (records/runs/20261112-flow-existence/RESULTS.md). Kernel axioms for the
-- existence and uniqueness of solutions of the joined system in continuous time: the field
-- Lipschitz on the box, the tamed field (the field read at the state moved into the box) and its
-- global solutions by Picard-Lindelof, the box kept by them, existence for all time from every
-- start in the box, uniqueness, the semigroup property and continuity in the start, C-060's
-- items 5 to 8 without the existence assumption, and C-049's runs (existence, uniqueness, and the
-- converse of ofRun_isFlow). Every definition in the module is an ADDED candidate encoding and
-- adopts nothing.
-- Every declaration the module adds to the environment is listed, from an environment scan of the
-- module (proof auxiliaries and equation lemmas included; 51 declarations).
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false
#print axioms Obelisk.WholeSystemExistence.c049_hex
#print axioms Obelisk.WholeSystemExistence.c049_lower_quarter'
#print axioms Obelisk.WholeSystemExistence.c049_run_existsUnique
#print axioms Obelisk.WholeSystemExistence.c049_store_mem
#print axioms Obelisk.WholeSystemExistence.c049_upper_quarter'
#print axioms Obelisk.WholeSystemExistence.clampB_dist_le
#print axioms Obelisk.WholeSystemExistence.exists_flow_from_bottom
#print axioms Obelisk.WholeSystemExistence.exists_flow_from_top
#print axioms Obelisk.WholeSystemExistence.fam_flow_lower_quarter'
#print axioms Obelisk.WholeSystemExistence.fam_flow_upper_quarter'
#print axioms Obelisk.WholeSystemExistence.fam_hex
#print axioms Obelisk.WholeSystemExistence.field_abs_le
#print axioms Obelisk.WholeSystemExistence.field_dist_le
#print axioms Obelisk.WholeSystemExistence.field_lip_low
#print axioms Obelisk.WholeSystemExistence.field_lipschitzOnWith
#print axioms Obelisk.WholeSystemExistence.field_nonneg_of_eq_zero
#print axioms Obelisk.WholeSystemExistence.field_nonpos_of_eq_top
#print axioms Obelisk.WholeSystemExistence.field_nonpos_of_eq_top._simp_1_1
#print axioms Obelisk.WholeSystemExistence.field_nonpos_of_eq_top._simp_1_2
#print axioms Obelisk.WholeSystemExistence.field_nonpos_of_eq_top._simp_1_3
#print axioms Obelisk.WholeSystemExistence.field_nonpos_of_eq_top._simp_1_4
#print axioms Obelisk.WholeSystemExistence.field_nonpos_of_eq_top._simp_1_5
#print axioms Obelisk.WholeSystemExistence.field_nonpos_of_eq_top._simp_1_6
#print axioms Obelisk.WholeSystemExistence.field_nonpos_of_eq_top._simp_1_7
#print axioms Obelisk.WholeSystemExistence.flow_between_exists
#print axioms Obelisk.WholeSystemExistence.flow_dist_le
#print axioms Obelisk.WholeSystemExistence.flow_exists
#print axioms Obelisk.WholeSystemExistence.flow_existsUnique
#print axioms Obelisk.WholeSystemExistence.flow_limit_between'
#print axioms Obelisk.WholeSystemExistence.flow_semigroup
#print axioms Obelisk.WholeSystemExistence.flow_tendsto_of_unique'
#print axioms Obelisk.WholeSystemExistence.flow_unique
#print axioms Obelisk.WholeSystemExistence.ge_of_deriv_nonneg_below
#print axioms Obelisk.WholeSystemExistence.isFlow_hasDerivAt
#print axioms Obelisk.WholeSystemExistence.isRun_of_flow
#print axioms Obelisk.WholeSystemExistence.le_of_deriv_nonpos_above
#print axioms Obelisk.WholeSystemExistence.lipD
#print axioms Obelisk.WholeSystemExistence.lipD.eq_1
#print axioms Obelisk.WholeSystemExistence.lipD_nonneg
#print axioms Obelisk.WholeSystemExistence.lipK
#print axioms Obelisk.WholeSystemExistence.lipK_nonneg
#print axioms Obelisk.WholeSystemExistence.norm_le_top_of_inBox
#print axioms Obelisk.WholeSystemExistence.norm_tame_le
#print axioms Obelisk.WholeSystemExistence.row_nonneg
#print axioms Obelisk.WholeSystemExistence.tame
#print axioms Obelisk.WholeSystemExistence.tame.eq_1
#print axioms Obelisk.WholeSystemExistence.tameBound
#print axioms Obelisk.WholeSystemExistence.tame_eq
#print axioms Obelisk.WholeSystemExistence.tame_global
#print axioms Obelisk.WholeSystemExistence.tame_lipschitz
#print axioms Obelisk.WholeSystemExistence.tame_sol_inBox
