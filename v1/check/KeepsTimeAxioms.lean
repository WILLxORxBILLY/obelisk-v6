import Obelisk.KeepsTime

-- Agent-written (Claude Code subagent alpha-trion for the session e13cf057, 2026-11-12),
-- tracker #189 (records/runs/20261112-keeps-time/RESULTS.md). Kernel axioms for a surface that
-- records arrivals by cell and step under C-042's walk: the spread of one departure (its strip,
-- total, sign, ends, and the sharp case); sliding a profile that is not zero loses nothing, and
-- only then; the arrivals by (cell, step) recover every place when pD + pX is not zero, and not
-- when it is zero; summed over steps they are one landing that registers n things; the turning
-- unit square, cell by cell and its length. Every definition in the module is an ADDED candidate
-- encoding and adopts nothing. Every declaration the module adds to the environment is listed,
-- from an environment scan of the built module (proof auxiliaries and equation lemmas included;
-- 161 declarations named here).
-- 3 private auxiliaries cannot be named here; the declaration that uses them is listed:
--   _private.Obelisk.KeepsTime.0.Obelisk.KeepsTime.kappa.match_1.eq_1
--   _private.Obelisk.KeepsTime.0.Obelisk.KeepsTime.kappa.match_1.eq_2
--   _private.Obelisk.KeepsTime.0.Obelisk.KeepsTime.kappa.match_1.splitter
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false

#print axioms Obelisk.KeepsTime.Acell
#print axioms Obelisk.KeepsTime.Acell.eq_1
#print axioms Obelisk.KeepsTime.Acell_mul_Bcell
#print axioms Obelisk.KeepsTime.Acell_mul_Bcell._proof_1_3
#print axioms Obelisk.KeepsTime.Acell_mul_Bcell._proof_1_4
#print axioms Obelisk.KeepsTime.Acell_mul_Bcell._proof_1_5
#print axioms Obelisk.KeepsTime.Acell_mul_Bcell._proof_1_6
#print axioms Obelisk.KeepsTime.Acell_nonneg
#print axioms Obelisk.KeepsTime.Acell_sq
#print axioms Obelisk.KeepsTime.Acell_sq._proof_1_1
#print axioms Obelisk.KeepsTime.Acell_sq._proof_1_2
#print axioms Obelisk.KeepsTime.Acell_sq._proof_1_3
#print axioms Obelisk.KeepsTime.Bcell
#print axioms Obelisk.KeepsTime.Bcell.eq_1
#print axioms Obelisk.KeepsTime.Bcell_nonneg
#print axioms Obelisk.KeepsTime.Bcell_sq
#print axioms Obelisk.KeepsTime.Bcell_sq._proof_1_1
#print axioms Obelisk.KeepsTime.D
#print axioms Obelisk.KeepsTime.D.eq_1
#print axioms Obelisk.KeepsTime.D_add_two_lt
#print axioms Obelisk.KeepsTime.D_add_two_lt._proof_1_1
#print axioms Obelisk.KeepsTime.arrT
#print axioms Obelisk.KeepsTime.arrT_apply
#print axioms Obelisk.KeepsTime.arrT_finrank
#print axioms Obelisk.KeepsTime.arrT_injective
#print axioms Obelisk.KeepsTime.arrT_not_injective
#print axioms Obelisk.KeepsTime.arrT_not_injective._simp_1_1
#print axioms Obelisk.KeepsTime.arrT_sq
#print axioms Obelisk.KeepsTime.arrT_sq._proof_1_10
#print axioms Obelisk.KeepsTime.arrT_sq._proof_1_11
#print axioms Obelisk.KeepsTime.arrT_sq._proof_1_5
#print axioms Obelisk.KeepsTime.arrT_sq._proof_1_6
#print axioms Obelisk.KeepsTime.arrT_sq._proof_1_7
#print axioms Obelisk.KeepsTime.arrT_sq._proof_1_8
#print axioms Obelisk.KeepsTime.arrT_sq._proof_1_9
#print axioms Obelisk.KeepsTime.arrT_sq._simp_1_4
#print axioms Obelisk.KeepsTime.coef
#print axioms Obelisk.KeepsTime.coef.eq_1
#print axioms Obelisk.KeepsTime.coef_dg
#print axioms Obelisk.KeepsTime.coef_outside
#print axioms Obelisk.KeepsTime.coef_outside._proof_1_1
#print axioms Obelisk.KeepsTime.coef_sharp
#print axioms Obelisk.KeepsTime.coef_sharp._proof_1_1
#print axioms Obelisk.KeepsTime.coef_sharp._proof_1_2
#print axioms Obelisk.KeepsTime.coef_sharp._proof_1_3
#print axioms Obelisk.KeepsTime.coef_sharp_coneK
#print axioms Obelisk.KeepsTime.dep
#print axioms Obelisk.KeepsTime.dep.eq_1
#print axioms Obelisk.KeepsTime.dep_c0
#print axioms Obelisk.KeepsTime.dep_c1
#print axioms Obelisk.KeepsTime.dep_c1._proof_1_3
#print axioms Obelisk.KeepsTime.dep_c2
#print axioms Obelisk.KeepsTime.dep_c2._proof_1_3
#print axioms Obelisk.KeepsTime.dep_c3
#print axioms Obelisk.KeepsTime.dep_c3._proof_1_3
#print axioms Obelisk.KeepsTime.dep_lt
#print axioms Obelisk.KeepsTime.dep_lt._proof_1_1
#print axioms Obelisk.KeepsTime.eq_of_arrT
#print axioms Obelisk.KeepsTime.four_cells
#print axioms Obelisk.KeepsTime.four_cells._proof_1_1
#print axioms Obelisk.KeepsTime.four_cells._proof_1_10
#print axioms Obelisk.KeepsTime.four_cells._proof_1_11
#print axioms Obelisk.KeepsTime.four_cells._proof_1_2
#print axioms Obelisk.KeepsTime.four_cells._proof_1_3
#print axioms Obelisk.KeepsTime.four_cells._proof_1_4
#print axioms Obelisk.KeepsTime.four_cells._proof_1_5
#print axioms Obelisk.KeepsTime.four_cells._proof_1_6
#print axioms Obelisk.KeepsTime.four_cells._proof_1_7
#print axioms Obelisk.KeepsTime.four_cells._proof_1_8
#print axioms Obelisk.KeepsTime.four_cells._proof_1_9
#print axioms Obelisk.KeepsTime.ind
#print axioms Obelisk.KeepsTime.ind.eq_1
#print axioms Obelisk.KeepsTime.ind_mul
#print axioms Obelisk.KeepsTime.ind_mul._proof_1_1
#print axioms Obelisk.KeepsTime.ind_mul._proof_1_2
#print axioms Obelisk.KeepsTime.ind_mul._proof_1_3
#print axioms Obelisk.KeepsTime.kappa
#print axioms Obelisk.KeepsTime.kappa.eq_1
#print axioms Obelisk.KeepsTime.kappa.eq_2
#print axioms Obelisk.KeepsTime.kappa.match_1
#print axioms Obelisk.KeepsTime.kappa_ends
#print axioms Obelisk.KeepsTime.kappa_ne_zero
#print axioms Obelisk.KeepsTime.kappa_nonneg
#print axioms Obelisk.KeepsTime.kappa_sharp
#print axioms Obelisk.KeepsTime.kappa_succ
#print axioms Obelisk.KeepsTime.kappa_sum
#print axioms Obelisk.KeepsTime.kappa_support
#print axioms Obelisk.KeepsTime.kappa_support._proof_1_4
#print axioms Obelisk.KeepsTime.kappa_zero
#print axioms Obelisk.KeepsTime.landing_coef_eq
#print axioms Obelisk.KeepsTime.landing_coef_eq._simp_1_1
#print axioms Obelisk.KeepsTime.landing_coef_eq._simp_1_2
#print axioms Obelisk.KeepsTime.landing_coef_eq._simp_1_3
#print axioms Obelisk.KeepsTime.landing_coef_eq._simp_1_4
#print axioms Obelisk.KeepsTime.landing_coef_eq._simp_1_5
#print axioms Obelisk.KeepsTime.landing_coef_eq._simp_1_6
#print axioms Obelisk.KeepsTime.landing_coef_eq._simp_1_7
#print axioms Obelisk.KeepsTime.norm_one_sub_inv_exp
#print axioms Obelisk.KeepsTime.norm_one_sub_inv_exp._simp_1_1
#print axioms Obelisk.KeepsTime.norm_one_sub_inv_exp._simp_1_2
#print axioms Obelisk.KeepsTime.norm_one_sub_inv_exp._simp_1_3
#print axioms Obelisk.KeepsTime.norm_one_sub_inv_exp._simp_1_4
#print axioms Obelisk.KeepsTime.norm_one_sub_inv_exp._simp_1_5
#print axioms Obelisk.KeepsTime.norm_one_sub_inv_exp._simp_1_6
#print axioms Obelisk.KeepsTime.norm_one_sub_inv_exp._simp_1_7
#print axioms Obelisk.KeepsTime.phase_landing
#print axioms Obelisk.KeepsTime.slide
#print axioms Obelisk.KeepsTime.slide._proof_1
#print axioms Obelisk.KeepsTime.slide._proof_2
#print axioms Obelisk.KeepsTime.slide_apply
#print axioms Obelisk.KeepsTime.slide_eq_zero
#print axioms Obelisk.KeepsTime.slide_eq_zero._proof_1_1
#print axioms Obelisk.KeepsTime.slide_eq_zero._proof_1_3
#print axioms Obelisk.KeepsTime.slide_eq_zero._proof_1_4
#print axioms Obelisk.KeepsTime.slide_eq_zero._simp_1_2
#print axioms Obelisk.KeepsTime.slide_injective
#print axioms Obelisk.KeepsTime.slide_injective_iff
#print axioms Obelisk.KeepsTime.step_block
#print axioms Obelisk.KeepsTime.step_block._proof_1_1
#print axioms Obelisk.KeepsTime.step_block._proof_1_2
#print axioms Obelisk.KeepsTime.step_block._proof_1_3
#print axioms Obelisk.KeepsTime.step_block._proof_1_5
#print axioms Obelisk.KeepsTime.step_block._proof_1_6
#print axioms Obelisk.KeepsTime.step_block._proof_1_7
#print axioms Obelisk.KeepsTime.step_block._proof_1_8
#print axioms Obelisk.KeepsTime.sum_Acell_sq
#print axioms Obelisk.KeepsTime.sum_Acell_sq._proof_1_2
#print axioms Obelisk.KeepsTime.sum_Acell_sq._proof_1_3
#print axioms Obelisk.KeepsTime.sum_Acell_sq._proof_1_4
#print axioms Obelisk.KeepsTime.sum_Acell_sq._simp_1_1
#print axioms Obelisk.KeepsTime.sum_Bcell_sq
#print axioms Obelisk.KeepsTime.sum_Bcell_sq._proof_1_1
#print axioms Obelisk.KeepsTime.sum_arrT
#print axioms Obelisk.KeepsTime.sum_arrT._simp_1_1
#print axioms Obelisk.KeepsTime.sum_ind
#print axioms Obelisk.KeepsTime.summed_area_finrank
#print axioms Obelisk.KeepsTime.summed_finrank
#print axioms Obelisk.KeepsTime.summed_sharp
#print axioms Obelisk.KeepsTime.turnArr
#print axioms Obelisk.KeepsTime.turnArr._proof_1
#print axioms Obelisk.KeepsTime.turnArr.eq_1
#print axioms Obelisk.KeepsTime.turnArr_eq
#print axioms Obelisk.KeepsTime.turnArr_eq._proof_1_10
#print axioms Obelisk.KeepsTime.turnArr_eq._proof_1_11
#print axioms Obelisk.KeepsTime.turnArr_eq._proof_1_2
#print axioms Obelisk.KeepsTime.turnArr_eq._proof_1_3
#print axioms Obelisk.KeepsTime.turnArr_eq._proof_1_4
#print axioms Obelisk.KeepsTime.turnArr_eq._proof_1_5
#print axioms Obelisk.KeepsTime.turnArr_eq._proof_1_6
#print axioms Obelisk.KeepsTime.turnArr_eq._proof_1_7
#print axioms Obelisk.KeepsTime.turnArr_eq._proof_1_8
#print axioms Obelisk.KeepsTime.turnArr_eq._simp_1_9
#print axioms Obelisk.KeepsTime.turnArr_length_sq
#print axioms Obelisk.KeepsTime.turnArr_length_sq._simp_1_1
#print axioms Obelisk.KeepsTime.turnArr_norm
#print axioms Obelisk.KeepsTime.turning_length
#print axioms Obelisk.KeepsTime.walk_sharp
#print axioms Obelisk.KeepsTime.walk_sharp._proof_1_1
#print axioms Obelisk.KeepsTime.walk_sharp._proof_1_2
#print axioms Obelisk.KeepsTime.walk_sharp._proof_1_3
#print axioms Obelisk.KeepsTime.walk_sharp._proof_1_4
