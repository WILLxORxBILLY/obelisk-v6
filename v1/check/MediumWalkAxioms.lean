import Obelisk.MediumWalk

-- Agent-written (Claude Code, alpha-trion, 2026-11-11), tracker #160
-- (records/runs/20261111-formal-edition/MediumWalk-RESULTS.md). Kernel axioms for the two-cast
-- walk (results M1, M2, M5, M6, M8 of the theory candidate's section 2.3 D).
-- Every definition in the module is an ADDED candidate encoding and adopts nothing. Every
-- declaration the module adds to the environment is listed, from an environment scan of the
-- module (all constants with prefix Obelisk.MediumWalk; generated equation lemmas and proof
-- auxiliaries included).
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false

#print axioms Obelisk.MediumWalk.Amt
#print axioms Obelisk.MediumWalk.acrossTot
#print axioms Obelisk.MediumWalk.acrossTot_conserved_iff
#print axioms Obelisk.MediumWalk.acrossTot_eq
#print axioms Obelisk.MediumWalk.barrier_convex
#print axioms Obelisk.MediumWalk.cast_point_share
#print axioms Obelisk.MediumWalk.cast_point_share_normalised
#print axioms Obelisk.MediumWalk.cast_point_share_normalised._proof_1_1
#print axioms Obelisk.MediumWalk.cast_points
#print axioms Obelisk.MediumWalk.cast_points._proof_1_6
#print axioms Obelisk.MediumWalk.cast_points._proof_1_7
#print axioms Obelisk.MediumWalk.cellSum
#print axioms Obelisk.MediumWalk.cell_joint_bounds
#print axioms Obelisk.MediumWalk.cell_work_rise_le_log_two
#print axioms Obelisk.MediumWalk.departure
#print axioms Obelisk.MediumWalk.departure_after_steps
#print axioms Obelisk.MediumWalk.downTot
#print axioms Obelisk.MediumWalk.downTot_conserved_iff
#print axioms Obelisk.MediumWalk.downTot_eq
#print axioms Obelisk.MediumWalk.down_point_below_base
#print axioms Obelisk.MediumWalk.imbalance
#print axioms Obelisk.MediumWalk.init
#print axioms Obelisk.MediumWalk.init.eq_1
#print axioms Obelisk.MediumWalk.jointSum
#print axioms Obelisk.MediumWalk.jointSum.eq_1
#print axioms Obelisk.MediumWalk.jointSum_step
#print axioms Obelisk.MediumWalk.landing_in_strip
#print axioms Obelisk.MediumWalk.landing_on_cone
#print axioms Obelisk.MediumWalk.mul_log_pair
#print axioms Obelisk.MediumWalk.on_surface_iff
#print axioms Obelisk.MediumWalk.outside_before_arrival
#print axioms Obelisk.MediumWalk.pair_convex_le
#print axioms Obelisk.MediumWalk.removal_can_raise_sum
#print axioms Obelisk.MediumWalk.removal_factorises
#print axioms Obelisk.MediumWalk.smoothing_keeps_amount
#print axioms Obelisk.MediumWalk.smoothing_keeps_amount._simp_1_1
#print axioms Obelisk.MediumWalk.smoothing_never_raises
#print axioms Obelisk.MediumWalk.sq_step
#print axioms Obelisk.MediumWalk.sq_step._simp_1_1
#print axioms Obelisk.MediumWalk.sq_walk_le
#print axioms Obelisk.MediumWalk.step
#print axioms Obelisk.MediumWalk.step.eq_1
#print axioms Obelisk.MediumWalk.step_convex_le
#print axioms Obelisk.MediumWalk.step_smul
#print axioms Obelisk.MediumWalk.sum_imb_step
#print axioms Obelisk.MediumWalk.sum_step_fst
#print axioms Obelisk.MediumWalk.sum_step_snd
#print axioms Obelisk.MediumWalk.sum_tot_step
#print axioms Obelisk.MediumWalk.tot
#print axioms Obelisk.MediumWalk.tot.eq_1
#print axioms Obelisk.MediumWalk.walk
#print axioms Obelisk.MediumWalk.walk._f
#print axioms Obelisk.MediumWalk.walk._sunfold
#print axioms Obelisk.MediumWalk.walk._unsafe_rec
#print axioms Obelisk.MediumWalk.walk.eq_1
#print axioms Obelisk.MediumWalk.walk.eq_2
#print axioms Obelisk.MediumWalk.walk.eq_def
#print axioms Obelisk.MediumWalk.walk.match_1
#print axioms Obelisk.MediumWalk.walkRem
#print axioms Obelisk.MediumWalk.walkRem._f
#print axioms Obelisk.MediumWalk.walkRem._sunfold
#print axioms Obelisk.MediumWalk.walkRem._unsafe_rec
#print axioms Obelisk.MediumWalk.walkRem.eq_1
#print axioms Obelisk.MediumWalk.walkRem.eq_2
#print axioms Obelisk.MediumWalk.walkRem.eq_def
#print axioms Obelisk.MediumWalk.walkRem_convex_step
#print axioms Obelisk.MediumWalk.walkRem_eq
#print axioms Obelisk.MediumWalk.walk_barrier_work_antitone
#print axioms Obelisk.MediumWalk.walk_convex_antitone
#print axioms Obelisk.MediumWalk.walk_ends_zero
#print axioms Obelisk.MediumWalk.walk_ends_zero._proof_1_6
#print axioms Obelisk.MediumWalk.walk_mass
#print axioms Obelisk.MediumWalk.walk_nonneg
#print axioms Obelisk.MediumWalk.walk_succ_out
#print axioms Obelisk.MediumWalk.walk_succ_out._proof_1_1
#print axioms Obelisk.MediumWalk.walk_support
#print axioms Obelisk.MediumWalk.walk_support._proof_1_1
#print axioms Obelisk.MediumWalk.walk_support._proof_1_2
#print axioms Obelisk.MediumWalk.walk_support._proof_1_7
#print axioms Obelisk.MediumWalk.walk_support._proof_1_8
#print axioms Obelisk.MediumWalk.walk_support._proof_1_9
