import Obelisk.HiddenInformation

-- Agent-written (Claude Code subagent alpha-trion for the worker session on branch
-- claude/cone-state-space-af3d66, 2026-11-12 local date; run folder dated 2026-11-13 UTC),
-- tracker #203 (records/runs/20261113-cone-state-space/GATE1-A-NOTES.md). Kernel axioms for
-- hidden information: relative entropy and Gibbs's inequality; data processing for finite
-- stochastic maps; out and back as the relative-entropy projection onto products (the Pythagorean
-- identity, the maximum-entropy reading, the correction that the plain measure is not minimised
-- without fixing the total); shared information never raised by separate stochastic maps on the
-- two arms and zero exactly on products; the records' all-at-once step raising it from zero under
-- C-072 item 5's conditions, with an exact two-cell instance. Every definition in the module is an
-- ADDED candidate encoding and adopts nothing. Every declaration the module adds to the
-- environment is listed, from an environment scan of the module compiled standalone from source
-- (the module has no built .olean yet; the same scan applied to TheWall.lean reproduces the 298
-- names of check/TheWallAxioms.lean exactly); proof auxiliaries and equation lemmas included;
-- 91 declarations named here; no private auxiliaries.
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false

#print axioms Obelisk.HiddenInformation.Stochastic
#print axioms Obelisk.HiddenInformation.colTot_nonneg
#print axioms Obelisk.HiddenInformation.colTot_push_kron
#print axioms Obelisk.HiddenInformation.cone_step_creates
#print axioms Obelisk.HiddenInformation.cone_sweep_le
#print axioms Obelisk.HiddenInformation.dpi_term
#print axioms Obelisk.HiddenInformation.flowStep_prod_self_apply
#print axioms Obelisk.HiddenInformation.fold_nonneg
#print axioms Obelisk.HiddenInformation.fold_symm
#print axioms Obelisk.HiddenInformation.gibbs_pt
#print axioms Obelisk.HiddenInformation.gibbs_pt._simp_1_1
#print axioms Obelisk.HiddenInformation.gibbs_pt._simp_1_2
#print axioms Obelisk.HiddenInformation.gibbs_pt._simp_1_3
#print axioms Obelisk.HiddenInformation.gibbs_pt._simp_1_4
#print axioms Obelisk.HiddenInformation.gibbs_pt._simp_1_5
#print axioms Obelisk.HiddenInformation.gibbs_pt._simp_1_6
#print axioms Obelisk.HiddenInformation.gibbs_pt._simp_1_7
#print axioms Obelisk.HiddenInformation.gibbs_pt._simp_1_8
#print axioms Obelisk.HiddenInformation.gibbs_pt_strict
#print axioms Obelisk.HiddenInformation.grand_productPart
#print axioms Obelisk.HiddenInformation.grand_push_kron
#print axioms Obelisk.HiddenInformation.iproj_le
#print axioms Obelisk.HiddenInformation.kron
#print axioms Obelisk.HiddenInformation.kron.eq_1
#print axioms Obelisk.HiddenInformation.le_colTot
#print axioms Obelisk.HiddenInformation.le_grand
#print axioms Obelisk.HiddenInformation.le_rowTot
#print axioms Obelisk.HiddenInformation.log_prodPat
#print axioms Obelisk.HiddenInformation.maxent_outBack
#print axioms Obelisk.HiddenInformation.netFlow_u12
#print axioms Obelisk.HiddenInformation.plain_not_min
#print axioms Obelisk.HiddenInformation.pos_of_fold_pos
#print axioms Obelisk.HiddenInformation.productPart_nonneg
#print axioms Obelisk.HiddenInformation.productPart_pos_of
#print axioms Obelisk.HiddenInformation.productPart_push_kron
#print axioms Obelisk.HiddenInformation.projG_le
#print axioms Obelisk.HiddenInformation.proj_le_same_total
#print axioms Obelisk.HiddenInformation.push
#print axioms Obelisk.HiddenInformation.push.eq_1
#print axioms Obelisk.HiddenInformation.push2
#print axioms Obelisk.HiddenInformation.push2.eq_1
#print axioms Obelisk.HiddenInformation.push2_eq
#print axioms Obelisk.HiddenInformation.push_ac
#print axioms Obelisk.HiddenInformation.push_nonneg
#print axioms Obelisk.HiddenInformation.push_pos_of
#print axioms Obelisk.HiddenInformation.pythagoras
#print axioms Obelisk.HiddenInformation.pythagorasG
#print axioms Obelisk.HiddenInformation.records_step_creates
#print axioms Obelisk.HiddenInformation.relEnt
#print axioms Obelisk.HiddenInformation.relEnt.eq_1
#print axioms Obelisk.HiddenInformation.relEntG
#print axioms Obelisk.HiddenInformation.relEntG_outBack
#print axioms Obelisk.HiddenInformation.relEnt_eq_sub_log
#print axioms Obelisk.HiddenInformation.relEnt_eq_zero_iff
#print axioms Obelisk.HiddenInformation.relEnt_ge_sub
#print axioms Obelisk.HiddenInformation.relEnt_nonneg
#print axioms Obelisk.HiddenInformation.relEnt_nonneg_of_pos
#print axioms Obelisk.HiddenInformation.relEnt_outBack_eq_zero_iff
#print axioms Obelisk.HiddenInformation.relEnt_push_le
#print axioms Obelisk.HiddenInformation.relEnt_push_le._simp_1_1
#print axioms Obelisk.HiddenInformation.relEnt_push_le._simp_1_2
#print axioms Obelisk.HiddenInformation.relEnt_push_le._simp_1_3
#print axioms Obelisk.HiddenInformation.relEnt_push_le._simp_1_4
#print axioms Obelisk.HiddenInformation.relEnt_push_le._simp_1_5
#print axioms Obelisk.HiddenInformation.relEnt_push_le._simp_1_6
#print axioms Obelisk.HiddenInformation.relEnt_push_le._simp_1_7
#print axioms Obelisk.HiddenInformation.rowTot_nonneg
#print axioms Obelisk.HiddenInformation.rowTot_push_kron
#print axioms Obelisk.HiddenInformation.sharedInfo
#print axioms Obelisk.HiddenInformation.sharedInfo_antitone
#print axioms Obelisk.HiddenInformation.sharedInfo_eq_zero_iff
#print axioms Obelisk.HiddenInformation.sharedInfo_nonneg
#print axioms Obelisk.HiddenInformation.sharedInfo_of_grand_one
#print axioms Obelisk.HiddenInformation.sharedInfo_prod
#print axioms Obelisk.HiddenInformation.sharedInfo_push_le
#print axioms Obelisk.HiddenInformation.sharedInfo_sweeps_le
#print axioms Obelisk.HiddenInformation.sharedInfo_tick_le
#print axioms Obelisk.HiddenInformation.stepMat_nonneg
#print axioms Obelisk.HiddenInformation.stochastic_kron
#print axioms Obelisk.HiddenInformation.stochastic_kron._simp_1_2
#print axioms Obelisk.HiddenInformation.stochastic_of_conserving
#print axioms Obelisk.HiddenInformation.sum_push
#print axioms Obelisk.HiddenInformation.sum_sub_mul_split
#print axioms Obelisk.HiddenInformation.tick_eq_push2
#print axioms Obelisk.HiddenInformation.tick_symm
#print axioms Obelisk.HiddenInformation.total_outBack
#print axioms Obelisk.HiddenInformation.two_cell_instance
#print axioms Obelisk.HiddenInformation.two_cell_instance._simp_1_2
#print axioms Obelisk.HiddenInformation.u12
#print axioms Obelisk.HiddenInformation.u12._proof_1
#print axioms Obelisk.HiddenInformation.u12.eq_1
