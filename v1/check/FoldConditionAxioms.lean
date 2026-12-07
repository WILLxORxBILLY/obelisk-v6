import Obelisk.FoldCondition

-- Agent-written (Claude Code subagent alpha-trion for the worker session on branch
-- claude/cone-state-space-af3d66, 2026-11-12 local date; run folder dated 2026-11-13 UTC),
-- tracker #203 (records/runs/20261113-cone-state-space/GATE1-A-NOTES.md, addendum; the module's
-- own notes are GATE1-B-NOTES.md). Kernel axioms for the four 45° conditions in one metric, one
-- vertical slice, and the fold condition exactly (Gate 1, part B). Every definition in the module
-- is an ADDED candidate encoding and adopts nothing. Every declaration the module adds to the
-- environment is listed, from an environment scan of the module compiled standalone from source
-- (the module has no built .olean yet; the same scan applied to TheWall.lean reproduces the 298
-- names of check/TheWallAxioms.lean exactly); proof auxiliaries and equation lemmas included;
-- 116 declarations named here; no private auxiliaries.
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false

#print axioms Obelisk.FoldCondition.Kslice
#print axioms Obelisk.FoldCondition.Kslice_inj
#print axioms Obelisk.FoldCondition.Q
#print axioms Obelisk.FoldCondition.Q.eq_1
#print axioms Obelisk.FoldCondition.TangentAt
#print axioms Obelisk.FoldCondition.acrossLen
#print axioms Obelisk.FoldCondition.acrossLen.eq_1
#print axioms Obelisk.FoldCondition.arms_all_iff
#print axioms Obelisk.FoldCondition.arms_equal_iff
#print axioms Obelisk.FoldCondition.arms_equal_iff._simp_1_1
#print axioms Obelisk.FoldCondition.arms_equal_iff._simp_1_2
#print axioms Obelisk.FoldCondition.arms_equal_iff._simp_1_3
#print axioms Obelisk.FoldCondition.arms_equal_iff._simp_1_4
#print axioms Obelisk.FoldCondition.arms_equal_iff._simp_1_5
#print axioms Obelisk.FoldCondition.arms_equal_iff._simp_1_6
#print axioms Obelisk.FoldCondition.arms_equal_iff._simp_1_7
#print axioms Obelisk.FoldCondition.colTot_affine
#print axioms Obelisk.FoldCondition.downLen
#print axioms Obelisk.FoldCondition.downLen.eq_1
#print axioms Obelisk.FoldCondition.dualSlice
#print axioms Obelisk.FoldCondition.dualSlice_K
#print axioms Obelisk.FoldCondition.dualSlice_K._simp_1_1
#print axioms Obelisk.FoldCondition.dualSlice_K._simp_1_2
#print axioms Obelisk.FoldCondition.dualSlice_K._simp_1_3
#print axioms Obelisk.FoldCondition.dualSlice_K._simp_1_4
#print axioms Obelisk.FoldCondition.dualSlice_K._simp_1_5
#print axioms Obelisk.FoldCondition.dualSlice_K._simp_1_6
#print axioms Obelisk.FoldCondition.dualSlice_K._simp_1_7
#print axioms Obelisk.FoldCondition.flux
#print axioms Obelisk.FoldCondition.flux.eq_1
#print axioms Obelisk.FoldCondition.fold_foldedProd
#print axioms Obelisk.FoldCondition.fold_symm'
#print axioms Obelisk.FoldCondition.foldedProd
#print axioms Obelisk.FoldCondition.foldedProd._proof_1
#print axioms Obelisk.FoldCondition.foldedProd.eq_1
#print axioms Obelisk.FoldCondition.foldedProd_div
#print axioms Obelisk.FoldCondition.four_conditions
#print axioms Obelisk.FoldCondition.four_conditions_one
#print axioms Obelisk.FoldCondition.grand_affine
#print axioms Obelisk.FoldCondition.grand_fold
#print axioms Obelisk.FoldCondition.grand_fold._simp_1_1
#print axioms Obelisk.FoldCondition.grand_fold._simp_1_2
#print axioms Obelisk.FoldCondition.grand_vel
#print axioms Obelisk.FoldCondition.hasDerivAt_sharedInfo_prod
#print axioms Obelisk.FoldCondition.hasDerivAt_sharedInfo_prod._simp_1_3
#print axioms Obelisk.FoldCondition.hasDerivAt_sharedInfo_prod._simp_1_4
#print axioms Obelisk.FoldCondition.hasDerivAt_sharedInfo_prod._simp_1_5
#print axioms Obelisk.FoldCondition.hasDerivAt_sharedInfo_prod._simp_1_6
#print axioms Obelisk.FoldCondition.hasDerivAt_sharedInfo_prod._simp_1_7
#print axioms Obelisk.FoldCondition.hasDerivAt_sharedInfo_prod._simp_1_8
#print axioms Obelisk.FoldCondition.hasDerivAt_sharedInfo_prod._simp_1_9
#print axioms Obelisk.FoldCondition.hasDerivAt_sharedInfo_step
#print axioms Obelisk.FoldCondition.hasDerivAt_term
#print axioms Obelisk.FoldCondition.isotropic_tangent_iff
#print axioms Obelisk.FoldCondition.kappa
#print axioms Obelisk.FoldCondition.kappa.eq_1
#print axioms Obelisk.FoldCondition.kappa_all_zero_iff
#print axioms Obelisk.FoldCondition.kappa_eq_zero_iff_tangent
#print axioms Obelisk.FoldCondition.kappa_eq_zero_iff_tangent._simp_1_2
#print axioms Obelisk.FoldCondition.kappa_eq_zero_iff_tangent._simp_1_4
#print axioms Obelisk.FoldCondition.kappa_isotropic_zero_iff
#print axioms Obelisk.FoldCondition.kappa_nonneg
#print axioms Obelisk.FoldCondition.kappa_vel_eq_zero_iff_flux
#print axioms Obelisk.FoldCondition.lineRate
#print axioms Obelisk.FoldCondition.lineRate.eq_1
#print axioms Obelisk.FoldCondition.lineRate_A
#print axioms Obelisk.FoldCondition.lineRate_D
#print axioms Obelisk.FoldCondition.lineRate_eq_netFlow
#print axioms Obelisk.FoldCondition.lineRate_eq_netFlow._proof_1_2
#print axioms Obelisk.FoldCondition.lineRate_eq_netFlow._proof_1_3
#print axioms Obelisk.FoldCondition.mirror
#print axioms Obelisk.FoldCondition.mirror.eq_1
#print axioms Obelisk.FoldCondition.mirror_iff
#print axioms Obelisk.FoldCondition.mirror_mirror
#print axioms Obelisk.FoldCondition.mirror_mirror._simp_1_2
#print axioms Obelisk.FoldCondition.mirror_mirror._simp_1_3
#print axioms Obelisk.FoldCondition.mirror_mirror._simp_1_4
#print axioms Obelisk.FoldCondition.mirror_mirror._simp_1_5
#print axioms Obelisk.FoldCondition.mirror_mirror._simp_1_6
#print axioms Obelisk.FoldCondition.mirror_mirror._simp_1_7
#print axioms Obelisk.FoldCondition.mirror_mirror._simp_1_8
#print axioms Obelisk.FoldCondition.mirror_outside
#print axioms Obelisk.FoldCondition.mirror_surface
#print axioms Obelisk.FoldCondition.mixRate
#print axioms Obelisk.FoldCondition.mixRate.eq_1
#print axioms Obelisk.FoldCondition.rateRatio
#print axioms Obelisk.FoldCondition.rateRatio.eq_1
#print axioms Obelisk.FoldCondition.rateRatio_eq
#print axioms Obelisk.FoldCondition.rateRatio_eq_one_iff
#print axioms Obelisk.FoldCondition.relEnt
#print axioms Obelisk.FoldCondition.relEnt.eq_1
#print axioms Obelisk.FoldCondition.rowTot_affine
#print axioms Obelisk.FoldCondition.rowTot_normalised
#print axioms Obelisk.FoldCondition.selfDual_iff
#print axioms Obelisk.FoldCondition.sharedInfo
#print axioms Obelisk.FoldCondition.sharedInfo.eq_1
#print axioms Obelisk.FoldCondition.sq_eq_iff_eq_sqrt
#print axioms Obelisk.FoldCondition.sum_lineRate
#print axioms Obelisk.FoldCondition.sum_prod_mul
#print axioms Obelisk.FoldCondition.tangent_all_iff
#print axioms Obelisk.FoldCondition.tangent_all_iff._proof_1_1
#print axioms Obelisk.FoldCondition.tangent_iff_flux
#print axioms Obelisk.FoldCondition.tangent_iff_flux._proof_1_1
#print axioms Obelisk.FoldCondition.tangent_iff_flux._proof_1_3
#print axioms Obelisk.FoldCondition.tangent_iff_flux._simp_1_2
#print axioms Obelisk.FoldCondition.tangent_one_profile
#print axioms Obelisk.FoldCondition.totU
#print axioms Obelisk.FoldCondition.totU.eq_1
#print axioms Obelisk.FoldCondition.totU_nonneg
#print axioms Obelisk.FoldCondition.totU_pos
#print axioms Obelisk.FoldCondition.vel
#print axioms Obelisk.FoldCondition.vel_diag
#print axioms Obelisk.FoldCondition.vel_eq
#print axioms Obelisk.FoldCondition.vel_off
#print axioms Obelisk.FoldCondition.vel_one_profile
#print axioms Obelisk.FoldCondition.vel_symm
