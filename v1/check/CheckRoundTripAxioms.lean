import Obelisk.CheckRoundTrip

-- Agent-written (Claude Code session e13cf057, 2026-11-12), tracker #171
-- (records/runs/20261112-theorist-check-intake/RESULTS.md). Kernel axioms for the research
-- session's theorist check of the structure of the round trip (sharpens C-044, C-041), tracker #163,
-- taken into the proof tree unchanged. Every definition in the module is an ADDED candidate
-- encoding and adopts nothing. Listed: every declaration the module adds to the environment,
-- from an environment scan of the built module (96 of 98; left out are 2 private
-- auxiliaries generated for pattern matches or notation and 0 code-generation auxiliaries,
-- which are not statements of the module).
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false

#print axioms Obelisk.SurfaceLoop.quad.eq_1
#print axioms Obelisk.TheoristCheck.T2.Bmat
#print axioms Obelisk.TheoristCheck.T2.Bmat.eq_1
#print axioms Obelisk.TheoristCheck.T2.Bt_mulVec_eq_zero_iff
#print axioms Obelisk.TheoristCheck.T2.K2
#print axioms Obelisk.TheoristCheck.T2.K2.eq_1
#print axioms Obelisk.TheoristCheck.T2.K2_own
#print axioms Obelisk.TheoristCheck.T2.K2_uncoupled
#print axioms Obelisk.TheoristCheck.T2.Mρ
#print axioms Obelisk.TheoristCheck.T2.Mρ.eq_1
#print axioms Obelisk.TheoristCheck.T2.Mρ_eigenvalues_mono
#print axioms Obelisk.TheoristCheck.T2.Mρ_eigenvalues_nonneg
#print axioms Obelisk.TheoristCheck.T2.Mρ_eq_B_Bt
#print axioms Obelisk.TheoristCheck.T2.Mρ_inner
#print axioms Obelisk.TheoristCheck.T2.Mρ_isHermitian
#print axioms Obelisk.TheoristCheck.T2.Mρ_isSymmetric
#print axioms Obelisk.TheoristCheck.T2.Mρ_rank_le
#print axioms Obelisk.TheoristCheck.T2.OwnDirection
#print axioms Obelisk.TheoristCheck.T2.SingleRay
#print axioms Obelisk.TheoristCheck.T2.answer_local_gain
#print axioms Obelisk.TheoristCheck.T2.answer_local_gain._simp_1_1
#print axioms Obelisk.TheoristCheck.T2.answer_local_gain._simp_1_2
#print axioms Obelisk.TheoristCheck.T2.answer_local_gain._simp_1_3
#print axioms Obelisk.TheoristCheck.T2.answer_local_gain._simp_1_4
#print axioms Obelisk.TheoristCheck.T2.answer_local_gain._simp_1_5
#print axioms Obelisk.TheoristCheck.T2.answer_local_gain._simp_1_6
#print axioms Obelisk.TheoristCheck.T2.answer_local_gain._simp_1_7
#print axioms Obelisk.TheoristCheck.T2.block_unchanged
#print axioms Obelisk.TheoristCheck.T2.card_le_add_card_ge
#print axioms Obelisk.TheoristCheck.T2.card_le_add_card_ge._simp_1_1
#print axioms Obelisk.TheoristCheck.T2.card_le_add_card_ge._simp_1_2
#print axioms Obelisk.TheoristCheck.T2.card_le_add_card_ge._simp_1_3
#print axioms Obelisk.TheoristCheck.T2.card_le_add_card_ge._simp_1_4
#print axioms Obelisk.TheoristCheck.T2.cast_cross_zero
#print axioms Obelisk.TheoristCheck.T2.coord_zero_of_mem
#print axioms Obelisk.TheoristCheck.T2.coord_zero_of_mem._simp_1_2
#print axioms Obelisk.TheoristCheck.T2.coord_zero_of_mem._simp_1_3
#print axioms Obelisk.TheoristCheck.T2.cube_le_one
#print axioms Obelisk.TheoristCheck.T2.deriv_nonpos_of_right
#print axioms Obelisk.TheoristCheck.T2.eigen_block
#print axioms Obelisk.TheoristCheck.T2.eigenvalues_mono
#print axioms Obelisk.TheoristCheck.T2.eigenvalues_mono._proof_1_1
#print axioms Obelisk.TheoristCheck.T2.eigenvalues_nonneg
#print axioms Obelisk.TheoristCheck.T2.eigvec_transfer
#print axioms Obelisk.TheoristCheck.T2.finrank_spanOf
#print axioms Obelisk.TheoristCheck.T2.fitted_drive_nonneg
#print axioms Obelisk.TheoristCheck.T2.g8
#print axioms Obelisk.TheoristCheck.T2.g8._proof_1
#print axioms Obelisk.TheoristCheck.T2.g8._proof_2
#print axioms Obelisk.TheoristCheck.T2.g8._proof_3
#print axioms Obelisk.TheoristCheck.T2.g8.eq_1
#print axioms Obelisk.TheoristCheck.T2.g8_counterexample
#print axioms Obelisk.TheoristCheck.T2.g8_hasDerivAt
#print axioms Obelisk.TheoristCheck.T2.g8_le
#print axioms Obelisk.TheoristCheck.T2.g8_nonneg
#print axioms Obelisk.TheoristCheck.T2.g8_phi_large
#print axioms Obelisk.TheoristCheck.T2.g8_phi_small
#print axioms Obelisk.TheoristCheck.T2.g8_phi_small._simp_1_1
#print axioms Obelisk.TheoristCheck.T2.g8_phi_small._simp_1_2
#print axioms Obelisk.TheoristCheck.T2.g8_phi_small._simp_1_3
#print axioms Obelisk.TheoristCheck.T2.g8_phi_small._simp_1_4
#print axioms Obelisk.TheoristCheck.T2.g8_phi_small._simp_1_5
#print axioms Obelisk.TheoristCheck.T2.g8_phi_small._simp_1_6
#print axioms Obelisk.TheoristCheck.T2.g8_phi_small._simp_1_7
#print axioms Obelisk.TheoristCheck.T2.g8_response
#print axioms Obelisk.TheoristCheck.T2.lit_local_gain_le
#print axioms Obelisk.TheoristCheck.T2.loopM_K2
#print axioms Obelisk.TheoristCheck.T2.loopM_apply_eq
#print axioms Obelisk.TheoristCheck.T2.loopM_apply_restrict
#print axioms Obelisk.TheoristCheck.T2.loopM_cross_zero
#print axioms Obelisk.TheoristCheck.T2.loopM_eigen_nonneg
#print axioms Obelisk.TheoristCheck.T2.loopM_kills_iff
#print axioms Obelisk.TheoristCheck.T2.loopM_trace_mono
#print axioms Obelisk.TheoristCheck.T2.loopMapP
#print axioms Obelisk.TheoristCheck.T2.loopMapP.eq_1
#print axioms Obelisk.TheoristCheck.T2.norm_expand
#print axioms Obelisk.TheoristCheck.T2.ownDirection_of_sectors
#print axioms Obelisk.TheoristCheck.T2.patch_side_entry
#print axioms Obelisk.TheoristCheck.T2.place_patch_charpoly
#print axioms Obelisk.TheoristCheck.T2.place_patch_multiplicity
#print axioms Obelisk.TheoristCheck.T2.poly_mono
#print axioms Obelisk.TheoristCheck.T2.rank_through_channels
#print axioms Obelisk.TheoristCheck.T2.rayleigh_blocks
#print axioms Obelisk.TheoristCheck.T2.respects_iff_own
#print axioms Obelisk.TheoristCheck.T2.respects_of_reciprocal
#print axioms Obelisk.TheoristCheck.T2.restrictDir
#print axioms Obelisk.TheoristCheck.T2.restrictDir.congr_simp
#print axioms Obelisk.TheoristCheck.T2.restrictDir.eq_1
#print axioms Obelisk.TheoristCheck.T2.rq_expand
#print axioms Obelisk.TheoristCheck.T2.shared_drive_comonotone
#print axioms Obelisk.TheoristCheck.T2.shared_drive_equal
#print axioms Obelisk.TheoristCheck.T2.shared_drive_exists
#print axioms Obelisk.TheoristCheck.T2.slope_le_secant
#print axioms Obelisk.TheoristCheck.T2.spanOf
#print axioms Obelisk.TheoristCheck.T2.spanOf.eq_1
#print axioms Obelisk.TheoristCheck.T2.strip_ne_zero
