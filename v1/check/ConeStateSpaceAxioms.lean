import Obelisk.ConeStateSpace

-- Agent-written (Claude Code subagent alpha-trion for the worker session on branch
-- claude/cone-state-space-af3d66, 2026-11-12 local date; run folder dated 2026-11-13 UTC),
-- tracker #203 (records/runs/20261113-cone-state-space/GATE1-A-NOTES.md). Kernel axioms for the
-- three-outcome tables and the solid cone: the block inequality; real positive semidefinite 3x3
-- tables of trace one (the module's IsState) landing in the cone and filling it, with the surface,
-- the apex and the forgotten entries; self-duality of the round cone exactly at slope one, and the
-- weighted pairing; the is/isn't block and the smallest eigenvalue as minus half the departure.
-- Every definition in the module is an ADDED candidate encoding and adopts nothing. Every
-- declaration the module adds to the environment is listed, from an environment scan of the module
-- compiled standalone from source (the module has no built .olean yet; the same scan applied to
-- TheWall.lean reproduces the 298 names of check/TheWallAxioms.lean exactly); proof auxiliaries
-- and equation lemmas included; 79 declarations named here; no private auxiliaries.
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false

#print axioms Obelisk.ConeStateSpace.IsState
#print axioms Obelisk.ConeStateSpace.K
#print axioms Obelisk.ConeStateSpace.K.eq_1
#print axioms Obelisk.ConeStateSpace.K_inj
#print axioms Obelisk.ConeStateSpace.K_one_eq_rays
#print axioms Obelisk.ConeStateSpace.apex_fibre
#print axioms Obelisk.ConeStateSpace.blockM
#print axioms Obelisk.ConeStateSpace.blockM.eq_1
#print axioms Obelisk.ConeStateSpace.blockM_quad
#print axioms Obelisk.ConeStateSpace.blockM_smallest_eigen
#print axioms Obelisk.ConeStateSpace.blockQ
#print axioms Obelisk.ConeStateSpace.blockQ.eq_1
#print axioms Obelisk.ConeStateSpace.blockQ_attained
#print axioms Obelisk.ConeStateSpace.blockQ_attained._simp_1_1
#print axioms Obelisk.ConeStateSpace.blockQ_attained._simp_1_2
#print axioms Obelisk.ConeStateSpace.blockQ_attained._simp_1_3
#print axioms Obelisk.ConeStateSpace.blockQ_attained._simp_1_4
#print axioms Obelisk.ConeStateSpace.blockQ_attained._simp_1_5
#print axioms Obelisk.ConeStateSpace.blockQ_attained._simp_1_6
#print axioms Obelisk.ConeStateSpace.blockQ_attained._simp_1_7
#print axioms Obelisk.ConeStateSpace.blockQ_ge
#print axioms Obelisk.ConeStateSpace.blockQ_ge_hom
#print axioms Obelisk.ConeStateSpace.blockQ_isLeast
#print axioms Obelisk.ConeStateSpace.blockQ_smul
#print axioms Obelisk.ConeStateSpace.blockState
#print axioms Obelisk.ConeStateSpace.blockState._proof_1
#print axioms Obelisk.ConeStateSpace.blockState.eq_1
#print axioms Obelisk.ConeStateSpace.blockState_isState
#print axioms Obelisk.ConeStateSpace.block_eq_iff
#print axioms Obelisk.ConeStateSpace.block_identity
#print axioms Obelisk.ConeStateSpace.block_ineq
#print axioms Obelisk.ConeStateSpace.block_of_psd
#print axioms Obelisk.ConeStateSpace.block_psd_iff
#print axioms Obelisk.ConeStateSpace.cone_eq_K_one
#print axioms Obelisk.ConeStateSpace.diag_slice
#print axioms Obelisk.ConeStateSpace.disc_of_forall
#print axioms Obelisk.ConeStateSpace.dual
#print axioms Obelisk.ConeStateSpace.dual.eq_1
#print axioms Obelisk.ConeStateSpace.dualW
#print axioms Obelisk.ConeStateSpace.dualW.eq_1
#print axioms Obelisk.ConeStateSpace.dualW_K
#print axioms Obelisk.ConeStateSpace.dualW_K._simp_1_1
#print axioms Obelisk.ConeStateSpace.dualW_K._simp_1_2
#print axioms Obelisk.ConeStateSpace.dualW_K._simp_1_3
#print axioms Obelisk.ConeStateSpace.dualW_K._simp_1_4
#print axioms Obelisk.ConeStateSpace.dualW_K._simp_1_5
#print axioms Obelisk.ConeStateSpace.dualW_K._simp_1_6
#print axioms Obelisk.ConeStateSpace.dualW_K._simp_1_7
#print axioms Obelisk.ConeStateSpace.dual_K
#print axioms Obelisk.ConeStateSpace.dual_K_eq_self_iff
#print axioms Obelisk.ConeStateSpace.dual_K_one
#print axioms Obelisk.ConeStateSpace.dual_eq_dualW_one
#print axioms Obelisk.ConeStateSpace.form_nonneg
#print axioms Obelisk.ConeStateSpace.halfCoherent
#print axioms Obelisk.ConeStateSpace.halfCoherent.eq_1
#print axioms Obelisk.ConeStateSpace.halfHalf
#print axioms Obelisk.ConeStateSpace.halfHalf.eq_1
#print axioms Obelisk.ConeStateSpace.image_states
#print axioms Obelisk.ConeStateSpace.mem_cone_iff_block_nonneg
#print axioms Obelisk.ConeStateSpace.mixed_on_surface
#print axioms Obelisk.ConeStateSpace.norm_plane
#print axioms Obelisk.ConeStateSpace.norm_vec2
#print axioms Obelisk.ConeStateSpace.on_surface_iff
#print axioms Obelisk.ConeStateSpace.pairs_of_psd
#print axioms Obelisk.ConeStateSpace.place_isLeast
#print axioms Obelisk.ConeStateSpace.pure
#print axioms Obelisk.ConeStateSpace.pure.eq_1
#print axioms Obelisk.ConeStateSpace.pure_isState
#print axioms Obelisk.ConeStateSpace.pure_on_surface
#print axioms Obelisk.ConeStateSpace.quad_nonneg
#print axioms Obelisk.ConeStateSpace.state_block
#print axioms Obelisk.ConeStateSpace.state_mem_cone
#print axioms Obelisk.ConeStateSpace.symm01
#print axioms Obelisk.ConeStateSpace.toPt
#print axioms Obelisk.ConeStateSpace.toPt._proof_1
#print axioms Obelisk.ConeStateSpace.toPt._proof_2
#print axioms Obelisk.ConeStateSpace.toPt.eq_1
#print axioms Obelisk.ConeStateSpace.toPt_blockState
#print axioms Obelisk.ConeStateSpace.toPt_not_injective
