import Obelisk.LitPatchRests

-- Agent-written (Claude Code subagent alpha-trion for the head session b7231f99, 2026-11-13),
-- tracker #208 (records/runs/20261113-lit-patch-rests/RESULTS.md). Kernel axioms for the lit
-- patch: the family's surface map is order-preserving; with loss 120/7, gain 480/11 and
-- sc n kappa = 1, the low corner (9 on the lit cells, 0 off them) is pushed up for any set of
-- lit cells, the high corner (93/10 on them, 1/100 off them) is pushed down when at most one cell
-- in 88 is lit, so the box between them is sent into itself; with at least one lit cell and at
-- most one in 88, the whole cone has a resting state between the sendings built from the two
-- corners, built from its own patch numbers, which solve the surface equation and lie between
-- the corners, and the resting state is not level (also at sc = 1/n, uptake 1). Every definition
-- in the module is an ADDED candidate encoding and adopts nothing. Every declaration the module
-- adds to the environment is listed, from an environment scan of the module (proof auxiliaries
-- and equation lemmas included; 30 declarations).
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false
#print axioms Obelisk.LitPatchRests.box_into_box
#print axioms Obelisk.LitPatchRests.high_corner_down
#print axioms Obelisk.LitPatchRests.kEff_inv
#print axioms Obelisk.LitPatchRests.liftB_mono
#print axioms Obelisk.LitPatchRests.lit_patch_rests
#print axioms Obelisk.LitPatchRests.lit_patch_rests._proof_1_1
#print axioms Obelisk.LitPatchRests.lit_patch_rests_of_kEff
#print axioms Obelisk.LitPatchRests.lit_patch_rests_of_kEff._proof_1_1
#print axioms Obelisk.LitPatchRests.lit_patch_rests_of_kEff._proof_1_2
#print axioms Obelisk.LitPatchRests.lit_patch_rests_of_kEff._proof_1_3
#print axioms Obelisk.LitPatchRests.low_corner_up
#print axioms Obelisk.LitPatchRests.low_corner_up._simp_1_1
#print axioms Obelisk.LitPatchRests.low_corner_up._simp_1_2
#print axioms Obelisk.LitPatchRests.low_corner_up._simp_1_3
#print axioms Obelisk.LitPatchRests.low_corner_up._simp_1_4
#print axioms Obelisk.LitPatchRests.low_corner_up._simp_1_5
#print axioms Obelisk.LitPatchRests.low_corner_up._simp_1_6
#print axioms Obelisk.LitPatchRests.low_corner_up._simp_1_7
#print axioms Obelisk.LitPatchRests.low_le_high
#print axioms Obelisk.LitPatchRests.mean_le_of_sparse
#print axioms Obelisk.LitPatchRests.num_high_dark
#print axioms Obelisk.LitPatchRests.num_high_lit
#print axioms Obelisk.LitPatchRests.num_low
#print axioms Obelisk.LitPatchRests.sum_twoLevel
#print axioms Obelisk.LitPatchRests.surf_mono
#print axioms Obelisk.LitPatchRests.surf_nonneg
#print axioms Obelisk.LitPatchRests.twoLevel
#print axioms Obelisk.LitPatchRests.twoLevel.eq_1
#print axioms Obelisk.LitPatchRests.twoLevel_of_mem
#print axioms Obelisk.LitPatchRests.twoLevel_of_not_mem
