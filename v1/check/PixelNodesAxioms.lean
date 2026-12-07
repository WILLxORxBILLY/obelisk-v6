import Obelisk.PixelNodes

-- Session 62d1a55c, 2026-11-11, no tracker issue (Will's rules for this line of work do not use
-- the tracker; the brief says so). Kernel axioms for the pixel-and-node coarse-graining encoding
-- (records/runs/20261111-pixel-nodes/). "Pixel" is the word Will is considering for cell
-- (dec-20261111-pixels-and-lattice-nodes, a statement, not a ruling); nothing is renamed. Every
-- definition in the module is an ADDED candidate encoding and adopts nothing. Every declaration
-- the module adds to the environment is listed, from an environment scan of the module (generated
-- equation lemmas, congruence lemmas and simp/proof auxiliaries included). Expected: only propext,
-- Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false

#print axioms Obelisk.PixelNodes.Agg
#print axioms Obelisk.PixelNodes.Agg.Local
#print axioms Obelisk.PixelNodes.HasNodeLaw
#print axioms Obelisk.PixelNodes.affResp
#print axioms Obelisk.PixelNodes.affResp.eq_1
#print axioms Obelisk.PixelNodes.affine_mean
#print axioms Obelisk.PixelNodes.affine_mean._simp_1_10
#print axioms Obelisk.PixelNodes.affine_mean._simp_1_11
#print axioms Obelisk.PixelNodes.affine_mean._simp_1_12
#print axioms Obelisk.PixelNodes.affine_mean._simp_1_5
#print axioms Obelisk.PixelNodes.affine_mean._simp_1_6
#print axioms Obelisk.PixelNodes.affine_mean._simp_1_7
#print axioms Obelisk.PixelNodes.affine_mean._simp_1_8
#print axioms Obelisk.PixelNodes.affine_mean._simp_1_9
#print axioms Obelisk.PixelNodes.affine_sum
#print axioms Obelisk.PixelNodes.aggMajority
#print axioms Obelisk.PixelNodes.aggMajority.eq_1
#print axioms Obelisk.PixelNodes.aggMajority_local
#print axioms Obelisk.PixelNodes.aggMax
#print axioms Obelisk.PixelNodes.aggMax.eq_1
#print axioms Obelisk.PixelNodes.aggMax_local
#print axioms Obelisk.PixelNodes.aggMax_two
#print axioms Obelisk.PixelNodes.aggMean
#print axioms Obelisk.PixelNodes.aggMean.eq_1
#print axioms Obelisk.PixelNodes.aggMean_local
#print axioms Obelisk.PixelNodes.aggSum
#print axioms Obelisk.PixelNodes.aggSum.eq_1
#print axioms Obelisk.PixelNodes.aggSum_local
#print axioms Obelisk.PixelNodes.aggThreshold
#print axioms Obelisk.PixelNodes.aggThreshold.eq_1
#print axioms Obelisk.PixelNodes.aggThreshold_local
#print axioms Obelisk.PixelNodes.block
#print axioms Obelisk.PixelNodes.block.congr_simp
#print axioms Obelisk.PixelNodes.block.eq_1
#print axioms Obelisk.PixelNodes.block_const
#print axioms Obelisk.PixelNodes.block_id
#print axioms Obelisk.PixelNodes.cone_response_mean_commutes
#print axioms Obelisk.PixelNodes.cone_response_sum_commutes
#print axioms Obelisk.PixelNodes.countTrue
#print axioms Obelisk.PixelNodes.countTrue.eq_1
#print axioms Obelisk.PixelNodes.countTrue_congr
#print axioms Obelisk.PixelNodes.countTrue_two
#print axioms Obelisk.PixelNodes.finite_node_range
#print axioms Obelisk.PixelNodes.finite_nodes_of_surjective
#print axioms Obelisk.PixelNodes.finite_nodes_setoid
#print axioms Obelisk.PixelNodes.heterogeneous_sum_no_node_law
#print axioms Obelisk.PixelNodes.kick
#print axioms Obelisk.PixelNodes.kick._proof_1
#print axioms Obelisk.PixelNodes.kick.eq_1
#print axioms Obelisk.PixelNodes.linResp
#print axioms Obelisk.PixelNodes.linResp.eq_1
#print axioms Obelisk.PixelNodes.majority_no_node_law
#print axioms Obelisk.PixelNodes.max_no_node_law
#print axioms Obelisk.PixelNodes.mean_commutes
#print axioms Obelisk.PixelNodes.mean_commutes._simp_1_4
#print axioms Obelisk.PixelNodes.mean_hasNodeLaw
#print axioms Obelisk.PixelNodes.mean_summed_field
#print axioms Obelisk.PixelNodes.mean_summed_field._simp_1_5
#print axioms Obelisk.PixelNodes.mem_block
#print axioms Obelisk.PixelNodes.nodeState
#print axioms Obelisk.PixelNodes.nodeState.eq_1
#print axioms Obelisk.PixelNodes.nodeState_majority_id
#print axioms Obelisk.PixelNodes.nodeState_max_id
#print axioms Obelisk.PixelNodes.nodeState_mean_id
#print axioms Obelisk.PixelNodes.nodeState_sum_id
#print axioms Obelisk.PixelNodes.nodeState_threshold_id
#print axioms Obelisk.PixelNodes.node_change_needs_pixel_change
#print axioms Obelisk.PixelNodes.node_excited_without_updating
#print axioms Obelisk.PixelNodes.node_flips_bounded
#print axioms Obelisk.PixelNodes.node_lasting_change_needs_pixel
#print axioms Obelisk.PixelNodes.nonlinear_sum_no_node_law
#print axioms Obelisk.PixelNodes.not_hasNodeLaw_of_split
#print axioms Obelisk.PixelNodes.openRun
#print axioms Obelisk.PixelNodes.openRun.eq_1
#print axioms Obelisk.PixelNodes.openRun_fast_abs
#print axioms Obelisk.PixelNodes.openRun_fast_succ
#print axioms Obelisk.PixelNodes.opposite
#print axioms Obelisk.PixelNodes.opposite.eq_1
#print axioms Obelisk.PixelNodes.run2
#print axioms Obelisk.PixelNodes.run2.eq_1
#print axioms Obelisk.PixelNodes.run2_follows
#print axioms Obelisk.PixelNodes.sum_commutes
#print axioms Obelisk.PixelNodes.sum_hasNodeLaw
#print axioms Obelisk.PixelNodes.sum_hides_excitation
#print axioms Obelisk.PixelNodes.sum_hides_excitation._proof_1_4
#print axioms Obelisk.PixelNodes.switchOn
#print axioms Obelisk.PixelNodes.switchOn.eq_1
#print axioms Obelisk.PixelNodes.thrResp
#print axioms Obelisk.PixelNodes.thrResp.eq_1
#print axioms Obelisk.PixelNodes.threshold_no_node_law
#print axioms Obelisk.PixelNodes.trivial_follows_iff
