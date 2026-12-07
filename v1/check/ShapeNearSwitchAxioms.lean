import Obelisk.ShapeNearSwitch

-- Agent-written (Claude Code subagent alpha-trion for the session e13cf057, 2026-11-12),
-- tracker #177 (records/runs/20261112-shape-near-switch/RESULTS.md). Kernel axioms for the lit
-- state's shape near the switch: a gap below the largest value for a connected round trip that
-- is symmetric against positive place weights, the lit state's part off the leading pattern
-- bounded in proportion to the distance past the switch (first- and second-order bend), the
-- cone's gap and shape in both counts, the off-A share round the axis close to the leading
-- pattern's, and the cone's gap (flat slice: exactly a quarter of the share at an even split;
-- at most the largest diagonal entry at any split). Every definition in the module is an ADDED
-- candidate encoding and adopts nothing. Every declaration the module adds to the environment is
-- listed, from an environment scan of the module (proof auxiliaries and equation lemmas
-- included; one equation lemma, `Obelisk.ConeSwitch.coneK.eq_1`, is generated in this module for
-- a definition of `ConeSwitch`; code-generation auxiliaries such as `_redArg` and `_boxed` are not
-- kernel declarations and are left out; the scan found none). Expected: only propext,
-- Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false

#print axioms Obelisk.ConeSwitch.coneK.eq_1
#print axioms Obelisk.ShapeNearSwitch.arrA_lin
#print axioms Obelisk.ShapeNearSwitch.arrA_pat
#print axioms Obelisk.ShapeNearSwitch.axis_gap
#print axioms Obelisk.ShapeNearSwitch.axis_lead_share
#print axioms Obelisk.ShapeNearSwitch.axis_shape
#print axioms Obelisk.ShapeNearSwitch.axis_share_near
#print axioms Obelisk.ShapeNearSwitch.axis_symm
#print axioms Obelisk.ShapeNearSwitch.axis_wip_arr
#print axioms Obelisk.ShapeNearSwitch.coef
#print axioms Obelisk.ShapeNearSwitch.conePsi
#print axioms Obelisk.ShapeNearSwitch.cone_gap
#print axioms Obelisk.ShapeNearSwitch.cone_place_gap
#print axioms Obelisk.ShapeNearSwitch.cone_place_gap._simp_1_1
#print axioms Obelisk.ShapeNearSwitch.cone_place_gap._simp_1_2
#print axioms Obelisk.ShapeNearSwitch.cone_place_gap._simp_1_3
#print axioms Obelisk.ShapeNearSwitch.cone_place_gap._simp_1_4
#print axioms Obelisk.ShapeNearSwitch.cone_place_gap._simp_1_5
#print axioms Obelisk.ShapeNearSwitch.cone_place_gap._simp_1_6
#print axioms Obelisk.ShapeNearSwitch.cone_place_gap._simp_1_7
#print axioms Obelisk.ShapeNearSwitch.cone_shape
#print axioms Obelisk.ShapeNearSwitch.cone_symm
#print axioms Obelisk.ShapeNearSwitch.eig_nonneg_pos
#print axioms Obelisk.ShapeNearSwitch.eigen_of_attain
#print axioms Obelisk.ShapeNearSwitch.flat_surface_second
#print axioms Obelisk.ShapeNearSwitch.gap_exists
#print axioms Obelisk.ShapeNearSwitch.gap_le_of_eigen
#print axioms Obelisk.ShapeNearSwitch.gap_le_of_eigen._simp_1_3
#print axioms Obelisk.ShapeNearSwitch.gap_le_of_eigen._simp_1_4
#print axioms Obelisk.ShapeNearSwitch.gap_le_of_eigen._simp_1_5
#print axioms Obelisk.ShapeNearSwitch.gap_le_of_eigen._simp_1_6
#print axioms Obelisk.ShapeNearSwitch.gap_le_of_eigen._simp_1_7
#print axioms Obelisk.ShapeNearSwitch.gap_le_of_eigen._simp_1_8
#print axioms Obelisk.ShapeNearSwitch.gap_le_of_eigen._simp_1_9
#print axioms Obelisk.ShapeNearSwitch.gram_quad
#print axioms Obelisk.ShapeNearSwitch.half_gap_attained
#print axioms Obelisk.ShapeNearSwitch.half_gap_attained._proof_1_1
#print axioms Obelisk.ShapeNearSwitch.half_gap_attained._proof_1_2
#print axioms Obelisk.ShapeNearSwitch.half_gap_attained._simp_1_3
#print axioms Obelisk.ShapeNearSwitch.half_gap_attained._simp_1_4
#print axioms Obelisk.ShapeNearSwitch.half_place_gap
#print axioms Obelisk.ShapeNearSwitch.half_place_gap._simp_1_1
#print axioms Obelisk.ShapeNearSwitch.half_place_gap._simp_1_2
#print axioms Obelisk.ShapeNearSwitch.half_place_gap._simp_1_3
#print axioms Obelisk.ShapeNearSwitch.half_place_gap._simp_1_4
#print axioms Obelisk.ShapeNearSwitch.half_place_gap._simp_1_5
#print axioms Obelisk.ShapeNearSwitch.half_place_gap._simp_1_6
#print axioms Obelisk.ShapeNearSwitch.half_place_gap._simp_1_7
#print axioms Obelisk.ShapeNearSwitch.lift_gap
#print axioms Obelisk.ShapeNearSwitch.lift_gap._simp_1_1
#print axioms Obelisk.ShapeNearSwitch.lift_gap._simp_1_2
#print axioms Obelisk.ShapeNearSwitch.lift_gap._simp_1_3
#print axioms Obelisk.ShapeNearSwitch.lift_gap._simp_1_4
#print axioms Obelisk.ShapeNearSwitch.lift_gap._simp_1_5
#print axioms Obelisk.ShapeNearSwitch.lift_gap._simp_1_6
#print axioms Obelisk.ShapeNearSwitch.lift_gap._simp_1_7
#print axioms Obelisk.ShapeNearSwitch.pat
#print axioms Obelisk.ShapeNearSwitch.pat.eq_1
#print axioms Obelisk.ShapeNearSwitch.perp
#print axioms Obelisk.ShapeNearSwitch.perp_decomp
#print axioms Obelisk.ShapeNearSwitch.perp_orth
#print axioms Obelisk.ShapeNearSwitch.perp_pointwise
#print axioms Obelisk.ShapeNearSwitch.perp_pointwise._simp_1_1
#print axioms Obelisk.ShapeNearSwitch.perp_pointwise._simp_1_2
#print axioms Obelisk.ShapeNearSwitch.perp_pointwise._simp_1_3
#print axioms Obelisk.ShapeNearSwitch.perp_pointwise._simp_1_4
#print axioms Obelisk.ShapeNearSwitch.perp_pointwise._simp_1_5
#print axioms Obelisk.ShapeNearSwitch.perp_pointwise._simp_1_6
#print axioms Obelisk.ShapeNearSwitch.perp_pointwise._simp_1_7
#print axioms Obelisk.ShapeNearSwitch.perp_pointwise._simp_1_8
#print axioms Obelisk.ShapeNearSwitch.pyth
#print axioms Obelisk.ShapeNearSwitch.quad_symF
#print axioms Obelisk.ShapeNearSwitch.rayleigh
#print axioms Obelisk.ShapeNearSwitch.rayleigh_wip
#print axioms Obelisk.ShapeNearSwitch.shape_core
#print axioms Obelisk.ShapeNearSwitch.shape_of_bend
#print axioms Obelisk.ShapeNearSwitch.shape_order_one
#print axioms Obelisk.ShapeNearSwitch.shape_order_one._simp_1_2
#print axioms Obelisk.ShapeNearSwitch.shape_order_one._simp_1_3
#print axioms Obelisk.ShapeNearSwitch.shape_order_one._simp_1_4
#print axioms Obelisk.ShapeNearSwitch.shape_order_one._simp_1_5
#print axioms Obelisk.ShapeNearSwitch.shape_order_one._simp_1_6
#print axioms Obelisk.ShapeNearSwitch.shape_order_one._simp_1_7
#print axioms Obelisk.ShapeNearSwitch.shape_order_one._simp_1_8
#print axioms Obelisk.ShapeNearSwitch.shape_order_two
#print axioms Obelisk.ShapeNearSwitch.shape_order_two._simp_1_2
#print axioms Obelisk.ShapeNearSwitch.shape_order_two._simp_1_3
#print axioms Obelisk.ShapeNearSwitch.shape_order_two._simp_1_4
#print axioms Obelisk.ShapeNearSwitch.shape_order_two._simp_1_5
#print axioms Obelisk.ShapeNearSwitch.shape_order_two._simp_1_6
#print axioms Obelisk.ShapeNearSwitch.shape_order_two._simp_1_7
#print axioms Obelisk.ShapeNearSwitch.shape_order_two._simp_1_8
#print axioms Obelisk.ShapeNearSwitch.share_close
#print axioms Obelisk.ShapeNearSwitch.share_close._simp_1_1
#print axioms Obelisk.ShapeNearSwitch.share_close._simp_1_2
#print axioms Obelisk.ShapeNearSwitch.share_close._simp_1_3
#print axioms Obelisk.ShapeNearSwitch.share_close._simp_1_4
#print axioms Obelisk.ShapeNearSwitch.share_close._simp_1_5
#print axioms Obelisk.ShapeNearSwitch.share_close._simp_1_6
#print axioms Obelisk.ShapeNearSwitch.share_close._simp_1_7
#print axioms Obelisk.ShapeNearSwitch.share_diff
#print axioms Obelisk.ShapeNearSwitch.sign_change
#print axioms Obelisk.ShapeNearSwitch.symF
#print axioms Obelisk.ShapeNearSwitch.symF.eq_1
#print axioms Obelisk.ShapeNearSwitch.tm
#print axioms Obelisk.ShapeNearSwitch.tm.eq_1
#print axioms Obelisk.ShapeNearSwitch.tm_pos
#print axioms Obelisk.ShapeNearSwitch.wcs
#print axioms Obelisk.ShapeNearSwitch.wip
#print axioms Obelisk.ShapeNearSwitch.wip.eq_1
#print axioms Obelisk.ShapeNearSwitch.wip_comm
#print axioms Obelisk.ShapeNearSwitch.wip_expand
#print axioms Obelisk.ShapeNearSwitch.wip_expand._simp_1_2
#print axioms Obelisk.ShapeNearSwitch.wip_self
#print axioms Obelisk.ShapeNearSwitch.wip_self_nonneg
#print axioms Obelisk.ShapeNearSwitch.wip_tm_symm
