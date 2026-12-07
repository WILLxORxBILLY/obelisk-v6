import Obelisk.LatticeDynamics

-- Agent-written (Claude Code session e13cf057, 2026-11-11), tracker #146
-- (records/runs/20261111-lattice-and-law/). Kernel axioms for the candidate laws on a lattice with the cone's fields.
-- Every definition in the module is an ADDED candidate encoding and adopts nothing. Every
-- declaration the module adds to the environment is listed, from an environment scan of the
-- module (records/runs/20261111-lattice-and-law/tests/env_scan.lean; structure auxiliaries,
-- generated equation lemmas and proof auxiliaries included).
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false

#print axioms Obelisk.LatticeDynamics.axisFact
#print axioms Obelisk.LatticeDynamics.axisFact._proof_1
#print axioms Obelisk.LatticeDynamics.collectRate
#print axioms Obelisk.LatticeDynamics.collectRate.eq_1
#print axioms Obelisk.LatticeDynamics.collect_log_gradient
#print axioms Obelisk.LatticeDynamics.collect_profile_settled
#print axioms Obelisk.LatticeDynamics.collect_ratio
#print axioms Obelisk.LatticeDynamics.collect_run_tendsto
#print axioms Obelisk.LatticeDynamics.connected_iff
#print axioms Obelisk.LatticeDynamics.crossover
#print axioms Obelisk.LatticeDynamics.falloff_axisFact
#print axioms Obelisk.LatticeDynamics.fieldAt
#print axioms Obelisk.LatticeDynamics.no_links_settled
#print axioms Obelisk.LatticeDynamics.passRate
#print axioms Obelisk.LatticeDynamics.passRate_connected
#print axioms Obelisk.LatticeDynamics.passRate_nonneg
#print axioms Obelisk.LatticeDynamics.pass_run_tendsto
#print axioms Obelisk.LatticeDynamics.pass_settled_even
#print axioms Obelisk.LatticeDynamics.plE
#print axioms Obelisk.LatticeDynamics.plE._proof_1
#print axioms Obelisk.LatticeDynamics.plE.eq_1
#print axioms Obelisk.LatticeDynamics.plS
#print axioms Obelisk.LatticeDynamics.plS._proof_1
#print axioms Obelisk.LatticeDynamics.plS._proof_2
#print axioms Obelisk.LatticeDynamics.plS._proof_3
#print axioms Obelisk.LatticeDynamics.plS.eq_1
#print axioms Obelisk.LatticeDynamics.rowSE
#print axioms Obelisk.LatticeDynamics.rowSE._proof_1
#print axioms Obelisk.LatticeDynamics.rowSE._proof_2
#print axioms Obelisk.LatticeDynamics.rowSE._proof_3
#print axioms Obelisk.LatticeDynamics.rowSE._proof_4
#print axioms Obelisk.LatticeDynamics.rowSE._proof_5
#print axioms Obelisk.LatticeDynamics.rowSE._proof_6
#print axioms Obelisk.LatticeDynamics.rowSE_connected
#print axioms Obelisk.LatticeDynamics.rowSE_pos_false
#print axioms Obelisk.LatticeDynamics.rowSE_pos_true
#print axioms Obelisk.LatticeDynamics.row_settles_at_outer
#print axioms Obelisk.LatticeDynamics.row_settles_at_surface
#print axioms Obelisk.LatticeDynamics.shapeField_toPoint
#print axioms Obelisk.LatticeDynamics.shape_and_axisFact_oppose
#print axioms Obelisk.LatticeDynamics.shape_surface_even
#print axioms Obelisk.LatticeDynamics.shape_surface_least
#print axioms Obelisk.LatticeDynamics.shape_surface_most
#print axioms Obelisk.LatticeDynamics.sliceGrid_settled_share
#print axioms Obelisk.LatticeDynamics.summedField
#print axioms Obelisk.LatticeDynamics.summedField_E
#print axioms Obelisk.LatticeDynamics.summedField_S
#print axioms Obelisk.LatticeDynamics.summedField_apply
#print axioms Obelisk.LatticeDynamics.total_collect
#print axioms Obelisk.LatticeDynamics.total_pass
#print axioms Obelisk.LinkedPlaces.PlaceLattice.mk.congr_simp
#print axioms Obelisk.LinkedPlaces.ofFixedCells.eq_1
