import Obelisk.CylinderModel

-- Session 62d1a55c, 2026-11-10, no tracker issue (Will's rules for this work do not use the
-- tracker). Kernel axioms for the cylinder model (records/runs/20261110-cylinder-invariant/).
-- The cylinder as the cells' domain is Will's ruling (dec-20261110-cylinder-is-invariant); every
-- other definition is ADDED encoding and adopts nothing. Every declaration the module adds is
-- listed, from an environment scan of the module (non-internal names).
-- Note 2026-11-11 (agent-written; Claude Code session 62d1a55c; TC-037, W-092; tracker #135):
-- the cylinder is no longer part of the model (Will: "No cylinder. No need for it", replacing
-- W-088); the bound is an assumption of the module's results, not a rule. See its header.
-- Expected: only propext, Classical.choice, Quot.sound (or none).
#print axioms Obelisk.CylinderModel.InWall.toPoint_mem_cylinder
#print axioms Obelisk.CylinderModel.ModelCells
#print axioms Obelisk.CylinderModel.ModelCells.departure_le_height
#print axioms Obelisk.CylinderModel.ModelCells.inWall
#print axioms Obelisk.CylinderModel.ModelCells.placesAt_subset_cylinder
#print axioms Obelisk.CylinderModel.ModelCells.relDepCone_mem
#print axioms Obelisk.CylinderModel.ModelCells.relDepRoom_mem
#print axioms Obelisk.CylinderModel.ModelCells.toPoint_mem_cylinder
#print axioms Obelisk.CylinderModel.agentSrc_inWall
#print axioms Obelisk.CylinderModel.agents_can_leave
#print axioms Obelisk.CylinderModel.agents_inWall
#print axioms Obelisk.CylinderModel.aimBy_inWall
#print axioms Obelisk.CylinderModel.aim_can_leave
#print axioms Obelisk.CylinderModel.aim_inWall
#print axioms Obelisk.CylinderModel.basePlace_departure
#print axioms Obelisk.CylinderModel.basePlace_inWall
#print axioms Obelisk.CylinderModel.cP_inWall
#print axioms Obelisk.CylinderModel.cRun_inWall
#print axioms Obelisk.CylinderModel.cellSrc_inWall
#print axioms Obelisk.CylinderModel.cfLow_inWall
#print axioms Obelisk.CylinderModel.cfPat_inWall
#print axioms Obelisk.CylinderModel.cfRun_inWall
#print axioms Obelisk.CylinderModel.clipBy_inWall
#print axioms Obelisk.CylinderModel.coneRule_inWall
#print axioms Obelisk.CylinderModel.constraint_inWall
#print axioms Obelisk.CylinderModel.dormant_inWall
#print axioms Obelisk.CylinderModel.exists_gated_model_run
#print axioms Obelisk.CylinderModel.exists_rankTop_model_run
#print axioms Obelisk.CylinderModel.exists_slide_model_run
#print axioms Obelisk.CylinderModel.exists_target_model_run
#print axioms Obelisk.CylinderModel.gated_inWall
#print axioms Obelisk.CylinderModel.inWall_of_step
#print axioms Obelisk.CylinderModel.leaveCells
#print axioms Obelisk.CylinderModel.nothing_inWall
#print axioms Obelisk.CylinderModel.outPlace_not_inWall
#print axioms Obelisk.CylinderModel.prevail_inWall
#print axioms Obelisk.CylinderModel.rankTop_hMv_can_leave
#print axioms Obelisk.CylinderModel.rankTop_hMv_leaves
#print axioms Obelisk.CylinderModel.rankTop_inWall
#print axioms Obelisk.CylinderModel.restCell_inWall
#print axioms Obelisk.CylinderModel.restRun
#print axioms Obelisk.CylinderModel.runModel
#print axioms Obelisk.CylinderModel.runPlace_inWall
#print axioms Obelisk.CylinderModel.slideBy_inWall
#print axioms Obelisk.CylinderModel.slide_departure_in_model
#print axioms Obelisk.CylinderModel.slide_inWall
#print axioms Obelisk.CylinderModel.stepRunPlace_inWall
#print axioms Obelisk.CylinderModel.strength_inWall
#print axioms Obelisk.CylinderModel.surfPlace_inWall
#print axioms Obelisk.CylinderModel.tRunModel
#print axioms Obelisk.CylinderModel.tRunPlace_inWall
#print axioms Obelisk.CylinderModel.target_inWall
#print axioms Obelisk.CylinderModel.twoCellsModel
#print axioms Obelisk.CylinderModel.twoCellsModel_toCells
#print axioms Obelisk.CylinderModel.unpersuadable_not_invariant_inWall
#print axioms Obelisk.CylinderModel.wQ_inWall
#print axioms Obelisk.CylinderModel.witnessPlace_not_inWall
