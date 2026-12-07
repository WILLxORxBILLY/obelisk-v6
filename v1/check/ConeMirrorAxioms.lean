import Obelisk.ConeMirror

-- Agent-written (Claude Code subagent alpha-trion for the worker session on branch
-- claude/cone-state-space-af3d66, 2026-11-12 local date; run folder dated 2026-11-13 UTC),
-- tracker #203 (records/runs/20261113-cone-state-space/GATE1-A-NOTES.md). Kernel axioms for the
-- radius-depth mirror: the swap of radius and depth on the unit square and its fixed diagonal;
-- the part of the outside where both arms land carried onto the inside; the landings' radii and
-- the fourth corner of a place's rectangle, distance-preserving only at slope one; the index swap
-- on the cone's lattice region; the fold of C-072 item 5 and its mirror half; the square's law
-- commuting with the swap. Every definition in the module is an ADDED candidate encoding and
-- adopts nothing. Every declaration the module adds to the environment is listed, from an
-- environment scan of the module compiled standalone from source (the module has no built .olean
-- yet; the same scan applied to TheWall.lean reproduces the 298 names of
-- check/TheWallAxioms.lean exactly); proof auxiliaries and equation lemmas included; 89
-- declarations named here; no private auxiliaries.
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false

#print axioms Obelisk.ConeMirror.acrossPt_mirrorPt
#print axioms Obelisk.ConeMirror.cellSq
#print axioms Obelisk.ConeMirror.cellSq.eq_1
#print axioms Obelisk.ConeMirror.cellSq_subset_inside
#print axioms Obelisk.ConeMirror.cellSq_subset_outside
#print axioms Obelisk.ConeMirror.cellSq_subset_unitSq
#print axioms Obelisk.ConeMirror.cornerMap
#print axioms Obelisk.ConeMirror.cornerMap.eq_1
#print axioms Obelisk.ConeMirror.cornerMap_isometry_iff
#print axioms Obelisk.ConeMirror.cornerMap_one
#print axioms Obelisk.ConeMirror.downPt_mirrorPt
#print axioms Obelisk.ConeMirror.flowRun_comp_swap
#print axioms Obelisk.ConeMirror.flowStep_comp_swap
#print axioms Obelisk.ConeMirror.fold_comp_swap
#print axioms Obelisk.ConeMirror.fold_inside
#print axioms Obelisk.ConeMirror.fold_inside._simp_1_1
#print axioms Obelisk.ConeMirror.fold_mirror_half
#print axioms Obelisk.ConeMirror.fold_on_place
#print axioms Obelisk.ConeMirror.fold_swap
#print axioms Obelisk.ConeMirror.halfMirror
#print axioms Obelisk.ConeMirror.halfMirror.eq_1
#print axioms Obelisk.ConeMirror.halfMirror_dist
#print axioms Obelisk.ConeMirror.halfMirror_eq
#print axioms Obelisk.ConeMirror.halfMirror_fixed_iff
#print axioms Obelisk.ConeMirror.halfMirror_reflection
#print axioms Obelisk.ConeMirror.insideRD
#print axioms Obelisk.ConeMirror.insideRD.eq_1
#print axioms Obelisk.ConeMirror.landing_cells
#print axioms Obelisk.ConeMirror.landing_radii
#print axioms Obelisk.ConeMirror.law_iff_rd
#print axioms Obelisk.ConeMirror.law_iff_rd._simp_1_4
#print axioms Obelisk.ConeMirror.law_iff_rd._simp_1_5
#print axioms Obelisk.ConeMirror.mem_cone_iff_rd
#print axioms Obelisk.ConeMirror.mem_cone_iff_rd._simp_1_4
#print axioms Obelisk.ConeMirror.mem_cone_iff_rd._simp_1_5
#print axioms Obelisk.ConeMirror.mem_surface_iff_rd
#print axioms Obelisk.ConeMirror.mem_surface_iff_rd._simp_1_4
#print axioms Obelisk.ConeMirror.mem_surface_iff_rd._simp_1_5
#print axioms Obelisk.ConeMirror.mirror
#print axioms Obelisk.ConeMirror.mirror.eq_1
#print axioms Obelisk.ConeMirror.mirrorPt
#print axioms Obelisk.ConeMirror.mirrorPt.eq_1
#print axioms Obelisk.ConeMirror.mirrorPt_cell
#print axioms Obelisk.ConeMirror.mirrorPt_mem_cone
#print axioms Obelisk.ConeMirror.mirrorPt_mirrorPt
#print axioms Obelisk.ConeMirror.mirrorPt_top
#print axioms Obelisk.ConeMirror.mirror_cellSq
#print axioms Obelisk.ConeMirror.mirror_eq_self_iff
#print axioms Obelisk.ConeMirror.mirror_inside
#print axioms Obelisk.ConeMirror.mirror_involutive
#print axioms Obelisk.ConeMirror.mirror_mem_unitSq
#print axioms Obelisk.ConeMirror.mirror_mem_unitSq._simp_1_3
#print axioms Obelisk.ConeMirror.mirror_outside
#print axioms Obelisk.ConeMirror.mirror_surface
#print axioms Obelisk.ConeMirror.mirror_unitSq
#print axioms Obelisk.ConeMirror.netFlow_comp_swap
#print axioms Obelisk.ConeMirror.outsideRD
#print axioms Obelisk.ConeMirror.outsideRD.eq_1
#print axioms Obelisk.ConeMirror.outside_inter_inside
#print axioms Obelisk.ConeMirror.outside_inter_inside._simp_1_4
#print axioms Obelisk.ConeMirror.outside_union_inside
#print axioms Obelisk.ConeMirror.outside_union_inside._simp_1_3
#print axioms Obelisk.ConeMirror.placeMirror
#print axioms Obelisk.ConeMirror.placeMirror._proof_1
#print axioms Obelisk.ConeMirror.placeMirror._proof_2
#print axioms Obelisk.ConeMirror.placeMirror._proof_3
#print axioms Obelisk.ConeMirror.placeMirror._proof_4
#print axioms Obelisk.ConeMirror.placeMirror._proof_5
#print axioms Obelisk.ConeMirror.placeMirror._proof_6
#print axioms Obelisk.ConeMirror.range_fold
#print axioms Obelisk.ConeMirror.rd
#print axioms Obelisk.ConeMirror.rd.eq_1
#print axioms Obelisk.ConeMirror.rd_mirrorPt
#print axioms Obelisk.ConeMirror.region_inter
#print axioms Obelisk.ConeMirror.region_inter._simp_1_1
#print axioms Obelisk.ConeMirror.region_union
#print axioms Obelisk.ConeMirror.region_union._simp_1_1
#print axioms Obelisk.ConeMirror.region_union._simp_1_2
#print axioms Obelisk.ConeMirror.sqRate_swap
#print axioms Obelisk.ConeMirror.sqd
#print axioms Obelisk.ConeMirror.sqd.eq_1
#print axioms Obelisk.ConeMirror.surfaceRD
#print axioms Obelisk.ConeMirror.surfaceRD.eq_1
#print axioms Obelisk.ConeMirror.swap_eq_self_iff
#print axioms Obelisk.ConeMirror.swap_involutive
#print axioms Obelisk.ConeMirror.swap_region
#print axioms Obelisk.ConeMirror.tri_swap_add
#print axioms Obelisk.ConeMirror.unitSq
#print axioms Obelisk.ConeMirror.unitSq.eq_1
