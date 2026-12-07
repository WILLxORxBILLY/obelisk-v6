import Obelisk.CastGeometry

-- Agent-written (Claude Code, alpha-trion, session e13cf057, 2026-11-11), tracker #160
-- (records/runs/20261111-formal-edition/CastGeometry-RESULTS.md). Kernel axioms for the geometry
-- of the cast straight down and straight across (G1, G2, G3, G5, G8, G9, G11).
-- Every definition in the module is an ADDED candidate encoding and adopts nothing. Every
-- declaration the module adds to the environment is listed, from an environment scan of the
-- module (generated equation lemmas and proof auxiliaries included).
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false

#print axioms Obelisk.CastGeometry.acrossPt_coords
#print axioms Obelisk.CastGeometry.acrossPt_mem'
#print axioms Obelisk.CastGeometry.across_lands
#print axioms Obelisk.CastGeometry.across_length
#print axioms Obelisk.CastGeometry.across_meets_iff_of_onOrOutside
#print axioms Obelisk.CastGeometry.arms_equal_iff_angle
#print axioms Obelisk.CastGeometry.arms_equal_iff_slope_one
#print axioms Obelisk.CastGeometry.bridge
#print axioms Obelisk.CastGeometry.bridge_sqrt_iff
#print axioms Obelisk.CastGeometry.bridge_sqrt_iff_of_nonneg
#print axioms Obelisk.CastGeometry.cell_strips_disjoint
#print axioms Obelisk.CastGeometry.departure_le_height_of_drop
#print axioms Obelisk.CastGeometry.down_eq_cot_mul_across
#print axioms Obelisk.CastGeometry.down_eq_inv_mul_across
#print axioms Obelisk.CastGeometry.drop_lands
#print axioms Obelisk.CastGeometry.drop_meets_iff_of_onOrOutside
#print axioms Obelisk.CastGeometry.generator_length
#print axioms Obelisk.CastGeometry.lateralPerHeight
#print axioms Obelisk.CastGeometry.lateralPerHeight._proof_1
#print axioms Obelisk.CastGeometry.mem_strip_and_law_iff
#print axioms Obelisk.CastGeometry.mem_strip_iff
#print axioms Obelisk.CastGeometry.place_arms
#print axioms Obelisk.CastGeometry.receiving_rectangle_area
#print axioms Obelisk.CastGeometry.slice
#print axioms Obelisk.CastGeometry.slice.eq_1
#print axioms Obelisk.CastGeometry.slice_eq
#print axioms Obelisk.CastGeometry.slice_eq._simp_1_2
#print axioms Obelisk.CastGeometry.slice_ratio
#print axioms Obelisk.CastGeometry.slice_volume
#print axioms Obelisk.CastGeometry.strip
#print axioms Obelisk.CastGeometry.strips_disjoint
#print axioms Obelisk.CastGeometry.strips_meet_only_at_apex
#print axioms Obelisk.CastGeometry.strips_share_apex_above
#print axioms Obelisk.CastGeometry.surfaceK
#print axioms Obelisk.CastGeometry.surfaceK.eq_1
#print axioms Obelisk.CastGeometry.surfaceK_one
#print axioms Obelisk.CastGeometry.uniform_profile
#print axioms Obelisk.CastGeometry.uniform_profile_in_height
#print axioms Obelisk.CastGeometry.uniform_profile_max
#print axioms Obelisk.CastGeometry.volumePerHeight
#print axioms Obelisk.CastGeometry.volumePerHeight.eq_1
#print axioms Obelisk.CastGeometry.volumePerHeight_eq
#print axioms Obelisk.RightAngleLaw.coneSurface.eq_1
