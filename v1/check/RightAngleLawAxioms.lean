import Obelisk.RightAngleLaw

-- Session 62d1a55c, 2026-11-10, no tracker issue (Will's rules for this line of work do not use
-- the tracker; the brief says so). Kernel axioms for the right-angle law encoding
-- (records/runs/20261110-inventory/right-angle-RESULTS.md). Will's words, ledger row
-- dec-20261110-no-cylinder-only-right-angle-law, are a statement, not a ruling. Every definition
-- is an ADDED candidate encoding and adopts nothing; the law is a predicate only. Every
-- declaration the module adds to the environment is listed, from an environment scan of the
-- module (non-internal names, generated equation lemmas included; the last line is an equation
-- lemma of Obelisk.cylinder realized while elaborating this module).
-- Expected: only propext, Classical.choice, Quot.sound (or none).
#print axioms Obelisk.RightAngleLaw.AcrossMeets
#print axioms Obelisk.RightAngleLaw.DropMeets
#print axioms Obelisk.RightAngleLaw.Law
#print axioms Obelisk.RightAngleLaw.LawSolid
#print axioms Obelisk.RightAngleLaw.OnOrOutside
#print axioms Obelisk.RightAngleLaw.OnOrOutside.eq_1
#print axioms Obelisk.RightAngleLaw.acrossArm
#print axioms Obelisk.RightAngleLaw.acrossMeets_iff
#print axioms Obelisk.RightAngleLaw.acrossPt
#print axioms Obelisk.RightAngleLaw.acrossPt.eq_1
#print axioms Obelisk.RightAngleLaw.acrossPt_dir
#print axioms Obelisk.RightAngleLaw.acrossPt_mem
#print axioms Obelisk.RightAngleLaw.acrossPt_unique
#print axioms Obelisk.RightAngleLaw.acrossRay
#print axioms Obelisk.RightAngleLaw.arm_eq_departure
#print axioms Obelisk.RightAngleLaw.arm_nonneg
#print axioms Obelisk.RightAngleLaw.arms_equal
#print axioms Obelisk.RightAngleLaw.cell_law_iff_inWall
#print axioms Obelisk.RightAngleLaw.coneSurface
#print axioms Obelisk.RightAngleLaw.departure_le_height_of_law
#print axioms Obelisk.RightAngleLaw.dist_arms_equal
#print axioms Obelisk.RightAngleLaw.downArm
#print axioms Obelisk.RightAngleLaw.downPt
#print axioms Obelisk.RightAngleLaw.downPt.eq_1
#print axioms Obelisk.RightAngleLaw.downPt_eq
#print axioms Obelisk.RightAngleLaw.downPt_mem
#print axioms Obelisk.RightAngleLaw.downPt_unique
#print axioms Obelisk.RightAngleLaw.downRay
#print axioms Obelisk.RightAngleLaw.dropMeets_iff
#print axioms Obelisk.RightAngleLaw.lawSolid_iff_cylinder
#print axioms Obelisk.RightAngleLaw.law_bound
#print axioms Obelisk.RightAngleLaw.law_height_one
#print axioms Obelisk.RightAngleLaw.law_height_zero
#print axioms Obelisk.RightAngleLaw.law_iff
#print axioms Obelisk.RightAngleLaw.law_iff_cylinder
#print axioms Obelisk.RightAngleLaw.law_iff_lawSolid
#print axioms Obelisk.RightAngleLaw.law_on_axis
#print axioms Obelisk.RightAngleLaw.norm_smul_of_nonneg
#print axioms Obelisk.RightAngleLaw.not_dropMeets_of_one_lt
#print axioms Obelisk.RightAngleLaw.not_law_of_one_lt
#print axioms Obelisk.RightAngleLaw.place_law_iff
#print axioms Obelisk.RightAngleLaw.toPoint_onOrOutside
#print axioms Obelisk.cylinder.eq_1
