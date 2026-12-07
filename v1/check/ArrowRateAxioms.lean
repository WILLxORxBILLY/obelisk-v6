import Obelisk.ArrowRate

-- Agent-written (Claude Code subagent alpha-trion for the worker session on branch
-- claude/cone-state-space-af3d66, 2026-11-12 local date; run folder dated 2026-11-13 UTC),
-- tracker #203 (records/runs/20261113-cone-state-space/GATE1-A-NOTES.md). Kernel axioms for the
-- arrow in rate form: rate-form data processing on a finite set with its equality case; the
-- derivative of shared information along any differentiable curve through a positive pattern, with
-- the totals' terms cancelling; the two-walker rate never raising it, walker by walker, at a point
-- and over an interval; the cone's half-cell law with one nonnegative profile unfolding to the
-- two-walker rate; the derivative zero at products and only there. Every definition in the module
-- is an ADDED candidate encoding and adopts nothing. Every declaration the module adds to the
-- environment is listed, from an environment scan of the module compiled standalone from source
-- (the module has no built .olean yet; the same scan applied to TheWall.lean reproduces the 298
-- names of check/TheWallAxioms.lean exactly); proof auxiliaries and equation lemmas included; 68
-- declarations named here; no private auxiliaries.
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false

#print axioms Obelisk.ArrowRate.arrow_cone
#print axioms Obelisk.ArrowRate.arrow_cone_antitoneOn
#print axioms Obelisk.ArrowRate.arrow_cone_le
#print axioms Obelisk.ArrowRate.arrow_cone_line
#print axioms Obelisk.ArrowRate.arrow_cone_zero
#print axioms Obelisk.ArrowRate.arrow_cone_zero_hasDerivAt
#print axioms Obelisk.ArrowRate.arrow_rect
#print axioms Obelisk.ArrowRate.arrow_rect_antitoneOn
#print axioms Obelisk.ArrowRate.arrow_rect_line
#print axioms Obelisk.ArrowRate.bracket_neg
#print axioms Obelisk.ArrowRate.bracket_nonpos
#print axioms Obelisk.ArrowRate.bracket_nonpos._simp_1_1
#print axioms Obelisk.ArrowRate.bracket_nonpos._simp_1_2
#print axioms Obelisk.ArrowRate.bracket_nonpos._simp_1_3
#print axioms Obelisk.ArrowRate.bracket_nonpos._simp_1_4
#print axioms Obelisk.ArrowRate.bracket_nonpos._simp_1_5
#print axioms Obelisk.ArrowRate.bracket_nonpos._simp_1_6
#print axioms Obelisk.ArrowRate.bracket_nonpos._simp_1_7
#print axioms Obelisk.ArrowRate.colTot_pos
#print axioms Obelisk.ArrowRate.dShared
#print axioms Obelisk.ArrowRate.dShared.eq_1
#print axioms Obelisk.ArrowRate.dShared_all_zero_iff
#print axioms Obelisk.ArrowRate.dShared_eq_zero_of_prod
#print axioms Obelisk.ArrowRate.dShared_explicit
#print axioms Obelisk.ArrowRate.dShared_prod
#print axioms Obelisk.ArrowRate.dShared_rect_le
#print axioms Obelisk.ArrowRate.dShared_rect_split
#print axioms Obelisk.ArrowRate.fold_pos
#print axioms Obelisk.ArrowRate.grand_pos
#print axioms Obelisk.ArrowRate.hasDerivAt_colTot
#print axioms Obelisk.ArrowRate.hasDerivAt_fold
#print axioms Obelisk.ArrowRate.hasDerivAt_grand
#print axioms Obelisk.ArrowRate.hasDerivAt_rowTot
#print axioms Obelisk.ArrowRate.hasDerivAt_sharedInfo
#print axioms Obelisk.ArrowRate.hasDerivAt_sharedInfo_line
#print axioms Obelisk.ArrowRate.hasDerivAt_term
#print axioms Obelisk.ArrowRate.nbRate_nonneg
#print axioms Obelisk.ArrowRate.rate_dpi
#print axioms Obelisk.ArrowRate.rate_dpi_eq_zero_iff
#print axioms Obelisk.ArrowRate.rate_dpi_eq_zero_iff._simp_1_1
#print axioms Obelisk.ArrowRate.rate_dpi_identity
#print axioms Obelisk.ArrowRate.rate_dpi_identity._simp_1_1
#print axioms Obelisk.ArrowRate.rate_dpi_identity._simp_1_2
#print axioms Obelisk.ArrowRate.rate_dpi_identity._simp_1_3
#print axioms Obelisk.ArrowRate.rate_dpi_identity._simp_1_4
#print axioms Obelisk.ArrowRate.rate_dpi_identity._simp_1_5
#print axioms Obelisk.ArrowRate.rate_dpi_identity._simp_1_6
#print axioms Obelisk.ArrowRate.rate_dpi_identity._simp_1_7
#print axioms Obelisk.ArrowRate.relEnt
#print axioms Obelisk.ArrowRate.rowTot_pos
#print axioms Obelisk.ArrowRate.sharedInfo
#print axioms Obelisk.ArrowRate.sqRate_eq_rectRate
#print axioms Obelisk.ArrowRate.totals_cancel
#print axioms Obelisk.ArrowRate.totals_cancel._simp_1_1
#print axioms Obelisk.ArrowRate.totals_cancel._simp_1_2
#print axioms Obelisk.ArrowRate.totals_cancel._simp_1_3
#print axioms Obelisk.ArrowRate.totals_cancel._simp_1_4
#print axioms Obelisk.ArrowRate.totals_cancel._simp_1_5
#print axioms Obelisk.ArrowRate.totals_cancel._simp_1_6
#print axioms Obelisk.ArrowRate.totals_cancel._simp_1_7
#print axioms Obelisk.ArrowRate.walker_le
#print axioms Obelisk.ArrowRate.walker_le._simp_1_1
#print axioms Obelisk.ArrowRate.walker_le._simp_1_2
#print axioms Obelisk.ArrowRate.walker_le._simp_1_3
#print axioms Obelisk.ArrowRate.walker_le._simp_1_4
#print axioms Obelisk.ArrowRate.walker_le._simp_1_5
#print axioms Obelisk.ArrowRate.walker_le._simp_1_6
#print axioms Obelisk.ArrowRate.walker_le._simp_1_7
