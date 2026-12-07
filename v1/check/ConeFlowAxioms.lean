import Obelisk.ConeFlow

-- Agent-written (Claude Code subagent alpha-trion for the session e13cf057, 2026-11-12),
-- tracker #180 (records/runs/20261112-cone-flow/RESULTS.md). Kernel axioms for the cone with its
-- stores in continuous time: the cone (flat slice, any split) and the cone round the axis (both
-- counts, with and without the cut-off) meet C-063's hypotheses with answer slope gamma and share
-- slope one; at an even split with equal rates the solution from a level start is the lift of the
-- memory family's solution, so level starts end at silence, the middle or the upper level state;
-- starts at or above a lit level start end lit, at or below a silent one end silent; below the fold
-- every solution ends silent; round the axis below C-061's conditions every solution ends silent and
-- above lit_dens's the column pattern with stores at rest is a floor (with empty stores it is not);
-- away from an even split a solution that stays level sends nothing. Every definition in the module
-- is an ADDED candidate encoding and adopts nothing. Every declaration the module adds to the
-- environment is listed, from an environment scan of the module (proof auxiliaries included;
-- 64 declarations).
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false
#print axioms Obelisk.ConeFlow.axisFlowLip
#print axioms Obelisk.ConeFlow.axis_colPat_empty_falls
#print axioms Obelisk.ConeFlow.axis_endsAt_silent_of_only
#print axioms Obelisk.ConeFlow.axis_flow_existsUnique
#print axioms Obelisk.ConeFlow.axis_lit_dens_floor
#print axioms Obelisk.ConeFlow.axis_lit_dens_top
#print axioms Obelisk.ConeFlow.axis_no_lit_cut_endsAt
#print axioms Obelisk.ConeFlow.axis_no_lit_dens_endsAt
#print axioms Obelisk.ConeFlow.axis_no_lit_total_endsAt
#print axioms Obelisk.ConeFlow.coneFlowLip
#print axioms Obelisk.ConeFlow.cone_above_lit
#print axioms Obelisk.ConeFlow.cone_below_fold_endsAt
#print axioms Obelisk.ConeFlow.cone_below_fold_tendsto
#print axioms Obelisk.ConeFlow.cone_below_silent
#print axioms Obelisk.ConeFlow.cone_flow_existsUnique
#print axioms Obelisk.ConeFlow.cone_flow_from_silence
#print axioms Obelisk.ConeFlow.cone_flow_from_top
#print axioms Obelisk.ConeFlow.cone_level_fate
#print axioms Obelisk.ConeFlow.cone_level_lit_open
#print axioms Obelisk.ConeFlow.cone_level_path_meets_mid
#print axioms Obelisk.ConeFlow.cone_level_silent_open
#print axioms Obelisk.ConeFlow.cone_limit_between
#print axioms Obelisk.ConeFlow.cone_lower_quarter_flow
#print axioms Obelisk.ConeFlow.cone_top_endsAt
#print axioms Obelisk.ConeFlow.cone_upper_quarter_flow
#print axioms Obelisk.ConeFlow.continuous_unlift
#print axioms Obelisk.ConeFlow.cutχ_nonneg
#print axioms Obelisk.ConeFlow.endsAt_greatest_upper
#print axioms Obelisk.ConeFlow.endsAt_least_lower
#print axioms Obelisk.ConeFlow.endsAt_lift_iff
#print axioms Obelisk.ConeFlow.endsAt_of_unique
#print axioms Obelisk.ConeFlow.field_lift
#print axioms Obelisk.ConeFlow.flow_from_silence
#print axioms Obelisk.ConeFlow.inBox_lift
#print axioms Obelisk.ConeFlow.isFlow_lift
#print axioms Obelisk.ConeFlow.level_flow_eq
#print axioms Obelisk.ConeFlow.lift_restState
#print axioms Obelisk.ConeFlow.lift_zero
#print axioms Obelisk.ConeFlow.lit_dens_conds
#print axioms Obelisk.ConeFlow.lit_dens_conds._simp_1_1
#print axioms Obelisk.ConeFlow.lit_dens_conds._simp_1_2
#print axioms Obelisk.ConeFlow.lit_dens_conds._simp_1_3
#print axioms Obelisk.ConeFlow.lit_dens_conds._simp_1_4
#print axioms Obelisk.ConeFlow.lit_dens_conds._simp_1_5
#print axioms Obelisk.ConeFlow.lit_dens_conds._simp_1_6
#print axioms Obelisk.ConeFlow.lit_dens_conds._simp_1_7
#print axioms Obelisk.ConeFlow.restState_greatest_eq
#print axioms Obelisk.ConeFlow.restState_least_eq
#print axioms Obelisk.ConeFlow.restState_ne_zero
#print axioms Obelisk.ConeFlow.retState_level
#print axioms Obelisk.ConeFlow.retState_level._simp_1_1
#print axioms Obelisk.ConeFlow.retState_level._simp_1_2
#print axioms Obelisk.ConeFlow.retState_level._simp_1_3
#print axioms Obelisk.ConeFlow.retState_level._simp_1_4
#print axioms Obelisk.ConeFlow.retState_level._simp_1_5
#print axioms Obelisk.ConeFlow.retState_level._simp_1_6
#print axioms Obelisk.ConeFlow.retState_level._simp_1_7
#print axioms Obelisk.ConeFlow.uneven_level_flow_silent
#print axioms Obelisk.ConeFlow.uneven_level_flow_silent._proof_1_1
#print axioms Obelisk.ConeFlow.uneven_level_flow_silent._proof_1_2
#print axioms Obelisk.ConeFlow.unlift
#print axioms Obelisk.ConeFlow.unlift._proof_1
#print axioms Obelisk.ConeFlow.unlift._proof_2
#print axioms Obelisk.ConeFlow.unlift_lift
