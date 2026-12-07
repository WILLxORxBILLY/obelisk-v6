import Obelisk.WholeSystemFlow

-- Agent-written (Claude Code subagent alpha-trion for the session e13cf057, 2026-11-12),
-- tracker #176 (records/runs/20261112-continuous-time/RESULTS.md). Kernel axioms for the runs
-- of the joined system in continuous time: the field (C-052's joined rates) and its solutions,
-- the box kept, the comparison theorem for cooperative fields and its use for the whole system
-- (order kept, resting states as floors and ceilings), solutions from silence and from the top,
-- every solution held between them, C-049's memory family (the two quarters around the middle
-- state), the join with C-049's runs, and the counterexample without a slope bound. Every
-- definition in the module is an ADDED candidate encoding and adopts nothing.
-- Every declaration the module adds to the environment is listed, from an environment scan of the
-- module (proof auxiliaries and equation lemmas included; code-generation auxiliaries are not
-- kernel declarations and are left out). Five private match auxiliaries of `lipM`
-- (`_private...lipM.match_1.{eq_1,eq_2,eq_3,eq_4,splitter}`) cannot be named here; `lipM` and its
-- equation lemmas, which use them, are listed.
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false
#print axioms Obelisk.WholeSystemFlow.FlowLip
#print axioms Obelisk.WholeSystemFlow.FlowLip.Lg_nonneg
#print axioms Obelisk.WholeSystemFlow.FlowLip.Lr_nonneg
#print axioms Obelisk.WholeSystemFlow.FlowLip.c_nonneg
#print axioms Obelisk.WholeSystemFlow.FlowLip.casesOn
#print axioms Obelisk.WholeSystemFlow.FlowLip.g_lip
#print axioms Obelisk.WholeSystemFlow.FlowLip.mk
#print axioms Obelisk.WholeSystemFlow.FlowLip.mk._flat_ctor
#print axioms Obelisk.WholeSystemFlow.FlowLip.r_lip
#print axioms Obelisk.WholeSystemFlow.FlowLip.rec
#print axioms Obelisk.WholeSystemFlow.FlowLip.recOn
#print axioms Obelisk.WholeSystemFlow.IsFlow
#print axioms Obelisk.WholeSystemFlow.IsFlow._proof_1
#print axioms Obelisk.WholeSystemFlow.IsFlow.shift
#print axioms Obelisk.WholeSystemFlow.answer_lip
#print axioms Obelisk.WholeSystemFlow.atRest_iff_step_fixed
#print axioms Obelisk.WholeSystemFlow.c049_field
#print axioms Obelisk.WholeSystemFlow.c049_fold
#print axioms Obelisk.WholeSystemFlow.c049_lower_quarter
#print axioms Obelisk.WholeSystemFlow.c049_mid_store
#print axioms Obelisk.WholeSystemFlow.c049_upper_quarter
#print axioms Obelisk.WholeSystemFlow.c049_zUp
#print axioms Obelisk.WholeSystemFlow.clamp01_lip'
#print axioms Obelisk.WholeSystemFlow.compare_fields
#print axioms Obelisk.WholeSystemFlow.compare_fields._simp_1_1
#print axioms Obelisk.WholeSystemFlow.comparison_needs_slope_bound
#print axioms Obelisk.WholeSystemFlow.fam_flowLip
#print axioms Obelisk.WholeSystemFlow.fam_flow_bottom
#print axioms Obelisk.WholeSystemFlow.fam_flow_lower_quarter
#print axioms Obelisk.WholeSystemFlow.fam_flow_lower_quarter._simp_1_1
#print axioms Obelisk.WholeSystemFlow.fam_flow_lower_quarter._simp_1_2
#print axioms Obelisk.WholeSystemFlow.fam_flow_lower_quarter._simp_1_3
#print axioms Obelisk.WholeSystemFlow.fam_flow_lower_quarter._simp_1_4
#print axioms Obelisk.WholeSystemFlow.fam_flow_lower_quarter._simp_1_5
#print axioms Obelisk.WholeSystemFlow.fam_flow_lower_quarter._simp_1_6
#print axioms Obelisk.WholeSystemFlow.fam_flow_lower_quarter._simp_1_7
#print axioms Obelisk.WholeSystemFlow.fam_flow_rest
#print axioms Obelisk.WholeSystemFlow.fam_flow_top
#print axioms Obelisk.WholeSystemFlow.fam_flow_upper_quarter
#print axioms Obelisk.WholeSystemFlow.fam_flow_upper_quarter._simp_1_1
#print axioms Obelisk.WholeSystemFlow.fam_flow_upper_quarter._simp_1_2
#print axioms Obelisk.WholeSystemFlow.fam_flow_upper_quarter._simp_1_3
#print axioms Obelisk.WholeSystemFlow.fam_flow_upper_quarter._simp_1_4
#print axioms Obelisk.WholeSystemFlow.fam_flow_upper_quarter._simp_1_5
#print axioms Obelisk.WholeSystemFlow.fam_flow_upper_quarter._simp_1_6
#print axioms Obelisk.WholeSystemFlow.fam_flow_upper_quarter._simp_1_7
#print axioms Obelisk.WholeSystemFlow.field
#print axioms Obelisk.WholeSystemFlow.field.eq_1
#print axioms Obelisk.WholeSystemFlow.field_continuous
#print axioms Obelisk.WholeSystemFlow.field_eq_zero_iff
#print axioms Obelisk.WholeSystemFlow.field_inl
#print axioms Obelisk.WholeSystemFlow.field_inr
#print axioms Obelisk.WholeSystemFlow.field_kamke
#print axioms Obelisk.WholeSystemFlow.field_lip
#print axioms Obelisk.WholeSystemFlow.field_restState_down
#print axioms Obelisk.WholeSystemFlow.field_restState_inl
#print axioms Obelisk.WholeSystemFlow.field_restState_inr
#print axioms Obelisk.WholeSystemFlow.field_restState_up
#print axioms Obelisk.WholeSystemFlow.flow_antitone_of_down
#print axioms Obelisk.WholeSystemFlow.flow_between
#print axioms Obelisk.WholeSystemFlow.flow_compare
#print axioms Obelisk.WholeSystemFlow.flow_down_limit
#print axioms Obelisk.WholeSystemFlow.flow_from_bottom
#print axioms Obelisk.WholeSystemFlow.flow_from_top
#print axioms Obelisk.WholeSystemFlow.flow_inBox
#print axioms Obelisk.WholeSystemFlow.flow_inBox._simp_1_1
#print axioms Obelisk.WholeSystemFlow.flow_inBox._simp_1_2
#print axioms Obelisk.WholeSystemFlow.flow_inBox._simp_1_3
#print axioms Obelisk.WholeSystemFlow.flow_inBox._simp_1_4
#print axioms Obelisk.WholeSystemFlow.flow_inBox._simp_1_5
#print axioms Obelisk.WholeSystemFlow.flow_inBox._simp_1_6
#print axioms Obelisk.WholeSystemFlow.flow_inBox._simp_1_7
#print axioms Obelisk.WholeSystemFlow.flow_le_of_down
#print axioms Obelisk.WholeSystemFlow.flow_le_rest
#print axioms Obelisk.WholeSystemFlow.flow_limit_between
#print axioms Obelisk.WholeSystemFlow.flow_limit_field_zero
#print axioms Obelisk.WholeSystemFlow.flow_monotone_of_up
#print axioms Obelisk.WholeSystemFlow.flow_tendsto_of_antitoneOn
#print axioms Obelisk.WholeSystemFlow.flow_tendsto_of_monotoneOn
#print axioms Obelisk.WholeSystemFlow.flow_tendsto_of_unique
#print axioms Obelisk.WholeSystemFlow.flow_up_limit
#print axioms Obelisk.WholeSystemFlow.ge_of_tendsto_flow
#print axioms Obelisk.WholeSystemFlow.h34
#print axioms Obelisk.WholeSystemFlow.inBox_inf
#print axioms Obelisk.WholeSystemFlow.le_flow_of_up
#print axioms Obelisk.WholeSystemFlow.le_of_tendsto_flow
#print axioms Obelisk.WholeSystemFlow.lipM
#print axioms Obelisk.WholeSystemFlow.lipM.eq_1
#print axioms Obelisk.WholeSystemFlow.lipM.eq_2
#print axioms Obelisk.WholeSystemFlow.lipM.eq_3
#print axioms Obelisk.WholeSystemFlow.lipM.eq_4
#print axioms Obelisk.WholeSystemFlow.lipM.match_1
#print axioms Obelisk.WholeSystemFlow.lipM_nonneg
#print axioms Obelisk.WholeSystemFlow.litFlow
#print axioms Obelisk.WholeSystemFlow.litFlow_isFlow
#print axioms Obelisk.WholeSystemFlow.litW
#print axioms Obelisk.WholeSystemFlow.litW._proof_1
#print axioms Obelisk.WholeSystemFlow.nonneg_of_deriv_ge
#print axioms Obelisk.WholeSystemFlow.ofRun
#print axioms Obelisk.WholeSystemFlow.ofRun_inBox
#print axioms Obelisk.WholeSystemFlow.ofRun_isFlow
#print axioms Obelisk.WholeSystemFlow.restState_atRest
#print axioms Obelisk.WholeSystemFlow.rest_inBox
#print axioms Obelisk.WholeSystemFlow.rest_le_flow
#print axioms Obelisk.WholeSystemFlow.retState_nonneg
#print axioms Obelisk.WholeSystemFlow.run_mem
#print axioms Obelisk.WholeSystemFlow.silentFlow
#print axioms Obelisk.WholeSystemFlow.silentFlow.eq_1
#print axioms Obelisk.WholeSystemFlow.silentFlow_isFlow
#print axioms Obelisk.WholeSystemFlow.sqHyp
#print axioms Obelisk.WholeSystemFlow.sqPatch
#print axioms Obelisk.WholeSystemFlow.sqPatch._proof_1
#print axioms Obelisk.WholeSystemFlow.sqPatch._proof_2
#print axioms Obelisk.WholeSystemFlow.sqPatch._proof_3
#print axioms Obelisk.WholeSystemFlow.sqPatch.eq_1
#print axioms Obelisk.WholeSystemFlow.sqSystem
#print axioms Obelisk.WholeSystemFlow.sqSystem.eq_1
#print axioms Obelisk.WholeSystemFlow.sq_field_place
#print axioms Obelisk.WholeSystemFlow.sq_field_store
#print axioms Obelisk.WholeSystemFlow.sq_g_continuous
#print axioms Obelisk.WholeSystemFlow.step_eq_add_field
#print axioms Obelisk.WholeSystemFlow.tendsto_squeeze_flow
