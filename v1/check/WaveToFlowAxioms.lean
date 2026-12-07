import Obelisk.WaveToFlow

-- Agent-written (Claude Code subagent alpha-trion for the session e13cf057, 2026-11-12),
-- tracker #168 (records/runs/20261112-wave-to-flow/RESULTS.md). Kernel axioms for the join of the
-- two-heading walk of C-048 (Obelisk.FieldWave) to the first-order flow law of C-046 and C-050
-- (Obelisk.DriftDiffusion, Obelisk.DriftDiffusionConvergence, Obelisk.BalancedOrDriven): the
-- no-memory point as an exact first-order law and its converse on two or more places, the
-- identification with flowStep at step 1 and the reflecting ends, balance against the profile and
-- its agreement with C-048's settled total, the field's chances, profile and straight-field
-- comparison with exp (beta Phi), alternation where the ends keep nothing and its failure where
-- they keep a share, the lazy walk's convergence, and the mixture of the first-order step and the
-- pure wave. Every definition in the module is an ADDED candidate encoding and adopts nothing.
-- Every declaration the module adds to the environment is listed, from an environment scan of the
-- module (proof auxiliaries, simp auxiliaries, equation lemmas and the recursion auxiliaries of
-- `lazyWalk` included; `lazyWalk.eq_def` is added as well).
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false

#print axioms Obelisk.WaveToFlow.ClosedLaw
#print axioms Obelisk.WaveToFlow.NoMemory
#print axioms Obelisk.WaveToFlow.closedLaw_of_noMemory
#print axioms Obelisk.WaveToFlow.closedLaw_of_noMemory._proof_1_1
#print axioms Obelisk.WaveToFlow.closedLaw_of_noMemory._proof_1_2
#print axioms Obelisk.WaveToFlow.closedLaw_of_noMemory._proof_1_3
#print axioms Obelisk.WaveToFlow.closedLaw_of_noMemory._proof_1_4
#print axioms Obelisk.WaveToFlow.closedLaw_zero
#print axioms Obelisk.WaveToFlow.closedLaw_zero._proof_1_1
#print axioms Obelisk.WaveToFlow.closedLaw_zero_not_noMemory
#print axioms Obelisk.WaveToFlow.end_keeps
#print axioms Obelisk.WaveToFlow.end_keeps._proof_1_1
#print axioms Obelisk.WaveToFlow.end_keeps._proof_1_2
#print axioms Obelisk.WaveToFlow.exp_step
#print axioms Obelisk.WaveToFlow.fieldTotal
#print axioms Obelisk.WaveToFlow.field_flow_settled_iff
#print axioms Obelisk.WaveToFlow.field_nm_balanced
#print axioms Obelisk.WaveToFlow.field_nm_balanced_exp_iff
#print axioms Obelisk.WaveToFlow.field_nm_balanced_exp_iff._proof_1_1
#print axioms Obelisk.WaveToFlow.field_nm_balanced_exp_iff._proof_1_2
#print axioms Obelisk.WaveToFlow.field_nm_balanced_exp_iff._proof_1_3
#print axioms Obelisk.WaveToFlow.field_nm_balanced_exp_iff._proof_1_6
#print axioms Obelisk.WaveToFlow.field_nm_chances
#print axioms Obelisk.WaveToFlow.field_nm_chances._simp_1_1
#print axioms Obelisk.WaveToFlow.field_nm_chances._simp_1_2
#print axioms Obelisk.WaveToFlow.field_nm_chances._simp_1_3
#print axioms Obelisk.WaveToFlow.field_nm_chances._simp_1_4
#print axioms Obelisk.WaveToFlow.field_nm_chances._simp_1_5
#print axioms Obelisk.WaveToFlow.field_nm_chances._simp_1_6
#print axioms Obelisk.WaveToFlow.field_nm_chances._simp_1_7
#print axioms Obelisk.WaveToFlow.field_nm_link
#print axioms Obelisk.WaveToFlow.field_nm_link._proof_1_1
#print axioms Obelisk.WaveToFlow.field_nm_pos
#print axioms Obelisk.WaveToFlow.flowStep_nm
#print axioms Obelisk.WaveToFlow.flowStep_nm._proof_1_2
#print axioms Obelisk.WaveToFlow.flowStep_nm._proof_1_3
#print axioms Obelisk.WaveToFlow.flowStep_nm._proof_1_4
#print axioms Obelisk.WaveToFlow.flowStep_nm._simp_1_1
#print axioms Obelisk.WaveToFlow.flowStep_offdiag
#print axioms Obelisk.WaveToFlow.flow_settled_iff
#print axioms Obelisk.WaveToFlow.lazyStep
#print axioms Obelisk.WaveToFlow.lazyStep.eq_1
#print axioms Obelisk.WaveToFlow.lazyWalk
#print axioms Obelisk.WaveToFlow.lazyWalk._f
#print axioms Obelisk.WaveToFlow.lazyWalk._sunfold
#print axioms Obelisk.WaveToFlow.lazyWalk._unsafe_rec
#print axioms Obelisk.WaveToFlow.lazyWalk.match_1
#print axioms Obelisk.WaveToFlow.lazy_tendsto
#print axioms Obelisk.WaveToFlow.lineLinks
#print axioms Obelisk.WaveToFlow.lineLinks.eq_1
#print axioms Obelisk.WaveToFlow.link_balanced
#print axioms Obelisk.WaveToFlow.link_balanced._proof_1_3
#print axioms Obelisk.WaveToFlow.link_balanced._proof_1_4
#print axioms Obelisk.WaveToFlow.link_balanced._proof_1_5
#print axioms Obelisk.WaveToFlow.link_balanced._proof_1_6
#print axioms Obelisk.WaveToFlow.memory_mix
#print axioms Obelisk.WaveToFlow.memory_mix_noMemory
#print axioms Obelisk.WaveToFlow.nmLaw
#print axioms Obelisk.WaveToFlow.nmLaw.eq_1
#print axioms Obelisk.WaveToFlow.nmProfile
#print axioms Obelisk.WaveToFlow.nmProfile_link
#print axioms Obelisk.WaveToFlow.nmProfile_link._simp_1_1
#print axioms Obelisk.WaveToFlow.nmProfile_link._simp_1_2
#print axioms Obelisk.WaveToFlow.nmProfile_link._simp_1_3
#print axioms Obelisk.WaveToFlow.nmProfile_link._simp_1_4
#print axioms Obelisk.WaveToFlow.nmProfile_link._simp_1_5
#print axioms Obelisk.WaveToFlow.nmProfile_link._simp_1_6
#print axioms Obelisk.WaveToFlow.nmProfile_link._simp_1_7
#print axioms Obelisk.WaveToFlow.nmProfile_pos
#print axioms Obelisk.WaveToFlow.nmProfile_pos._proof_1_1
#print axioms Obelisk.WaveToFlow.nmR
#print axioms Obelisk.WaveToFlow.nmR.eq_1
#print axioms Obelisk.WaveToFlow.nmR_in
#print axioms Obelisk.WaveToFlow.nmR_in._proof_1_2
#print axioms Obelisk.WaveToFlow.nmR_in._proof_1_5
#print axioms Obelisk.WaveToFlow.nmR_in._simp_1_3
#print axioms Obelisk.WaveToFlow.nmR_in._simp_1_4
#print axioms Obelisk.WaveToFlow.nmR_out
#print axioms Obelisk.WaveToFlow.nmR_out._proof_1_3
#print axioms Obelisk.WaveToFlow.nmR_out._proof_1_5
#print axioms Obelisk.WaveToFlow.nmR_out._simp_1_2
#print axioms Obelisk.WaveToFlow.nmR_out._simp_1_4
#print axioms Obelisk.WaveToFlow.nmRate
#print axioms Obelisk.WaveToFlow.nmRate.eq_1
#print axioms Obelisk.WaveToFlow.nmRate_in
#print axioms Obelisk.WaveToFlow.nmRate_nonneg
#print axioms Obelisk.WaveToFlow.nmRate_out
#print axioms Obelisk.WaveToFlow.nm_balanced
#print axioms Obelisk.WaveToFlow.nm_connected
#print axioms Obelisk.WaveToFlow.nm_connected._proof_1_1
#print axioms Obelisk.WaveToFlow.nm_connected._proof_1_2
#print axioms Obelisk.WaveToFlow.nm_connected._proof_1_5
#print axioms Obelisk.WaveToFlow.nm_connected._proof_1_6
#print axioms Obelisk.WaveToFlow.nm_connected._proof_1_7
#print axioms Obelisk.WaveToFlow.nm_connected._proof_1_8
#print axioms Obelisk.WaveToFlow.nm_out_inner
#print axioms Obelisk.WaveToFlow.nm_out_inner._proof_1_1
#print axioms Obelisk.WaveToFlow.nm_out_last
#print axioms Obelisk.WaveToFlow.nm_out_le
#print axioms Obelisk.WaveToFlow.nm_out_zero
#print axioms Obelisk.WaveToFlow.noMemory_of_closedLaw
#print axioms Obelisk.WaveToFlow.noMemory_of_closedLaw._proof_1_1
#print axioms Obelisk.WaveToFlow.noMemory_of_closedLaw._proof_1_2
#print axioms Obelisk.WaveToFlow.noMemory_of_closedLaw._proof_1_3
#print axioms Obelisk.WaveToFlow.noMemory_of_closedLaw._proof_1_4
#print axioms Obelisk.WaveToFlow.noMemory_of_closedLaw._proof_1_5
#print axioms Obelisk.WaveToFlow.noMemory_of_closedLaw._proof_1_6
#print axioms Obelisk.WaveToFlow.noMemory_of_closedLaw._proof_1_7
#print axioms Obelisk.WaveToFlow.occ_lazyWalk_eq_flowRun
#print axioms Obelisk.WaveToFlow.occ_memory_mix
#print axioms Obelisk.WaveToFlow.occ_step_eq_flowStep
#print axioms Obelisk.WaveToFlow.occ_step_nm
#print axioms Obelisk.WaveToFlow.occ_step_nm._proof_1_1
#print axioms Obelisk.WaveToFlow.occ_step_nm._proof_1_2
#print axioms Obelisk.WaveToFlow.occ_walk_eq_flowRun
#print axioms Obelisk.WaveToFlow.odds_nm
#print axioms Obelisk.WaveToFlow.parity_alternates
#print axioms Obelisk.WaveToFlow.parity_alternates._proof_1_1
#print axioms Obelisk.WaveToFlow.parity_alternates._proof_1_2
#print axioms Obelisk.WaveToFlow.parity_alternates._proof_1_3
#print axioms Obelisk.WaveToFlow.parity_alternates._proof_1_4
#print axioms Obelisk.WaveToFlow.parity_not_tendsto
#print axioms Obelisk.WaveToFlow.parity_not_tendsto._proof_1_1
#print axioms Obelisk.WaveToFlow.parity_not_tendsto._proof_1_4
#print axioms Obelisk.WaveToFlow.parity_not_tendsto._proof_1_5
#print axioms Obelisk.WaveToFlow.parity_not_tendsto._proof_1_6
#print axioms Obelisk.WaveToFlow.parity_not_tendsto._proof_1_7
#print axioms Obelisk.WaveToFlow.parity_not_tendsto._proof_1_8
#print axioms Obelisk.WaveToFlow.parity_not_tendsto._proof_1_9
#print axioms Obelisk.WaveToFlow.parity_not_tendsto._simp_1_2
#print axioms Obelisk.WaveToFlow.parity_not_tendsto._simp_1_3
#print axioms Obelisk.WaveToFlow.settled_occ_eq_profile
#print axioms Obelisk.WaveToFlow.settled_occ_eq_profile._simp_1_1
#print axioms Obelisk.WaveToFlow.settled_occ_eq_profile._simp_1_2
#print axioms Obelisk.WaveToFlow.settled_occ_eq_profile._simp_1_3
#print axioms Obelisk.WaveToFlow.settled_occ_eq_profile._simp_1_4
#print axioms Obelisk.WaveToFlow.settled_occ_eq_profile._simp_1_5
#print axioms Obelisk.WaveToFlow.settled_occ_eq_profile._simp_1_6
#print axioms Obelisk.WaveToFlow.settled_occ_eq_profile._simp_1_7
#print axioms Obelisk.WaveToFlow.step_mix
#print axioms Obelisk.WaveToFlow.straight_field_drift
#print axioms Obelisk.WaveToFlow.straight_field_drift._proof_1_4
#print axioms Obelisk.WaveToFlow.straight_field_drift._proof_1_5
#print axioms Obelisk.WaveToFlow.straight_field_drift._proof_1_6
#print axioms Obelisk.WaveToFlow.turnL_nm
#print axioms Obelisk.WaveToFlow.turnR_nm
#print axioms Obelisk.WaveToFlow.turn_split
#print axioms Obelisk.WaveToFlow.two_places_settle
#print axioms Obelisk.WaveToFlow.two_places_settle._simp_1_2
#print axioms Obelisk.WaveToFlow.uniform_closed_iff
#print axioms Obelisk.WaveToFlow.uniform_mix
#print axioms Obelisk.WaveToFlow.lazyWalk.eq_def
