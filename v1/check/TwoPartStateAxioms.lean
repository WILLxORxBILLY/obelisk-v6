import Obelisk.TwoPartState

-- Session 62d1a55c, 2026-11-11, no tracker issue (Will's rules for this line of work do not use
-- the tracker; the brief says so). Kernel axioms for the two-part state, fall-off field and
-- back-action encoding (records/runs/20261111-two-part-state/). Every definition in the module is
-- an ADDED candidate encoding and adopts nothing. Every declaration the module adds to the
-- environment is listed, from an environment scan of the module (structure auxiliaries and
-- generated equation lemmas included). Three private match auxiliaries of `lawRun`
-- (`_private...lawRun.match_1.{eq_1,eq_2,splitter}`) cannot be named here; `lawRun` and its
-- equation lemmas, which use them, are listed. Expected: only propext, Classical.choice,
-- Quot.sound (or none).
set_option linter.auxLemma false

#print axioms Obelisk.TwoPartState.Decays
#print axioms Obelisk.TwoPartState.ExcitedWithoutBound
#print axioms Obelisk.TwoPartState.FollowsLaw
#print axioms Obelisk.TwoPartState.FollowsMemoryless
#print axioms Obelisk.TwoPartState.JFar
#print axioms Obelisk.TwoPartState.JFar._proof_1
#print axioms Obelisk.TwoPartState.JFar._proof_2
#print axioms Obelisk.TwoPartState.JFar._proof_3
#print axioms Obelisk.TwoPartState.JFar.eq_1
#print axioms Obelisk.TwoPartState.JNear
#print axioms Obelisk.TwoPartState.JNear._proof_1
#print axioms Obelisk.TwoPartState.JNear.eq_1
#print axioms Obelisk.TwoPartState.TwoPart
#print axioms Obelisk.TwoPartState.TwoPart._sizeOf_1
#print axioms Obelisk.TwoPartState.TwoPart._sizeOf_inst
#print axioms Obelisk.TwoPartState.TwoPart.casesOn
#print axioms Obelisk.TwoPartState.TwoPart.ctorIdx
#print axioms Obelisk.TwoPartState.TwoPart.fast
#print axioms Obelisk.TwoPartState.TwoPart.last
#print axioms Obelisk.TwoPartState.TwoPart.mk
#print axioms Obelisk.TwoPartState.TwoPart.mk._flat_ctor
#print axioms Obelisk.TwoPartState.TwoPart.mk.inj
#print axioms Obelisk.TwoPartState.TwoPart.mk.injEq
#print axioms Obelisk.TwoPartState.TwoPart.mk.noConfusion
#print axioms Obelisk.TwoPartState.TwoPart.mk.sizeOf_spec
#print axioms Obelisk.TwoPartState.TwoPart.noConfusion
#print axioms Obelisk.TwoPartState.TwoPart.noConfusionType
#print axioms Obelisk.TwoPartState.TwoPart.rec
#print axioms Obelisk.TwoPartState.TwoPart.recOn
#print axioms Obelisk.TwoPartState.Updates
#print axioms Obelisk.TwoPartState.UpdatesLasting
#print axioms Obelisk.TwoPartState.backAction_parts_lookalikes
#print axioms Obelisk.TwoPartState.backSys
#print axioms Obelisk.TwoPartState.excitation_change_is_update
#print axioms Obelisk.TwoPartState.excited_without_updating
#print axioms Obelisk.TwoPartState.excited_without_updating._proof_1_1
#print axioms Obelisk.TwoPartState.falloffGen
#print axioms Obelisk.TwoPartState.falloffGen.eq_1
#print axioms Obelisk.TwoPartState.falloffGen_append
#print axioms Obelisk.TwoPartState.falloff_IAxis_p0
#print axioms Obelisk.TwoPartState.falloff_ISym_p0
#print axioms Obelisk.TwoPartState.falloff_JFar_p0
#print axioms Obelisk.TwoPartState.falloff_JNear_p0
#print axioms Obelisk.TwoPartState.falls_off
#print axioms Obelisk.TwoPartState.falls_off_field
#print axioms Obelisk.TwoPartState.fast_driven
#print axioms Obelisk.TwoPartState.fast_same
#print axioms Obelisk.TwoPartState.followsResponse_iff_law
#print axioms Obelisk.TwoPartState.gate_can_open
#print axioms Obelisk.TwoPartState.gate_shut_lasting_constant
#print axioms Obelisk.TwoPartState.growing
#print axioms Obelisk.TwoPartState.invSq
#print axioms Obelisk.TwoPartState.invSq.eq_1
#print axioms Obelisk.TwoPartState.invSq_decays
#print axioms Obelisk.TwoPartState.invSq_decays._simp_1_1
#print axioms Obelisk.TwoPartState.kernelGen_unit
#print axioms Obelisk.TwoPartState.last_of_gate_shut
#print axioms Obelisk.TwoPartState.lawRun
#print axioms Obelisk.TwoPartState.lawRun._f
#print axioms Obelisk.TwoPartState.lawRun._sunfold
#print axioms Obelisk.TwoPartState.lawRun._unsafe_rec
#print axioms Obelisk.TwoPartState.lawRun.eq_1
#print axioms Obelisk.TwoPartState.lawRun.eq_2
#print axioms Obelisk.TwoPartState.lawRun.eq_def
#print axioms Obelisk.TwoPartState.lawRun.match_1
#print axioms Obelisk.TwoPartState.lawRun_follows
#print axioms Obelisk.TwoPartState.lookalike_differ_elsewhere
#print axioms Obelisk.TwoPartState.lookalike_on_lattice
#print axioms Obelisk.TwoPartState.memoryless_driven_updates
#print axioms Obelisk.TwoPartState.memoryless_driven_updates._proof_1_1
#print axioms Obelisk.TwoPartState.memoryless_no_priors
#print axioms Obelisk.TwoPartState.never_updates_const
#print axioms Obelisk.TwoPartState.no_trace
#print axioms Obelisk.TwoPartState.oneWaySys
#print axioms Obelisk.TwoPartState.oneWay_lookalike_instance
#print axioms Obelisk.TwoPartState.oneWay_lookalike_same_history
#print axioms Obelisk.TwoPartState.one_part_excited_updates
#print axioms Obelisk.TwoPartState.one_part_same_excitation_same_updates
#print axioms Obelisk.TwoPartState.one_part_update_iff
#print axioms Obelisk.TwoPartState.outside_tells_apart
#print axioms Obelisk.TwoPartState.p0
#print axioms Obelisk.TwoPartState.p0_eq
#print axioms Obelisk.TwoPartState.qAxis_eq
#print axioms Obelisk.TwoPartState.registering_driven_updates
#print axioms Obelisk.TwoPartState.registering_driven_updates._proof_1_1
#print axioms Obelisk.TwoPartState.same_excitation_different_updates
#print axioms Obelisk.TwoPartState.same_wsum_different_fields
#print axioms Obelisk.TwoPartState.sep
#print axioms Obelisk.TwoPartState.sepKernel
#print axioms Obelisk.TwoPartState.sepKernel.eq_1
#print axioms Obelisk.TwoPartState.sepKernel_invSq
#print axioms Obelisk.TwoPartState.sepSq
#print axioms Obelisk.TwoPartState.sepSq.eq_1
#print axioms Obelisk.TwoPartState.sepSq_line
#print axioms Obelisk.TwoPartState.sepSq_nonneg
#print axioms Obelisk.TwoPartState.sep_nonneg
#print axioms Obelisk.TwoPartState.sep_sq
#print axioms Obelisk.TwoPartState.totalWeight
#print axioms Obelisk.TwoPartState.totalWeight.eq_1
#print axioms Obelisk.TwoPartState.totalWeight_ISym_IAxis
#print axioms Obelisk.TwoPartState.twoPartStep
#print axioms Obelisk.TwoPartState.twoPartStep.eq_1
#print axioms Obelisk.TwoPartState.wRun
#print axioms Obelisk.TwoPartState.wRun.eq_1
#print axioms Obelisk.TwoPartState.wRun_fast
#print axioms Obelisk.TwoPartState.wRun_fast_nonneg
#print axioms Obelisk.TwoPartState.wRun_last_zero
#print axioms Obelisk.TwoPartState.wStep
#print axioms Obelisk.TwoPartState.wStep.eq_1
#print axioms Obelisk.TwoPartState.witness_not_one_part
#print axioms Obelisk.TwoPartState.wsum
#print axioms Obelisk.TwoPartState.wsum.eq_1
#print axioms Obelisk.TwoPartState.wsum_IAxis
#print axioms Obelisk.TwoPartState.wsum_ISym
