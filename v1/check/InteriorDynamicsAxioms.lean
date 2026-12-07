import Obelisk.InteriorDynamics

-- Session 62d1a55c, 2026-11-11, no tracker issue (Will's rules for this line of work do not use
-- the tracker; the brief says so). Kernel axioms for the interior-dynamics candidate encodings
-- (records/runs/20261111-interior-dynamics/). Every definition in the module is an ADDED
-- candidate encoding and adopts nothing. Every declaration the module adds to the environment is
-- listed, from an environment scan of the module (generated auxiliaries and equation lemmas
-- included, among them four equation lemmas of ConeField.coupledRun and ConeField.readResp that
-- Lean generated on first use in this module). Three private match auxiliaries of
-- ConeField.responseRun (`_private...responseRun.match_1.{eq_1,eq_2,splitter}`) cannot be named
-- here; `responseRun` is not redefined here. Expected: only propext, Classical.choice,
-- Quot.sound (or none).
set_option linter.auxLemma false

#print axioms Obelisk.ConeField.coupledRun.eq_1
#print axioms Obelisk.ConeField.coupledRun.eq_2
#print axioms Obelisk.ConeField.coupledRun.eq_def
#print axioms Obelisk.ConeField.readResp.eq_1
#print axioms Obelisk.InteriorDynamics.A_untouched
#print axioms Obelisk.InteriorDynamics.Accretes
#print axioms Obelisk.InteriorDynamics.DoorShut
#print axioms Obelisk.InteriorDynamics.Line15
#print axioms Obelisk.InteriorDynamics.Memoryless
#print axioms Obelisk.InteriorDynamics.Settled
#print axioms Obelisk.InteriorDynamics.WeakLoop
#print axioms Obelisk.InteriorDynamics.accretion_falloff_monotone
#print axioms Obelisk.InteriorDynamics.accretion_field_monotone
#print axioms Obelisk.InteriorDynamics.accretion_total_monotone
#print axioms Obelisk.InteriorDynamics.chargeStep
#print axioms Obelisk.InteriorDynamics.chargeStep._proof_1
#print axioms Obelisk.InteriorDynamics.chargeStep.eq_1
#print axioms Obelisk.InteriorDynamics.charge_iterate
#print axioms Obelisk.InteriorDynamics.cone_untouched
#print axioms Obelisk.InteriorDynamics.content_reading_iff
#print axioms Obelisk.InteriorDynamics.coupledRun_eq_iterate
#print axioms Obelisk.InteriorDynamics.coupledStep
#print axioms Obelisk.InteriorDynamics.coupledStep.eq_1
#print axioms Obelisk.InteriorDynamics.decaySys
#print axioms Obelisk.InteriorDynamics.decaySys._proof_1
#print axioms Obelisk.InteriorDynamics.decaySys.eq_1
#print axioms Obelisk.InteriorDynamics.decay_not_ratchet
#print axioms Obelisk.InteriorDynamics.dist_unit_fun
#print axioms Obelisk.InteriorDynamics.doorOpen_field_moves
#print axioms Obelisk.InteriorDynamics.doorShut_field_const
#print axioms Obelisk.InteriorDynamics.doorShut_innards_const
#print axioms Obelisk.InteriorDynamics.doorShut_state
#print axioms Obelisk.InteriorDynamics.dormancy_needs_memory
#print axioms Obelisk.InteriorDynamics.fading_memory
#print axioms Obelisk.InteriorDynamics.falloff_reweight_p0
#print axioms Obelisk.InteriorDynamics.hiddenStep
#print axioms Obelisk.InteriorDynamics.hiddenStep.eq_1
#print axioms Obelisk.InteriorDynamics.hidden_quiet
#print axioms Obelisk.InteriorDynamics.hidden_quiet._proof_1_1
#print axioms Obelisk.InteriorDynamics.hidden_quiet._proof_1_4
#print axioms Obelisk.InteriorDynamics.hidden_response
#print axioms Obelisk.InteriorDynamics.k45
#print axioms Obelisk.InteriorDynamics.k45._proof_1
#print axioms Obelisk.InteriorDynamics.k45._proof_2
#print axioms Obelisk.InteriorDynamics.k45._proof_3
#print axioms Obelisk.InteriorDynamics.k45_coe
#print axioms Obelisk.InteriorDynamics.line15_iff_injective
#print axioms Obelisk.InteriorDynamics.lockStep
#print axioms Obelisk.InteriorDynamics.lockStep.eq_1
#print axioms Obelisk.InteriorDynamics.lock_in
#print axioms Obelisk.InteriorDynamics.memoryStep
#print axioms Obelisk.InteriorDynamics.memoryStep.eq_1
#print axioms Obelisk.InteriorDynamics.memory_iterate
#print axioms Obelisk.InteriorDynamics.memoryless_no_dormancy
#print axioms Obelisk.InteriorDynamics.one_direction_allows_motion
#print axioms Obelisk.InteriorDynamics.quietThen
#print axioms Obelisk.InteriorDynamics.quietThen.eq_1
#print axioms Obelisk.InteriorDynamics.recovery
#print axioms Obelisk.InteriorDynamics.recoveryStep
#print axioms Obelisk.InteriorDynamics.recoveryStep._proof_1
#print axioms Obelisk.InteriorDynamics.recoveryStep.eq_1
#print axioms Obelisk.InteriorDynamics.recovery_iterate
#print axioms Obelisk.InteriorDynamics.region_reading_fails
#print axioms Obelisk.InteriorDynamics.region_reading_fails'
#print axioms Obelisk.InteriorDynamics.responseAfter
#print axioms Obelisk.InteriorDynamics.scalarLoop
#print axioms Obelisk.InteriorDynamics.scalarLoop.eq_1
#print axioms Obelisk.InteriorDynamics.scalarLoop_example_settled
#print axioms Obelisk.InteriorDynamics.scalarLoop_settled
#print axioms Obelisk.InteriorDynamics.scalarLoop_step
#print axioms Obelisk.InteriorDynamics.scalarLoop_weak
#print axioms Obelisk.InteriorDynamics.settledState
#print axioms Obelisk.InteriorDynamics.settledState._proof_1
#print axioms Obelisk.InteriorDynamics.settledState._proof_2
#print axioms Obelisk.InteriorDynamics.settledState.congr_simp
#print axioms Obelisk.InteriorDynamics.stepWithA
#print axioms Obelisk.InteriorDynamics.stored_charge
#print axioms Obelisk.InteriorDynamics.weakLoop_converges
#print axioms Obelisk.InteriorDynamics.weakLoop_perturb_return
#print axioms Obelisk.InteriorDynamics.weakLoop_settled
#print axioms Obelisk.InteriorDynamics.weakLoop_unique_settled
#print axioms Obelisk.InteriorDynamics.witnesses_carry_state
