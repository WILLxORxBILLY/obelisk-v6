import Obelisk.SignalNoise

-- Session 62d1a55c, 2026-11-10, no tracker issue. Kernel axioms for "the same signal every time
-- carries no information" (records/runs/20261110-thread-into-lean/noise-RESULTS.md). Every
-- declaration the module adds is listed, including the ones Lean generates (equation lemmas,
-- matchers), from an environment scan of the module (non-internal names under
-- Obelisk.SignalNoise). ADDED candidate encoding and its consequences; adopts nothing.
-- Expected: only propext, Classical.choice, Quot.sound (or none).
#print axioms Obelisk.SignalNoise.Distinguishes
#print axioms Obelisk.SignalNoise.FollowsSignal
#print axioms Obelisk.SignalNoise.TimeConstant
#print axioms Obelisk.SignalNoise.TimeConstant.eq_const
#print axioms Obelisk.SignalNoise.const_channel_no_information
#print axioms Obelisk.SignalNoise.const_history_indepFun
#print axioms Obelisk.SignalNoise.const_receiver_indepFun
#print axioms Obelisk.SignalNoise.copySF
#print axioms Obelisk.SignalNoise.copy_pair
#print axioms Obelisk.SignalNoise.distinguishes_first_ne
#print axioms Obelisk.SignalNoise.enc_ne_of_tracks
#print axioms Obelisk.SignalNoise.excitation_strictMono_amp
#print axioms Obelisk.SignalNoise.exists_receiver_iff
#print axioms Obelisk.SignalNoise.exists_receiver_iff.match_1_1
#print axioms Obelisk.SignalNoise.exists_sig_ne_of_recvRun_ne
#print axioms Obelisk.SignalNoise.frozenSF
#print axioms Obelisk.SignalNoise.gated_run_indep_of_version
#print axioms Obelisk.SignalNoise.held_eq_recvRun
#print axioms Obelisk.SignalNoise.held_indep_of_sender
#print axioms Obelisk.SignalNoise.held_tracks_needs_varying_channel
#print axioms Obelisk.SignalNoise.noiseAmp
#print axioms Obelisk.SignalNoise.noiseAmp.eq_1
#print axioms Obelisk.SignalNoise.noiseBase
#print axioms Obelisk.SignalNoise.noiseBase.eq_1
#print axioms Obelisk.SignalNoise.noiseInputs
#print axioms Obelisk.SignalNoise.noiseInputs.eq_1
#print axioms Obelisk.SignalNoise.noiseInputs_E
#print axioms Obelisk.SignalNoise.noiseInputs_admissible
#print axioms Obelisk.SignalNoise.noiseInputs_eq
#print axioms Obelisk.SignalNoise.noise_excites_opens_moves
#print axioms Obelisk.SignalNoise.noise_piNext
#print axioms Obelisk.SignalNoise.noise_pi_eq
#print axioms Obelisk.SignalNoise.not_distinguishes_const
#print axioms Obelisk.SignalNoise.not_distinguishes_of_eq
#print axioms Obelisk.SignalNoise.posterior
#print axioms Obelisk.SignalNoise.posterior.eq_1
#print axioms Obelisk.SignalNoise.posterior_eq_prior
#print axioms Obelisk.SignalNoise.posterior_eq_prior_det
#print axioms Obelisk.SignalNoise.posterior_moves_example
#print axioms Obelisk.SignalNoise.quiet_pair
#print axioms Obelisk.SignalNoise.receiver_factors_first
#print axioms Obelisk.SignalNoise.receiver_indepFun
#print axioms Obelisk.SignalNoise.recvRun
#print axioms Obelisk.SignalNoise.recvRun.eq_1
#print axioms Obelisk.SignalNoise.recvRun.eq_2
#print axioms Obelisk.SignalNoise.recvRun.eq_def
#print axioms Obelisk.SignalNoise.recvRun.match_1
#print axioms Obelisk.SignalNoise.recvRun_congr
#print axioms Obelisk.SignalNoise.recvRun_indep_of_version
#print axioms Obelisk.SignalNoise.recvRun_timeConstant_hides
#print axioms Obelisk.SignalNoise.signalInputs
#print axioms Obelisk.SignalNoise.signalInputs.eq_1
#print axioms Obelisk.SignalNoise.signalInputs_eq_of_const
#print axioms Obelisk.SignalNoise.timeConstant_can_distinguish
#print axioms Obelisk.SignalNoise.timeConstant_hides_change
