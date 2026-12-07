import Obelisk.VersionReadings2

-- Factspace-version research, round 2, session 62d1a55c, 2026-11-10, no tracker issue (Will's rules
-- for this work do not use the tracker). Kernel axioms for the readings round 1 left out: agent
-- target (A), dormant target (B), constraint (C), who can persuade whom (D), top of a ranking (E)
-- (records/runs/20261110-factspace-version-research/lean-round2.md). Every public declaration the
-- module adds is listed, including the ones Lean generates, from an environment scan of the module.
-- Four compiler-generated private declarations (the match lemmas of `mHeld`) cannot be named in
-- `#print axioms`; the scan at the end covers every constant of the module, private ones included.
-- ADDED candidate encodings and their consequences; adopts nothing, selects no reading and no
-- drawing. Expected: only propext, Classical.choice, Quot.sound (or none).

-- Some listed names are auto-generated auxiliary declarations; listing them is the point here.
set_option linter.auxLemma false

#print axioms Obelisk.Factspace.StaleFactspace.mk.congr_simp
#print axioms Obelisk.Factspace.StaleFactspace.transport.eq_1
#print axioms Obelisk.VersionCandidates.wSF.eq_1
#print axioms Obelisk.VersionReadings2.AgentVersions
#print axioms Obelisk.VersionReadings2.AgentVersions._sizeOf_1
#print axioms Obelisk.VersionReadings2.AgentVersions._sizeOf_inst
#print axioms Obelisk.VersionReadings2.AgentVersions.aheld
#print axioms Obelisk.VersionReadings2.AgentVersions.aheld_eq_start
#print axioms Obelisk.VersionReadings2.AgentVersions.aheld_le_cur
#print axioms Obelisk.VersionReadings2.AgentVersions.alaw
#print axioms Obelisk.VersionReadings2.AgentVersions.apersuaded
#print axioms Obelisk.VersionReadings2.AgentVersions.casesOn
#print axioms Obelisk.VersionReadings2.AgentVersions.ctorIdx
#print axioms Obelisk.VersionReadings2.AgentVersions.mk
#print axioms Obelisk.VersionReadings2.AgentVersions.mk._flat_ctor
#print axioms Obelisk.VersionReadings2.AgentVersions.mk.inj
#print axioms Obelisk.VersionReadings2.AgentVersions.mk.injEq
#print axioms Obelisk.VersionReadings2.AgentVersions.mk.noConfusion
#print axioms Obelisk.VersionReadings2.AgentVersions.mk.sizeOf_spec
#print axioms Obelisk.VersionReadings2.AgentVersions.noConfusion
#print axioms Obelisk.VersionReadings2.AgentVersions.noConfusionType
#print axioms Obelisk.VersionReadings2.AgentVersions.rec
#print axioms Obelisk.VersionReadings2.AgentVersions.recOn
#print axioms Obelisk.VersionReadings2.Confidence
#print axioms Obelisk.VersionReadings2.Confidence._sizeOf_1
#print axioms Obelisk.VersionReadings2.Confidence._sizeOf_inst
#print axioms Obelisk.VersionReadings2.Confidence.adopt
#print axioms Obelisk.VersionReadings2.Confidence.all_stale
#print axioms Obelisk.VersionReadings2.Confidence.all_stale._proof_1_1
#print axioms Obelisk.VersionReadings2.Confidence.casesOn
#print axioms Obelisk.VersionReadings2.Confidence.ctorIdx
#print axioms Obelisk.VersionReadings2.Confidence.gap_persists
#print axioms Obelisk.VersionReadings2.Confidence.gap_persists._proof_1_1
#print axioms Obelisk.VersionReadings2.Confidence.gap_persists._proof_1_2
#print axioms Obelisk.VersionReadings2.Confidence.held_from
#print axioms Obelisk.VersionReadings2.Confidence.mk
#print axioms Obelisk.VersionReadings2.Confidence.mk._flat_ctor
#print axioms Obelisk.VersionReadings2.Confidence.mk.inj
#print axioms Obelisk.VersionReadings2.Confidence.mk.injEq
#print axioms Obelisk.VersionReadings2.Confidence.mk.noConfusion
#print axioms Obelisk.VersionReadings2.Confidence.mk.sizeOf_spec
#print axioms Obelisk.VersionReadings2.Confidence.near
#print axioms Obelisk.VersionReadings2.Confidence.noConfusion
#print axioms Obelisk.VersionReadings2.Confidence.noConfusionType
#print axioms Obelisk.VersionReadings2.Confidence.persuades
#print axioms Obelisk.VersionReadings2.Confidence.rec
#print axioms Obelisk.VersionReadings2.Confidence.recOn
#print axioms Obelisk.VersionReadings2.Confidence.sound
#print axioms Obelisk.VersionReadings2.Confidence.split_never_merges
#print axioms Obelisk.VersionReadings2.Confidence.split_never_merges._proof_1_1
#print axioms Obelisk.VersionReadings2.Engaged
#print axioms Obelisk.VersionReadings2.FollowsAgents
#print axioms Obelisk.VersionReadings2.FollowsAgents.mem_present
#print axioms Obelisk.VersionReadings2.FollowsAgents.place_succ
#print axioms Obelisk.VersionReadings2.FollowsAgents.present_eq
#print axioms Obelisk.VersionReadings2.FollowsConstraint
#print axioms Obelisk.VersionReadings2.FollowsDormant
#print axioms Obelisk.VersionReadings2.FollowsDormant.mem_present
#print axioms Obelisk.VersionReadings2.FollowsDormant.present_eq
#print axioms Obelisk.VersionReadings2.FollowsPrevail
#print axioms Obelisk.VersionReadings2.FollowsPrevail.toAgents
#print axioms Obelisk.VersionReadings2.FollowsRankTop
#print axioms Obelisk.VersionReadings2.Near
#print axioms Obelisk.VersionReadings2.SolelyMovedBy
#print axioms Obelisk.VersionReadings2.agentSrc
#print axioms Obelisk.VersionReadings2.agent_can_raise
#print axioms Obelisk.VersionReadings2.agent_cohort_converges
#print axioms Obelisk.VersionReadings2.cP
#print axioms Obelisk.VersionReadings2.cP._proof_1
#print axioms Obelisk.VersionReadings2.cP._proof_2
#print axioms Obelisk.VersionReadings2.cP.eq_1
#print axioms Obelisk.VersionReadings2.cP_departure
#print axioms Obelisk.VersionReadings2.cP_isCell
#print axioms Obelisk.VersionReadings2.cRun
#print axioms Obelisk.VersionReadings2.cRun._proof_1
#print axioms Obelisk.VersionReadings2.cRun_common
#print axioms Obelisk.VersionReadings2.cRun_floor
#print axioms Obelisk.VersionReadings2.cRun_follows
#print axioms Obelisk.VersionReadings2.cSF
#print axioms Obelisk.VersionReadings2.cSF.eq_1
#print axioms Obelisk.VersionReadings2.cellSrc
#print axioms Obelisk.VersionReadings2.cellSrc_iff_followsAim
#print axioms Obelisk.VersionReadings2.cfAV
#print axioms Obelisk.VersionReadings2.cfAV._proof_1
#print axioms Obelisk.VersionReadings2.cfAV._proof_2
#print axioms Obelisk.VersionReadings2.cfLow
#print axioms Obelisk.VersionReadings2.cfLow._proof_1
#print axioms Obelisk.VersionReadings2.cfLow._proof_2
#print axioms Obelisk.VersionReadings2.cfLow._proof_3
#print axioms Obelisk.VersionReadings2.cfLow._proof_4
#print axioms Obelisk.VersionReadings2.cfLow.eq_1
#print axioms Obelisk.VersionReadings2.cfLow_isCell
#print axioms Obelisk.VersionReadings2.cfMoves
#print axioms Obelisk.VersionReadings2.cfPat
#print axioms Obelisk.VersionReadings2.cfPat_isCell
#print axioms Obelisk.VersionReadings2.cfRun
#print axioms Obelisk.VersionReadings2.cfRun._proof_1
#print axioms Obelisk.VersionReadings2.cfRun._proof_2
#print axioms Obelisk.VersionReadings2.cf_not_solely
#print axioms Obelisk.VersionReadings2.clipBy
#print axioms Obelisk.VersionReadings2.clipBy_at_floor
#print axioms Obelisk.VersionReadings2.clipBy_departure
#print axioms Obelisk.VersionReadings2.clipDep
#print axioms Obelisk.VersionReadings2.clipDep_le
#print axioms Obelisk.VersionReadings2.clipDep_nonneg
#print axioms Obelisk.VersionReadings2.clipRate
#print axioms Obelisk.VersionReadings2.clipRate_mem
#print axioms Obelisk.VersionReadings2.conflict_underdetermined
#print axioms Obelisk.VersionReadings2.constraint_current_stalls
#print axioms Obelisk.VersionReadings2.constraint_departure_le
#print axioms Obelisk.VersionReadings2.constraint_departure_succ
#print axioms Obelisk.VersionReadings2.constraint_floor_holds
#print axioms Obelisk.VersionReadings2.constraint_not_enter
#print axioms Obelisk.VersionReadings2.constraint_not_enter._simp_1_2
#print axioms Obelisk.VersionReadings2.constraint_open_tendsto
#print axioms Obelisk.VersionReadings2.constraint_place_succ
#print axioms Obelisk.VersionReadings2.constraint_stale_stalls
#print axioms Obelisk.VersionReadings2.constraint_stays
#print axioms Obelisk.VersionReadings2.constraint_volume_le
#print axioms Obelisk.VersionReadings2.dormant_can_raise
#print axioms Obelisk.VersionReadings2.dormant_converges
#print axioms Obelisk.VersionReadings2.dormant_converges._proof_1_1
#print axioms Obelisk.VersionReadings2.dormant_converges._proof_1_2
#print axioms Obelisk.VersionReadings2.dormant_iff_slide
#print axioms Obelisk.VersionReadings2.dormant_iff_slide.match_1_1
#print axioms Obelisk.VersionReadings2.dormant_part
#print axioms Obelisk.VersionReadings2.dormant_same_until
#print axioms Obelisk.VersionReadings2.dormant_same_until._proof_1_3
#print axioms Obelisk.VersionReadings2.dormant_same_until._proof_1_4
#print axioms Obelisk.VersionReadings2.dormant_same_until.match_1_1
#print axioms Obelisk.VersionReadings2.dormant_volume_le_of_undisturbed
#print axioms Obelisk.VersionReadings2.excluded
#print axioms Obelisk.VersionReadings2.excluded.eq_1
#print axioms Obelisk.VersionReadings2.exists_rankTop_run
#print axioms Obelisk.VersionReadings2.hMv
#print axioms Obelisk.VersionReadings2.hMv.eq_1
#print axioms Obelisk.VersionReadings2.hMv_isCell
#print axioms Obelisk.VersionReadings2.mConf
#print axioms Obelisk.VersionReadings2.mConf._proof_1
#print axioms Obelisk.VersionReadings2.mConf._proof_2
#print axioms Obelisk.VersionReadings2.mConf._proof_3
#print axioms Obelisk.VersionReadings2.mHeld
#print axioms Obelisk.VersionReadings2.mHeld.eq_1
#print axioms Obelisk.VersionReadings2.mHeld.eq_2
#print axioms Obelisk.VersionReadings2.mHeld.eq_3
#print axioms Obelisk.VersionReadings2.mHeld.match_1
#print axioms Obelisk.VersionReadings2.mSF
#print axioms Obelisk.VersionReadings2.mSF._proof_1
#print axioms Obelisk.VersionReadings2.mSF._proof_2
#print axioms Obelisk.VersionReadings2.mSF._proof_3
#print axioms Obelisk.VersionReadings2.near_can_merge
#print axioms Obelisk.VersionReadings2.oneAgentAV
#print axioms Obelisk.VersionReadings2.oneAgentAV._proof_1
#print axioms Obelisk.VersionReadings2.oneAgentAV._proof_2
#print axioms Obelisk.VersionReadings2.outPlace
#print axioms Obelisk.VersionReadings2.outPlace._proof_1
#print axioms Obelisk.VersionReadings2.outPlace_departure
#print axioms Obelisk.VersionReadings2.outPlace_isCell
#print axioms Obelisk.VersionReadings2.rankTop_can_raise
#print axioms Obelisk.VersionReadings2.rankTop_outward
#print axioms Obelisk.VersionReadings2.rankTop_place_succ
#print axioms Obelisk.VersionReadings2.stepRun
#print axioms Obelisk.VersionReadings2.stepRun._proof_1
#print axioms Obelisk.VersionReadings2.stepRun._proof_2
#print axioms Obelisk.VersionReadings2.stepRunPlace
#print axioms Obelisk.VersionReadings2.stepRunPlace._f
#print axioms Obelisk.VersionReadings2.stepRunPlace._sunfold
#print axioms Obelisk.VersionReadings2.stepRunPlace._unsafe_rec
#print axioms Obelisk.VersionReadings2.stepRunPlace.match_1
#print axioms Obelisk.VersionReadings2.stepRunPlace_isCell
#print axioms Obelisk.VersionReadings2.toCoreAgents
#print axioms Obelisk.VersionReadings2.toCoreAgentsCell
#print axioms Obelisk.VersionReadings2.toCoreAgentsCell_target
#print axioms Obelisk.VersionReadings2.toCoreAgents_target
#print axioms Obelisk.VersionReadings2.wAim_held
#print axioms Obelisk.VersionReadings2.wDist
#print axioms Obelisk.VersionReadings2.wFloor
#print axioms Obelisk.VersionReadings2.wFloor.eq_1
#print axioms Obelisk.VersionReadings2.wRun_followsDormant
#print axioms Obelisk.VersionReadings2.wRun_rankTop
#print axioms Obelisk.VersionReadings2.wRun_true_place

-- Scan of every constant the module adds (private ones included): prints the count, the union of
-- the axioms they depend on, and any constant depending on an axiom outside the standard three.
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Obelisk.VersionReadings2 | throwError "module not found"
  let ok : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  let mut seen : NameSet := {}
  let mut bad : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    if env.getModuleIdxFor? n == some idx then
      count := count + 1
      let axs ← collectAxioms n
      for a in axs do
        seen := seen.insert a
        unless ok.contains a do bad := bad.push n
  IO.println s!"constants scanned: {count}"
  IO.println s!"axioms used (union): {seen.toList}"
  IO.println s!"constants with an axiom outside the standard three: {bad.toList}"
