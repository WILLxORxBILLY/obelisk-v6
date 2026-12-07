import Obelisk.StaleFactspace

-- Kernel axioms for the stale-factspace module (work item 4, session 62d1a55c, 2026-11-10, no
-- tracker issue; run folder records/runs/20261110-stale-factspace/). ADDED candidate encoding;
-- adopts nothing. Expected: only propext, Classical.choice, Quot.sound, or none.
#print axioms Obelisk.Factspace.StaleFactspace
#print axioms Obelisk.Factspace.StaleFactspace.mk
#print axioms Obelisk.Factspace.StaleFactspace.law
#print axioms Obelisk.Factspace.StaleFactspace.held_le_cur
#print axioms Obelisk.Factspace.StaleFactspace.cur_mono
#print axioms Obelisk.Factspace.StaleFactspace.held_succ_of_not_persuaded
#print axioms Obelisk.Factspace.StaleFactspace.held_eq_of_quiet
#print axioms Obelisk.Factspace.StaleFactspace.held_eq_start_of_never_persuaded
#print axioms Obelisk.Factspace.StaleFactspace.exists_persuaded_of_held_ne
#print axioms Obelisk.Factspace.StaleFactspace.staleness
#print axioms Obelisk.Factspace.StaleFactspace.staleness_add_held
#print axioms Obelisk.Factspace.StaleFactspace.staleness_eq_of_never_persuaded
#print axioms Obelisk.Factspace.StaleFactspace.staleness_unbounded_of_never_persuaded
#print axioms Obelisk.Factspace.StaleFactspace.staleness_mono_of_quiet
#print axioms Obelisk.Factspace.StaleFactspace.persuaded_of_staleness_drop
#print axioms Obelisk.Factspace.StaleFactspace.transport
#print axioms Obelisk.Factspace.StaleFactspace.transport_held
#print axioms Obelisk.Factspace.StaleFactspace.transport_persuaded
#print axioms Obelisk.Factspace.StaleFactspace.transport_cur
#print axioms Obelisk.Factspace.StaleFactspace.transport_version
#print axioms Obelisk.Factspace.frozenAt0
#print axioms Obelisk.Factspace.exists_over
#print axioms Obelisk.Factspace.persuasion_not_sufficient
#print axioms Obelisk.Factspace.olderVersionModel
#print axioms Obelisk.Factspace.older_version_allowed
#print axioms Obelisk.Factspace.basePlace
#print axioms Obelisk.Factspace.basePlace_outside
#print axioms Obelisk.Factspace.twoCells
#print axioms Obelisk.Factspace.twoCells_place_ne
#print axioms Obelisk.Factspace.twoCellsSF
#print axioms Obelisk.Factspace.twoCells_different_versions
#print axioms Obelisk.Factspace.twoCells_staleness

-- tracker #132, 2026-11-11 (agent-written; ratchet for the Claude Code session 62d1a55c): the
-- lines below complete this report from an environment scan of the module (every constant the
-- module adds to the environment: definitions, structure fields and auxiliaries, generated
-- equation lemmas). The lines above already named every theorem and lemma written in the source.
set_option linter.auxLemma false

#print axioms Obelisk.Factspace.StaleFactspace._sizeOf_1
#print axioms Obelisk.Factspace.StaleFactspace._sizeOf_inst
#print axioms Obelisk.Factspace.StaleFactspace.casesOn
#print axioms Obelisk.Factspace.StaleFactspace.ctorIdx
#print axioms Obelisk.Factspace.StaleFactspace.cur
#print axioms Obelisk.Factspace.StaleFactspace.held
#print axioms Obelisk.Factspace.StaleFactspace.mk._flat_ctor
#print axioms Obelisk.Factspace.StaleFactspace.mk.noConfusion
#print axioms Obelisk.Factspace.StaleFactspace.noConfusion
#print axioms Obelisk.Factspace.StaleFactspace.noConfusionType
#print axioms Obelisk.Factspace.StaleFactspace.persuaded
#print axioms Obelisk.Factspace.StaleFactspace.recOn
#print axioms Obelisk.Factspace.StaleFactspace.version
#print axioms Obelisk.Factspace.StaleFactspace.rec
#print axioms Obelisk.Factspace.StaleFactspace.held_eq_of_quiet._proof_1_1
#print axioms Obelisk.Factspace.StaleFactspace.held_eq_of_quiet._proof_1_2
#print axioms Obelisk.Factspace.StaleFactspace.mk.inj
#print axioms Obelisk.Factspace.StaleFactspace.mk.injEq
#print axioms Obelisk.Factspace.StaleFactspace.mk.sizeOf_spec
#print axioms Obelisk.Factspace.StaleFactspace.persuaded_of_staleness_drop._proof_1_1
#print axioms Obelisk.Factspace.StaleFactspace.persuaded_of_staleness_drop._proof_1_2
#print axioms Obelisk.Factspace.StaleFactspace.staleness_add_held._proof_1_1
#print axioms Obelisk.Factspace.StaleFactspace.staleness_mono_of_quiet._proof_1_1
#print axioms Obelisk.Factspace.StaleFactspace.staleness_unbounded_of_never_persuaded._proof_1_1
#print axioms Obelisk.Factspace.basePlace._proof_1
#print axioms Obelisk.Factspace.basePlace._proof_2
#print axioms Obelisk.Factspace.basePlace._proof_3
#print axioms Obelisk.Factspace.basePlace._proof_4
#print axioms Obelisk.Factspace.basePlace._proof_5
#print axioms Obelisk.Factspace.frozenAt0._proof_1
#print axioms Obelisk.Factspace.frozenAt0._proof_2
#print axioms Obelisk.Factspace.olderVersionModel._proof_1
#print axioms Obelisk.Factspace.olderVersionModel._proof_2
#print axioms Obelisk.Factspace.olderVersionModel._proof_3
#print axioms Obelisk.Factspace.olderVersionModel._proof_4
#print axioms Obelisk.Factspace.olderVersionModel._proof_5
#print axioms Obelisk.Factspace.twoCells._proof_1
#print axioms Obelisk.Factspace.twoCells._proof_2
#print axioms Obelisk.Factspace.twoCellsSF._proof_1
#print axioms Obelisk.Factspace.twoCellsSF._proof_2
#print axioms Obelisk.Factspace.twoCells_staleness._proof_1_1
#print axioms Obelisk.Factspace.twoCells_staleness._proof_1_2
