import Obelisk.MemoryDivide

-- Agent-written (Claude Code subagent alpha-trion for the session e13cf057, 2026-11-12),
-- tracker #179 (records/runs/20261112-memory-divide/RESULTS.md). Kernel axioms for the memory
-- example's divide: every solution of a one-place one-patch system in the box converges to a
-- resting state; for the memory family above the fold the lit starts are an upper set and open in
-- the box, the silent starts a lower set and open in the box; every continuous path from a silent
-- start to a lit start meets a start that ends at the middle state; two different starts never
-- meet; for C-049's worked example no two distinct ordered starts both end at the middle state, so
-- a non-decreasing path that never repeats a start meets the divide exactly once; and the same for
-- C-049's runs. Every definition in the module is an ADDED candidate encoding and adopts nothing.
-- Every declaration the module adds to the environment is listed, from an environment scan of the
-- module (proof auxiliaries and equation lemmas included; 40 declarations).
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false
#print axioms Obelisk.MemoryDivide.EndsAt
#print axioms Obelisk.MemoryDivide.EndsAt.tendsto
#print axioms Obelisk.MemoryDivide.EndsAt.unique
#print axioms Obelisk.MemoryDivide.antitoneOn_of_deriv_nonpos'
#print axioms Obelisk.MemoryDivide.c049_mid_coords
#print axioms Obelisk.MemoryDivide.c049_mid_not_twice
#print axioms Obelisk.MemoryDivide.c049_mid_not_twice'
#print axioms Obelisk.MemoryDivide.c049_path_exactly_once
#print axioms Obelisk.MemoryDivide.c049_run_converges
#print axioms Obelisk.MemoryDivide.c049_run_lit_open
#print axioms Obelisk.MemoryDivide.c049_run_lit_upper
#print axioms Obelisk.MemoryDivide.c049_run_mid_not_twice
#print axioms Obelisk.MemoryDivide.c049_run_silent_lower
#print axioms Obelisk.MemoryDivide.c049_run_silent_open
#print axioms Obelisk.MemoryDivide.c049_run_tendsto_iff
#print axioms Obelisk.MemoryDivide.c049_weighted_gap_rate
#print axioms Obelisk.MemoryDivide.c049_zMid_eq
#print axioms Obelisk.MemoryDivide.c049_zUp_eq
#print axioms Obelisk.MemoryDivide.c049_zero_eq
#print axioms Obelisk.MemoryDivide.const_sign
#print axioms Obelisk.MemoryDivide.fam_converges
#print axioms Obelisk.MemoryDivide.fam_fate
#print axioms Obelisk.MemoryDivide.field_flow_continuousOn
#print axioms Obelisk.MemoryDivide.flow_converges
#print axioms Obelisk.MemoryDivide.flow_ne_of_ne
#print axioms Obelisk.MemoryDivide.lit_open
#print axioms Obelisk.MemoryDivide.lit_upper
#print axioms Obelisk.MemoryDivide.mid_strict
#print axioms Obelisk.MemoryDivide.monotoneOn_of_deriv_nonneg'
#print axioms Obelisk.MemoryDivide.ofRun_tendsto_iff
#print axioms Obelisk.MemoryDivide.path_meets_mid
#print axioms Obelisk.MemoryDivide.path_pieces
#print axioms Obelisk.MemoryDivide.plainRest_strictMono
#print axioms Obelisk.MemoryDivide.rests_ne
#print axioms Obelisk.MemoryDivide.silent_lower
#print axioms Obelisk.MemoryDivide.silent_open
#print axioms Obelisk.MemoryDivide.tendsto_of_deriv_sign
#print axioms Obelisk.MemoryDivide.tendsto_of_shift
#print axioms Obelisk.WholeSystemRuns.zMid.congr_simp
#print axioms Obelisk.WholeSystemRuns.zUp.congr_simp
