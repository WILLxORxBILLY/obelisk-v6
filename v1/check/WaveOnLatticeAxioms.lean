import Obelisk.WaveOnLattice

-- Agent-written (Claude Code, alpha-trion, 2026-11-11), tracker #160
-- (records/runs/20261111-formal-edition/WaveOnLattice-RESULTS.md). Kernel axioms for the wave
-- reading of the cast: the lattice rule (W2), its continuous counterpart, and the two-heading
-- walk on a line (discrete telegraph law, conservation, imbalance decay).
-- Every definition in the module is an ADDED candidate encoding and adopts nothing. Every
-- declaration the module adds to the environment is listed, from an environment scan of the
-- module (generated equation lemmas and auxiliaries included; the three private match
-- auxiliaries of `lineWalk` are not nameable here and are covered through `lineWalk.eq_def`).
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false

#print axioms Obelisk.WaveOnLattice.FiniteTotal
#print axioms Obelisk.WaveOnLattice.LatticeRule
#print axioms Obelisk.WaveOnLattice.LatticeRuleNat
#print axioms Obelisk.WaveOnLattice.LineState
#print axioms Obelisk.WaveOnLattice.exists_split_of_mixed_zero
#print axioms Obelisk.WaveOnLattice.heading_totals
#print axioms Obelisk.WaveOnLattice.imbalanceOf
#print axioms Obelisk.WaveOnLattice.imbalance_decay
#print axioms Obelisk.WaveOnLattice.imbalance_tendsto_zero
#print axioms Obelisk.WaveOnLattice.int_const_of_succ
#print axioms Obelisk.WaveOnLattice.latticeRuleNat_iff_split
#print axioms Obelisk.WaveOnLattice.latticeRule_determined
#print axioms Obelisk.WaveOnLattice.latticeRule_explicit
#print axioms Obelisk.WaveOnLattice.latticeRule_iff_split
#print axioms Obelisk.WaveOnLattice.lineStep
#print axioms Obelisk.WaveOnLattice.lineStep.eq_1
#print axioms Obelisk.WaveOnLattice.lineStep_finite
#print axioms Obelisk.WaveOnLattice.lineStep_finite._simp_1_1
#print axioms Obelisk.WaveOnLattice.lineStep_totals
#print axioms Obelisk.WaveOnLattice.lineWalk
#print axioms Obelisk.WaveOnLattice.lineWalk._f
#print axioms Obelisk.WaveOnLattice.lineWalk._sunfold
#print axioms Obelisk.WaveOnLattice.lineWalk._unsafe_rec
#print axioms Obelisk.WaveOnLattice.lineWalk.eq_1
#print axioms Obelisk.WaveOnLattice.lineWalk.eq_2
#print axioms Obelisk.WaveOnLattice.lineWalk.eq_def
#print axioms Obelisk.WaveOnLattice.lineWalk.match_1
#print axioms Obelisk.WaveOnLattice.lineWalk_finite
#print axioms Obelisk.WaveOnLattice.mixed_zero_iff_split
#print axioms Obelisk.WaveOnLattice.mixed_zero_of_split
#print axioms Obelisk.WaveOnLattice.nat_const_of_succ
#print axioms Obelisk.WaveOnLattice.occ
#print axioms Obelisk.WaveOnLattice.occ.eq_1
#print axioms Obelisk.WaveOnLattice.occ_tsum_conserved
#print axioms Obelisk.WaveOnLattice.occ_walk_zero
#print axioms Obelisk.WaveOnLattice.split_of_mixed_zero
#print axioms Obelisk.WaveOnLattice.split_unique
#print axioms Obelisk.WaveOnLattice.summable_shift
#print axioms Obelisk.WaveOnLattice.telegraph
#print axioms Obelisk.WaveOnLattice.telegraph_difference
#print axioms Obelisk.WaveOnLattice.telegraph_heading
#print axioms Obelisk.WaveOnLattice.total
#print axioms Obelisk.WaveOnLattice.total.eq_1
#print axioms Obelisk.WaveOnLattice.total_conserved
#print axioms Obelisk.WaveOnLattice.tsum_shift
#print axioms Obelisk.WaveOnLattice.tsum_shift_sub
#print axioms Obelisk.WaveOnLattice.walk_zero_split
