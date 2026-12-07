import Obelisk.FieldReadings

-- Agent-written (Claude Code session e13cf057, 2026-11-11), tracker #145
-- (records/runs/20261111-lattice-and-law/). Kernel axioms for what places outside can and cannot learn of the inside.
-- Every definition in the module is an ADDED candidate encoding and adopts nothing. Every
-- declaration the module adds to the environment is listed, from an environment scan of the
-- module (records/runs/20261111-lattice-and-law/tests/env_scan.lean; structure auxiliaries,
-- generated equation lemmas and proof auxiliaries included).
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false

#print axioms Obelisk.FieldReadings.exists_hidden
#print axioms Obelisk.FieldReadings.hidden_has_both_signs
#print axioms Obelisk.FieldReadings.mirrorInnards
#print axioms Obelisk.FieldReadings.mirrorInnards._proof_1
#print axioms Obelisk.FieldReadings.mirrorPt
#print axioms Obelisk.FieldReadings.mirrorPt._proof_1
#print axioms Obelisk.FieldReadings.mirrorPt._proof_2
#print axioms Obelisk.FieldReadings.mirrorPt_fixed
#print axioms Obelisk.FieldReadings.mirrorPt_mem_cone
#print axioms Obelisk.FieldReadings.mirror_ne
#print axioms Obelisk.FieldReadings.mirror_reads_same
#print axioms Obelisk.FieldReadings.reading_pos
#print axioms Obelisk.FieldReadings.sepSq_mirror
#print axioms Obelisk.FieldReadings.sliceGrid_pos_mem
#print axioms Obelisk.FieldReadings.sliceLine
#print axioms Obelisk.FieldReadings.slice_cannot_tell_mirror
#print axioms Obelisk.FieldReadings.slice_same_collectRate
