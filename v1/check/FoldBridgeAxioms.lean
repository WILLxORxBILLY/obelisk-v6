import Obelisk.FoldBridge

-- Agent-written (worker session on branch claude/stokes-hermitian-cone-c382c2, 2026-11-14 UTC),
-- tracker #225 (records/runs/20261114-stokes-fold-breakthrough/LEAN-NOTES.md). Kernel axioms for
-- three obstruction statements: a mixture-respecting rule from amounts to place-indexed tables
-- with the amounts on the diagonal is diagonal; a reading is a function of the folded density
-- exactly when its table is constant on fibres; averaging a two by two matrix with its
-- transpose keeps the total and "no negative value" and is not two-positive, and a map that
-- scales the arrow's components and is two-positive obeys |l1 + l2| <= 1 + l3, |l1 - l2| <= 1 - l3.
-- Every definition in the module is an ADDED candidate encoding and adopts nothing. Every
-- definition and theorem the module's source declares is listed (22 names, read off the source
-- by check_proofs.py's own declaration pattern); this is not an environment scan, so proof
-- auxiliaries and equation lemmas are not listed.
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false

#print axioms Obelisk.FoldBridge.E00
#print axioms Obelisk.FoldBridge.E01
#print axioms Obelisk.FoldBridge.E10
#print axioms Obelisk.FoldBridge.E11
#print axioms Obelisk.FoldBridge.TwoPositive
#print axioms Obelisk.FoldBridge.blochDiag
#print axioms Obelisk.FoldBridge.blochDiag_bounds
#print axioms Obelisk.FoldBridge.blochDiag_stokesJ
#print axioms Obelisk.FoldBridge.blur_bound
#print axioms Obelisk.FoldBridge.image_form
#print axioms Obelisk.FoldBridge.no_coherence
#print axioms Obelisk.FoldBridge.omega_form
#print axioms Obelisk.FoldBridge.omega_posSemidef
#print axioms Obelisk.FoldBridge.reading_factors_iff
#print axioms Obelisk.FoldBridge.row_zero_of_diag_zero
#print axioms Obelisk.FoldBridge.transposeAvg
#print axioms Obelisk.FoldBridge.transposeAvg_eq
#print axioms Obelisk.FoldBridge.transposeAvg_idem
#print axioms Obelisk.FoldBridge.transposeAvg_not_twoPositive
#print axioms Obelisk.FoldBridge.transposeAvg_posSemidef
#print axioms Obelisk.FoldBridge.transposeAvg_stokesJ
#print axioms Obelisk.FoldBridge.transposeAvg_trace
