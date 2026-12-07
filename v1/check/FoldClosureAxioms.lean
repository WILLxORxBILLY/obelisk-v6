import Obelisk.FoldClosure

-- Agent-written (worker session on branch claude/stokes-hermitian-cone-c382c2, 2026-11-14 UTC),
-- tracker #225 (records/runs/20261114-stokes-fold-breakthrough/LEAN-NOTES.md). Kernel axioms for
-- the closure statement (a law for what is seen exists exactly when the full law carries the
-- kernel of the projection into itself), for linear maps, for families and for laws that are
-- not linear; the fold as a sum over fibres, its conservation, kernel and surjectivity; the
-- column fold, with a carrying that depends on depth as the example that does not close.
-- Every definition in the module is an ADDED candidate encoding and adopts nothing. Every
-- definition and theorem the module's source declares is listed (20 names, read off the source
-- by check_proofs.py's own declaration pattern); this is not an environment scan, so proof
-- auxiliaries and equation lemmas are not listed.
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false

#print axioms Obelisk.FoldClosure.closure_iff
#print axioms Obelisk.FoldClosure.closure_pow
#print axioms Obelisk.FoldClosure.closure_unique
#print axioms Obelisk.FoldClosure.depth_independent_closes
#print axioms Obelisk.FoldClosure.family_closure_iff
#print axioms Obelisk.FoldClosure.projectable_iff
#print axioms Obelisk.FoldClosure.push
#print axioms Obelisk.FoldClosure.pushL
#print axioms Obelisk.FoldClosure.pushL_apply
#print axioms Obelisk.FoldClosure.pushL_surjective
#print axioms Obelisk.FoldClosure.push_add
#print axioms Obelisk.FoldClosure.push_eq_zero_iff
#print axioms Obelisk.FoldClosure.push_fst
#print axioms Obelisk.FoldClosure.push_smul
#print axioms Obelisk.FoldClosure.push_total
#print axioms Obelisk.FoldClosure.shear
#print axioms Obelisk.FoldClosure.shearDelta
#print axioms Obelisk.FoldClosure.shearL
#print axioms Obelisk.FoldClosure.shear_breaks_closure
#print axioms Obelisk.FoldClosure.shear_no_closure
