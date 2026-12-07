import Obelisk.SurfaceBook

-- Agent-written (alpha-trion for the Claude Code session e13cf057, 2026-11-11), tracker #158
-- (records/runs/20261111-surface-rule-change/). Kernel axioms for the book behind a surface rule.
-- Every definition in the module is an ADDED candidate encoding and adopts nothing. Every
-- declaration the module adds to the environment is listed, from an environment scan of the
-- module (records/runs/20261111-surface-rule-change/tests/env_scan.lean; structure auxiliaries,
-- generated equation lemmas and proof auxiliaries included). The module has no private auxiliaries.
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false

#print axioms Obelisk.SurfaceBook.Book
#print axioms Obelisk.SurfaceBook.Book.FlowsNonneg
#print axioms Obelisk.SurfaceBook.Book.MediumBudget
#print axioms Obelisk.SurfaceBook.Book.SurfaceLine
#print axioms Obelisk.SurfaceBook.Book._sizeOf_1
#print axioms Obelisk.SurfaceBook.Book._sizeOf_inst
#print axioms Obelisk.SurfaceBook.Book.arriving
#print axioms Obelisk.SurfaceBook.Book.arriving.eq_1
#print axioms Obelisk.SurfaceBook.Book.back
#print axioms Obelisk.SurfaceBook.Book.book_balance
#print axioms Obelisk.SurfaceBook.Book.casesOn
#print axioms Obelisk.SurfaceBook.Book.cast
#print axioms Obelisk.SurfaceBook.Book.ctorIdx
#print axioms Obelisk.SurfaceBook.Book.inShare
#print axioms Obelisk.SurfaceBook.Book.lossPlace
#print axioms Obelisk.SurfaceBook.Book.lossStore
#print axioms Obelisk.SurfaceBook.Book.loss_ge_fraction
#print axioms Obelisk.SurfaceBook.Book.losses
#print axioms Obelisk.SurfaceBook.Book.losses_nonneg
#print axioms Obelisk.SurfaceBook.Book.lostIn
#print axioms Obelisk.SurfaceBook.Book.lostIn_eq
#print axioms Obelisk.SurfaceBook.Book.lostOut
#print axioms Obelisk.SurfaceBook.Book.lostOut_eq
#print axioms Obelisk.SurfaceBook.Book.mk
#print axioms Obelisk.SurfaceBook.Book.mk._flat_ctor
#print axioms Obelisk.SurfaceBook.Book.mk.inj
#print axioms Obelisk.SurfaceBook.Book.mk.injEq
#print axioms Obelisk.SurfaceBook.Book.mk.noConfusion
#print axioms Obelisk.SurfaceBook.Book.mk.sizeOf_spec
#print axioms Obelisk.SurfaceBook.Book.noConfusion
#print axioms Obelisk.SurfaceBook.Book.noConfusionType
#print axioms Obelisk.SurfaceBook.Book.outShare
#print axioms Obelisk.SurfaceBook.Book.own
#print axioms Obelisk.SurfaceBook.Book.placeRate
#print axioms Obelisk.SurfaceBook.Book.placeRate.eq_1
#print axioms Obelisk.SurfaceBook.Book.rate_le_supply
#print axioms Obelisk.SurfaceBook.Book.rec
#print axioms Obelisk.SurfaceBook.Book.recOn
#print axioms Obelisk.SurfaceBook.Book.returned
#print axioms Obelisk.SurfaceBook.Book.returned.eq_1
#print axioms Obelisk.SurfaceBook.Book.storeRate
#print axioms Obelisk.SurfaceBook.Book.storeRate.eq_1
#print axioms Obelisk.SurfaceBook.Book.store_changes_by_taken
#print axioms Obelisk.SurfaceBook.Book.supply
#print axioms Obelisk.SurfaceBook.Book.surfaceLine_of_share
#print axioms Obelisk.SurfaceBook.Book.taken
#print axioms Obelisk.SurfaceBook.Book.totalRate
#print axioms Obelisk.SurfaceBook.Book.totalSupply
#print axioms Obelisk.SurfaceBook.Book.totalSupply.eq_1
#print axioms Obelisk.SurfaceBook.Run
#print axioms Obelisk.SurfaceBook.Run._sizeOf_1
#print axioms Obelisk.SurfaceBook.Run._sizeOf_inst
#print axioms Obelisk.SurfaceBook.Run.book
#print axioms Obelisk.SurfaceBook.Run.bound_for_all_time
#print axioms Obelisk.SurfaceBook.Run.bound_for_all_time_of_fraction
#print axioms Obelisk.SurfaceBook.Run.casesOn
#print axioms Obelisk.SurfaceBook.Run.closed_each_le_start
#print axioms Obelisk.SurfaceBook.Run.closed_never_gains
#print axioms Obelisk.SurfaceBook.Run.ctorIdx
#print axioms Obelisk.SurfaceBook.Run.differentiable_total
#print axioms Obelisk.SurfaceBook.Run.hasDerivAt_total
#print axioms Obelisk.SurfaceBook.Run.hu
#print axioms Obelisk.SurfaceBook.Run.hσ
#print axioms Obelisk.SurfaceBook.Run.mk
#print axioms Obelisk.SurfaceBook.Run.mk._flat_ctor
#print axioms Obelisk.SurfaceBook.Run.mk.congr_simp
#print axioms Obelisk.SurfaceBook.Run.mk.inj
#print axioms Obelisk.SurfaceBook.Run.mk.injEq
#print axioms Obelisk.SurfaceBook.Run.mk.noConfusion
#print axioms Obelisk.SurfaceBook.Run.mk.sizeOf_spec
#print axioms Obelisk.SurfaceBook.Run.noConfusion
#print axioms Obelisk.SurfaceBook.Run.noConfusionType
#print axioms Obelisk.SurfaceBook.Run.rec
#print axioms Obelisk.SurfaceBook.Run.recOn
#print axioms Obelisk.SurfaceBook.Run.supplied_le_start_add
#print axioms Obelisk.SurfaceBook.Run.total
#print axioms Obelisk.SurfaceBook.Run.total.eq_1
#print axioms Obelisk.SurfaceBook.Run.total_rate
#print axioms Obelisk.SurfaceBook.Run.u
#print axioms Obelisk.SurfaceBook.Run.σ
#print axioms Obelisk.SurfaceBook.surface_line_alone_bounds_nothing
#print axioms Obelisk.SurfaceBook.surface_line_alone_bounds_nothing.match_1_5
#print axioms Obelisk.SurfaceBook.witnessBook
#print axioms Obelisk.SurfaceBook.witnessBook._proof_1
#print axioms Obelisk.SurfaceBook.witnessBook._proof_2
#print axioms Obelisk.SurfaceBook.witnessBook._proof_3
#print axioms Obelisk.SurfaceBook.witnessBook._proof_4
#print axioms Obelisk.SurfaceBook.witnessBook.eq_1
#print axioms Obelisk.SurfaceBook.witnessRate
#print axioms Obelisk.SurfaceBook.witnessRate._proof_1
#print axioms Obelisk.SurfaceBook.witnessRate._proof_2
#print axioms Obelisk.SurfaceBook.witnessRun
#print axioms Obelisk.SurfaceBook.witnessRun._proof_1
#print axioms Obelisk.SurfaceBook.witnessRun._proof_2
#print axioms Obelisk.SurfaceBook.witnessRun._proof_3
#print axioms Obelisk.SurfaceBook.witnessRun.eq_1
