import Obelisk.PlaceLattice

-- Agent-written (Claude Code session e13cf057, 2026-11-11), tracker #144
-- (records/runs/20261111-lattice-and-law/). Kernel axioms for the lattice of fixed places with neighbours, and the slice grid.
-- Every definition in the module is an ADDED candidate encoding and adopts nothing. Every
-- declaration the module adds to the environment is listed, from an environment scan of the
-- module (records/runs/20261111-lattice-and-law/tests/env_scan.lean; structure auxiliaries,
-- generated equation lemmas and proof auxiliaries included).
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false

#print axioms Obelisk.LinkedPlaces.PlaceLattice
#print axioms Obelisk.LinkedPlaces.PlaceLattice.AtSepOne
#print axioms Obelisk.LinkedPlaces.PlaceLattice.Connected
#print axioms Obelisk.LinkedPlaces.PlaceLattice.Linked
#print axioms Obelisk.LinkedPlaces.PlaceLattice.ObeysLaw
#print axioms Obelisk.LinkedPlaces.PlaceLattice.OnSurface
#print axioms Obelisk.LinkedPlaces.PlaceLattice._sizeOf_1
#print axioms Obelisk.LinkedPlaces.PlaceLattice._sizeOf_inst
#print axioms Obelisk.LinkedPlaces.PlaceLattice.casesOn
#print axioms Obelisk.LinkedPlaces.PlaceLattice.ctorIdx
#print axioms Obelisk.LinkedPlaces.PlaceLattice.departure_le_height_of_obeysLaw
#print axioms Obelisk.LinkedPlaces.PlaceLattice.departure_nonneg
#print axioms Obelisk.LinkedPlaces.PlaceLattice.height_lt_one
#print axioms Obelisk.LinkedPlaces.PlaceLattice.isCell
#print axioms Obelisk.LinkedPlaces.PlaceLattice.link
#print axioms Obelisk.LinkedPlaces.PlaceLattice.link_nonneg
#print axioms Obelisk.LinkedPlaces.PlaceLattice.link_self
#print axioms Obelisk.LinkedPlaces.PlaceLattice.link_symm
#print axioms Obelisk.LinkedPlaces.PlaceLattice.linked_symm
#print axioms Obelisk.LinkedPlaces.PlaceLattice.mk
#print axioms Obelisk.LinkedPlaces.PlaceLattice.mk._flat_ctor
#print axioms Obelisk.LinkedPlaces.PlaceLattice.mk.inj
#print axioms Obelisk.LinkedPlaces.PlaceLattice.mk.injEq
#print axioms Obelisk.LinkedPlaces.PlaceLattice.mk.noConfusion
#print axioms Obelisk.LinkedPlaces.PlaceLattice.mk.sizeOf_spec
#print axioms Obelisk.LinkedPlaces.PlaceLattice.noConfusion
#print axioms Obelisk.LinkedPlaces.PlaceLattice.noConfusionType
#print axioms Obelisk.LinkedPlaces.PlaceLattice.not_linked_self
#print axioms Obelisk.LinkedPlaces.PlaceLattice.obeysLaw_iff
#print axioms Obelisk.LinkedPlaces.PlaceLattice.onSurface_iff_shapeField
#print axioms Obelisk.LinkedPlaces.PlaceLattice.onSurface_of_closed
#print axioms Obelisk.LinkedPlaces.PlaceLattice.outside
#print axioms Obelisk.LinkedPlaces.PlaceLattice.place
#print axioms Obelisk.LinkedPlaces.PlaceLattice.place_injective
#print axioms Obelisk.LinkedPlaces.PlaceLattice.pos
#print axioms Obelisk.LinkedPlaces.PlaceLattice.rec
#print axioms Obelisk.LinkedPlaces.PlaceLattice.recOn
#print axioms Obelisk.LinkedPlaces.PlaceLattice.shapeField_pos
#print axioms Obelisk.LinkedPlaces.PlaceLattice.toFixedCells
#print axioms Obelisk.LinkedPlaces.SliceIx
#print axioms Obelisk.LinkedPlaces.SliceIx.Adjacent
#print axioms Obelisk.LinkedPlaces.SliceIx.adjacent_symm
#print axioms Obelisk.LinkedPlaces.SliceIx.adjacent_symm._proof_1_1
#print axioms Obelisk.LinkedPlaces.SliceIx.eq_mk'
#print axioms Obelisk.LinkedPlaces.SliceIx.instDecidableAdjacent
#print axioms Obelisk.LinkedPlaces.SliceIx.mk'
#print axioms Obelisk.LinkedPlaces.SliceIx.not_adjacent_self
#print axioms Obelisk.LinkedPlaces.SliceIx.not_adjacent_self._proof_1_1
#print axioms Obelisk.LinkedPlaces.SliceIx.pos_N
#print axioms Obelisk.LinkedPlaces.SliceIx.toPlace
#print axioms Obelisk.LinkedPlaces.SliceIx.toPlace._proof_1
#print axioms Obelisk.LinkedPlaces.SliceIx.toPlace._proof_2
#print axioms Obelisk.LinkedPlaces.SliceIx.toPlace_axisDist
#print axioms Obelisk.LinkedPlaces.SliceIx.toPlace_departure
#print axioms Obelisk.LinkedPlaces.SliceIx.toPlace_height
#print axioms Obelisk.LinkedPlaces.SliceIx.toPlace_height_lt_one
#print axioms Obelisk.LinkedPlaces.SliceIx.toPlace_injective
#print axioms Obelisk.LinkedPlaces.SliceIx.toPlace_outside
#print axioms Obelisk.LinkedPlaces.connected_of_hub
#print axioms Obelisk.LinkedPlaces.finite_closed_under_scaling
#print axioms Obelisk.LinkedPlaces.no_finite_lattice_closed
#print axioms Obelisk.LinkedPlaces.ofFixedCells
#print axioms Obelisk.LinkedPlaces.ofFixedCells._proof_1
#print axioms Obelisk.LinkedPlaces.ofFixedCells._proof_2
#print axioms Obelisk.LinkedPlaces.ofFixedCells._proof_3
#print axioms Obelisk.LinkedPlaces.ofFixedCells_not_linked
#print axioms Obelisk.LinkedPlaces.ofFixedCells_toFixedCells_place
#print axioms Obelisk.LinkedPlaces.reach_symm
#print axioms Obelisk.LinkedPlaces.sliceGrid
#print axioms Obelisk.LinkedPlaces.sliceGrid._proof_1
#print axioms Obelisk.LinkedPlaces.sliceGrid._proof_2
#print axioms Obelisk.LinkedPlaces.sliceGrid._proof_3
#print axioms Obelisk.LinkedPlaces.sliceGrid_atSepOne_iff
#print axioms Obelisk.LinkedPlaces.sliceGrid_connected
#print axioms Obelisk.LinkedPlaces.sliceGrid_linked_iff
#print axioms Obelisk.LinkedPlaces.sliceGrid_obeysLaw
#print axioms Obelisk.LinkedPlaces.sliceGrid_onSurface_iff
#print axioms Obelisk.LinkedPlaces.sliceGrid_reach_corner
#print axioms Obelisk.LinkedPlaces.sliceGrid_reach_corner._proof_1_1
#print axioms Obelisk.LinkedPlaces.sliceGrid_reach_sepOne
#print axioms Obelisk.LinkedPlaces.sliceGrid_reach_sepOne._proof_1_1
#print axioms Obelisk.LinkedPlaces.sliceGrid_reach_sepOne._proof_1_2
#print axioms Obelisk.LinkedPlaces.sliceGrid_reach_sepOne._proof_1_3
#print axioms Obelisk.LinkedPlaces.sliceGrid_reach_sepOne._proof_1_4
#print axioms Obelisk.LinkedPlaces.slide_closed_on_surface
