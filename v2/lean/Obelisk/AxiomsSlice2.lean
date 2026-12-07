/-
Obelisk Stage 3, Slice 2: axiom report and axiom audit.

Two things happen when this file is compiled:

1. `#print axioms` reports the axioms behind each Slice 2 theorem, one line per theorem.
2. `#obelisk_axiom_audit`, defined in `Obelisk/Axioms.lean`, walks every constant whose name
   starts with `Obelisk.`, in Slice 1 and Slice 2 together, and fails the build if any of
   them depends on an axiom outside `propext`, `Classical.choice` and `Quot.sound`.

The audit does not rely on the list in part 1 being complete.
-/

import Obelisk.Axioms
import Obelisk.Fields
import Obelisk.Contraction
import Obelisk.State
import Obelisk.Measurement

/-! ### fields 2.1, 2.2, 2.4, 3.1 to 3.3 -/

#print axioms Obelisk.ofPair_pair
#print axioms Obelisk.pair_ofPair
#print axioms Obelisk.pair_injective
#print axioms Obelisk.setpoints_in_pair_coordinates
#print axioms Obelisk.departure_eq_a_sub_b
#print axioms Obelisk.pairA_eq_pairB_iff
#print axioms Obelisk.pairB_eq_zero_iff
#print axioms Obelisk.centerline_point_sq_dist_to_apex
#print axioms Obelisk.surface_point_sq_dist_to_apex
#print axioms Obelisk.inGamma_iff_onConicalSurface
#print axioms Obelisk.inGamma0_iff_inGamma_below_apex
#print axioms Obelisk.inCone_iff_interior_or_gamma
#print axioms Obelisk.interior_gamma_disjoint
#print axioms Obelisk.interior_cellDomain_disjoint
#print axioms Obelisk.cellDomain_inter_cone
#print axioms Obelisk.inGamma0_iff_cell_departure_zero
#print axioms Obelisk.interior_points_near_gamma0
#print axioms Obelisk.apex_on_gamma_in_neither_domain
#print axioms Obelisk.interior_points_near_apex
#print axioms Obelisk.cells_near_apex
#print axioms Obelisk.no_interior_point_near_cell_off_gamma
#print axioms Obelisk.no_cell_near_interior_point
#print axioms Obelisk.separation_margins_positive
#print axioms Obelisk.pair_range_of_cell
#print axioms Obelisk.ofPair_in_cellDomain
#print axioms Obelisk.inCellDomain_iff_pair_in_range
#print axioms Obelisk.pair_surjective
#print axioms Obelisk.setpoints_on_gamma0
#print axioms Obelisk.pair_diagonal
#print axioms Obelisk.pairA_eq_zero
#print axioms Obelisk.pair_below_one

/-! ### reference 3.5, 3.6; fields 2.6 -/

#print axioms Obelisk.contract_keeps_θ
#print axioms Obelisk.contract_apex
#print axioms Obelisk.contract_D
#print axioms Obelisk.contract_comp
#print axioms Obelisk.contract_one
#print axioms Obelisk.contract_departure
#print axioms Obelisk.contract_scales_sq_dist
#print axioms Obelisk.contract_scales_sq_dist_to_apex
#print axioms Obelisk.contract_inverse
#print axioms Obelisk.scale_le
#print axioms Obelisk.scale_lt
#print axioms Obelisk.inverse_pos
#print axioms Obelisk.contract_maps_cone
#print axioms Obelisk.contract_cone_onto
#print axioms Obelisk.contract_height_lt_one
#print axioms Obelisk.contract_maps_gamma
#print axioms Obelisk.contract_maps_interior
#print axioms Obelisk.contract_maps_cells
#print axioms Obelisk.contract_misses_cells_beyond_c
#print axioms Obelisk.contract_proper_subregion
#print axioms Obelisk.contract_exteriorSite_cell_iff
#print axioms Obelisk.contract_noncell_to_cell
#print axioms Obelisk.contract_maps_exteriorSites

/-! ### state 2.3, 3.2, 3.3, 3.4 -/

#print axioms Obelisk.gap_depends_on_configuration_only
#print axioms Obelisk.same_configuration_different_trace_and_future
#print axioms Obelisk.trace_not_recoverable_from_configuration
#print axioms Obelisk.configuration_not_sufficient
#print axioms Obelisk.history_dependence_not_required
#print axioms Obelisk.trace_reaches_later_gap_through_transition

/-! ### measurement 3.5, 4.4, 5.3, 8, 9, 10 -/

#print axioms Obelisk.gap_eq_volume_outside_cone
#print axioms Obelisk.gap_eq_zero_iff
#print axioms Obelisk.dG_eq_neg_forwardDifference
#print axioms Obelisk.dG_swap
#print axioms Obelisk.gap_nonneg
#print axioms Obelisk.l2ext_eq_zero_of_inoperative
#print axioms Obelisk.dG_sign
#print axioms Obelisk.normalizer_never_reaches_bounds
#print axioms Obelisk.normalizer_sign
#print axioms Obelisk.rG_bounds
#print axioms Obelisk.rG_sign
#print axioms Obelisk.vProduct_bounds
#print axioms Obelisk.product_not_injective
#print axioms Obelisk.closedSpan_includes_endpoints
#print axioms Obelisk.closedSpan_implies_halfOpenWindow
#print axioms Obelisk.closedSpan_iff_halfOpenWindow_and_early
#print axioms Obelisk.not_before_iff
#print axioms Obelisk.halfOpenWindow_does_not_imply_closedSpan
#print axioms Obelisk.absent_inoperative_exclusive
#print axioms Obelisk.evaluable_iff
#print axioms Obelisk.not_before_is_malformed
#print axioms Obelisk.inoperative_at_early_endpoint
#print axioms Obelisk.inoperative_depends_on_span_only
#print axioms Obelisk.signUndetermined_not_evaluable
#print axioms Obelisk.valid_numerical_zero
#print axioms Obelisk.inoperative_is_not_zero
#print axioms Obelisk.reasons_can_hold_together
#print axioms Obelisk.inoperative_and_underspecified_together

/-! ### Audit of Slice 1 and Slice 2 together -/

#obelisk_axiom_audit

/-! ### Instances over the rational numbers -/

/-- fields 2.6, the example: `c = 1/2` sends `(3/2, θ, 1/2)` to `(3/4, θ, 3/4)`. -/
example : Obelisk.contract (1/2 : Rat) (⟨3/2, (), 1/2⟩ : Obelisk.Pt Rat Unit) = ⟨3/4, (), 3/4⟩ := by
  simp only [Obelisk.contract, Obelisk.Pt.mk.injEq]; grind

/-- The source of that example is an exterior site and not a cell; its image is a cell. -/
example : Obelisk.IsExteriorSite (⟨3/2, (), 1/2⟩ : Obelisk.Pt Rat Unit) ∧
    ¬ Obelisk.IsCell (⟨3/2, (), 1/2⟩ : Obelisk.Pt Rat Unit) ∧
    Obelisk.InCellDomain (⟨3/4, (), 3/4⟩ : Obelisk.Pt Rat Unit) := by
  refine ⟨by simp only [Obelisk.IsExteriorSite]; grind,
    Obelisk.no_cell_beyond_unit_radius _ (by grind),
    by simp only [Obelisk.InCellDomain]; grind⟩

/-- fields 3.2 over the rationals: the cell `(3/4, θ, 1/2)` has the pair `(1/2, 1/4)`. -/
example : Obelisk.pairA (⟨3/4, (), 1/2⟩ : Obelisk.Pt Rat Unit) = 1/2 ∧
    Obelisk.pairB (⟨3/4, (), 1/2⟩ : Obelisk.Pt Rat Unit) = 1/4 := by
  simp only [Obelisk.pairA, Obelisk.pairB]; grind
