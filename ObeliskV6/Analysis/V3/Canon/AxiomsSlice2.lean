/-
Obelisk Stage 3, Slice 2: axiom report and axiom audit.

Two things happen when this file is compiled:

1. `#print axioms` reports the axioms behind each Slice 2 theorem, one line per theorem.
2. `#obelisk_v3_axiom_audit`, defined in `Obelisk/Axioms.lean`, walks every constant whose name
   starts with `Obelisk.`, in Slice 1 and Slice 2 together, and fails the build if any of
   them depends on an axiom outside `propext`, `Classical.choice` and `Quot.sound`.

The audit does not rely on the list in part 1 being complete.
-/

import ObeliskV6.Analysis.V3.Canon.Axioms
import ObeliskV6.Analysis.V3.Canon.Fields
import ObeliskV6.Analysis.V3.Canon.Contraction
import ObeliskV6.Analysis.V3.Canon.State
import ObeliskV6.Analysis.V3.Canon.Measurement

/-! **Carried into v6** from obelisk-v3 `lean/Canon/Obelisk/AxiomsSlice2.lean` (Lean 4.34, Mathlib v4.34.0). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels such as `R-026` are v3's. -/


/-! ### fields 2.1, 2.2, 2.4, 3.1 to 3.3 -/

#print axioms ObeliskV3.ofPair_pair
#print axioms ObeliskV3.pair_ofPair
#print axioms ObeliskV3.pair_injective
#print axioms ObeliskV3.setpoints_in_pair_coordinates
#print axioms ObeliskV3.departure_eq_a_sub_b
#print axioms ObeliskV3.pairA_eq_pairB_iff
#print axioms ObeliskV3.pairB_eq_zero_iff
#print axioms ObeliskV3.centerline_point_sq_dist_to_apex
#print axioms ObeliskV3.surface_point_sq_dist_to_apex
#print axioms ObeliskV3.inGamma_iff_onConicalSurface
#print axioms ObeliskV3.inGamma0_iff_inGamma_below_apex
#print axioms ObeliskV3.inCone_iff_interior_or_gamma
#print axioms ObeliskV3.interior_gamma_disjoint
#print axioms ObeliskV3.interior_cellDomain_disjoint
#print axioms ObeliskV3.cellDomain_inter_cone
#print axioms ObeliskV3.inGamma0_iff_cell_departure_zero
#print axioms ObeliskV3.interior_points_near_gamma0
#print axioms ObeliskV3.apex_on_gamma_in_neither_domain
#print axioms ObeliskV3.interior_points_near_apex
#print axioms ObeliskV3.cells_near_apex
#print axioms ObeliskV3.no_interior_point_near_cell_off_gamma
#print axioms ObeliskV3.no_cell_near_interior_point
#print axioms ObeliskV3.separation_margins_positive
#print axioms ObeliskV3.pair_range_of_cell
#print axioms ObeliskV3.ofPair_in_cellDomain
#print axioms ObeliskV3.inCellDomain_iff_pair_in_range
#print axioms ObeliskV3.pair_surjective
#print axioms ObeliskV3.setpoints_on_gamma0
#print axioms ObeliskV3.pair_diagonal
#print axioms ObeliskV3.pairA_eq_zero
#print axioms ObeliskV3.pair_below_one

/-! ### reference 3.5, 3.6; fields 2.6 -/

#print axioms ObeliskV3.contract_keeps_θ
#print axioms ObeliskV3.contract_apex
#print axioms ObeliskV3.contract_D
#print axioms ObeliskV3.contract_comp
#print axioms ObeliskV3.contract_one
#print axioms ObeliskV3.contract_departure
#print axioms ObeliskV3.contract_scales_sq_dist
#print axioms ObeliskV3.contract_scales_sq_dist_to_apex
#print axioms ObeliskV3.contract_inverse
#print axioms ObeliskV3.scale_le
#print axioms ObeliskV3.scale_lt
#print axioms ObeliskV3.inverse_pos
#print axioms ObeliskV3.contract_maps_cone
#print axioms ObeliskV3.contract_cone_onto
#print axioms ObeliskV3.contract_height_lt_one
#print axioms ObeliskV3.contract_maps_gamma
#print axioms ObeliskV3.contract_maps_interior
#print axioms ObeliskV3.contract_maps_cells
#print axioms ObeliskV3.contract_misses_cells_beyond_c
#print axioms ObeliskV3.contract_proper_subregion
#print axioms ObeliskV3.contract_exteriorSite_cell_iff
#print axioms ObeliskV3.contract_noncell_to_cell
#print axioms ObeliskV3.contract_maps_exteriorSites

/-! ### state 2.3, 3.2, 3.3, 3.4 -/

#print axioms ObeliskV3.gap_depends_on_configuration_only
#print axioms ObeliskV3.same_configuration_different_trace_and_future
#print axioms ObeliskV3.trace_not_recoverable_from_configuration
#print axioms ObeliskV3.configuration_not_sufficient
#print axioms ObeliskV3.history_dependence_not_required
#print axioms ObeliskV3.trace_reaches_later_gap_through_transition

/-! ### measurement 3.5, 4.4, 5.3, 8, 9, 10 -/

#print axioms ObeliskV3.gap_eq_volume_outside_cone
#print axioms ObeliskV3.gap_eq_zero_iff
#print axioms ObeliskV3.dG_eq_neg_forwardDifference
#print axioms ObeliskV3.dG_swap
#print axioms ObeliskV3.gap_nonneg
#print axioms ObeliskV3.l2ext_eq_zero_of_inoperative
#print axioms ObeliskV3.dG_sign
#print axioms ObeliskV3.normalizer_never_reaches_bounds
#print axioms ObeliskV3.normalizer_sign
#print axioms ObeliskV3.rG_bounds
#print axioms ObeliskV3.rG_sign
#print axioms ObeliskV3.vProduct_bounds
#print axioms ObeliskV3.product_not_injective
#print axioms ObeliskV3.closedSpan_includes_endpoints
#print axioms ObeliskV3.closedSpan_implies_halfOpenWindow
#print axioms ObeliskV3.closedSpan_iff_halfOpenWindow_and_early
#print axioms ObeliskV3.not_before_iff
#print axioms ObeliskV3.halfOpenWindow_does_not_imply_closedSpan
#print axioms ObeliskV3.absent_inoperative_exclusive
#print axioms ObeliskV3.evaluable_iff
#print axioms ObeliskV3.not_before_is_malformed
#print axioms ObeliskV3.inoperative_at_early_endpoint
#print axioms ObeliskV3.inoperative_depends_on_span_only
#print axioms ObeliskV3.signUndetermined_not_evaluable
#print axioms ObeliskV3.valid_numerical_zero
#print axioms ObeliskV3.inoperative_is_not_zero
#print axioms ObeliskV3.reasons_can_hold_together
#print axioms ObeliskV3.inoperative_and_underspecified_together

/-! ### Audit of Slice 1 and Slice 2 together -/

#obelisk_v3_axiom_audit

/-! ### Instances over the rational numbers -/

/-- fields 2.6, the example: `c = 1/2` sends `(3/2, θ, 1/2)` to `(3/4, θ, 3/4)`. -/
example : ObeliskV3.contract (1/2 : Rat) (⟨3/2, (), 1/2⟩ : ObeliskV3.Pt Rat Unit) = ⟨3/4, (), 3/4⟩ := by
  simp only [ObeliskV3.contract, ObeliskV3.Pt.mk.injEq]; grind

/-- The source of that example is an exterior site and not a cell; its image is a cell. -/
example : ObeliskV3.IsExteriorSite (⟨3/2, (), 1/2⟩ : ObeliskV3.Pt Rat Unit) ∧
    ¬ ObeliskV3.IsCell (⟨3/2, (), 1/2⟩ : ObeliskV3.Pt Rat Unit) ∧
    ObeliskV3.InCellDomain (⟨3/4, (), 3/4⟩ : ObeliskV3.Pt Rat Unit) := by
  refine ⟨by simp only [ObeliskV3.IsExteriorSite]; grind,
    ObeliskV3.no_cell_beyond_unit_radius _ (by grind),
    by simp only [ObeliskV3.InCellDomain]; grind⟩

/-- fields 3.2 over the rationals: the cell `(3/4, θ, 1/2)` has the pair `(1/2, 1/4)`. -/
example : ObeliskV3.pairA (⟨3/4, (), 1/2⟩ : ObeliskV3.Pt Rat Unit) = 1/2 ∧
    ObeliskV3.pairB (⟨3/4, (), 1/2⟩ : ObeliskV3.Pt Rat Unit) = 1/4 := by
  simp only [ObeliskV3.pairA, ObeliskV3.pairB]; grind
