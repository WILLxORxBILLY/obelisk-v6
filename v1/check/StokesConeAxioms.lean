import Obelisk.StokesCone

-- Agent-written (worker session on branch claude/stokes-hermitian-cone-c382c2, 2026-11-14 UTC),
-- tracker #225 (records/runs/20261114-stokes-fold-breakthrough/LEAN-NOTES.md). Kernel axioms for
-- the complex two by two matrix with a total and a three-component arrow: it has no negative
-- value exactly when the arrow is no longer than the total; the five regions; the two
-- different 45 degree angles; the gap between the entropy one reading axis sees and the
-- matrix's own; the two arms, the mirror and the absolute value as algebra on the matrix; one
-- step of a wave-level law keeps the cone.
-- Every definition in the module is an ADDED candidate encoding and adopts nothing. Every
-- definition and theorem the module's source declares is listed (97 names, read off the source
-- by check_proofs.py's own declaration pattern); this is not an environment scan, so proof
-- auxiliaries and equation lemmas are not listed.
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false

#print axioms Obelisk.StokesCone.S12_zero_of
#print axioms Obelisk.StokesCone.abs_inner_eq_iff
#print axioms Obelisk.StokesCone.abs_inner_le
#print axioms Obelisk.StokesCone.across_eq
#print axioms Obelisk.StokesCone.apex_iff
#print axioms Obelisk.StokesCone.arrow_abs_le
#print axioms Obelisk.StokesCone.attain_of_eigen
#print axioms Obelisk.StokesCone.axis_iff
#print axioms Obelisk.StokesCone.boundary_iff
#print axioms Obelisk.StokesCone.boundary_iff_rankOne
#print axioms Obelisk.StokesCone.congr_det
#print axioms Obelisk.StokesCone.cs3
#print axioms Obelisk.StokesCone.departure_eq_trace_diff
#print axioms Obelisk.StokesCone.dephase
#print axioms Obelisk.StokesCone.down_eq
#print axioms Obelisk.StokesCone.exterior_iff
#print axioms Obelisk.StokesCone.gap_at_zero_shadow
#print axioms Obelisk.StokesCone.gap_eq_one_iff
#print axioms Obelisk.StokesCone.gap_eq_zero_iff
#print axioms Obelisk.StokesCone.gap_strictMono_transverse
#print axioms Obelisk.StokesCone.h2
#print axioms Obelisk.StokesCone.half_arms_eq
#print axioms Obelisk.StokesCone.hermitian_eq_stokesJ
#print axioms Obelisk.StokesCone.hopf_sq
#print axioms Obelisk.StokesCone.interior_iff
#print axioms Obelisk.StokesCone.jonesStokes
#print axioms Obelisk.StokesCone.jones_circular
#print axioms Obelisk.StokesCone.jones_diag
#print axioms Obelisk.StokesCone.jones_horizontal
#print axioms Obelisk.StokesCone.jones_linear
#print axioms Obelisk.StokesCone.jones_on_cone
#print axioms Obelisk.StokesCone.jones_outer
#print axioms Obelisk.StokesCone.jones_perp
#print axioms Obelisk.StokesCone.jones_rad
#print axioms Obelisk.StokesCone.log_two_pos'
#print axioms Obelisk.StokesCone.mirror_eq
#print axioms Obelisk.StokesCone.mirror_eq_abs
#print axioms Obelisk.StokesCone.mirror_least
#print axioms Obelisk.StokesCone.mirror_posSemidef
#print axioms Obelisk.StokesCone.mirror_sq_eq
#print axioms Obelisk.StokesCone.mirror_trace
#print axioms Obelisk.StokesCone.normSq_sum_pos
#print axioms Obelisk.StokesCone.place_isLeast_complex
#print axioms Obelisk.StokesCone.place_outside_least_nonpos
#print axioms Obelisk.StokesCone.projN
#print axioms Obelisk.StokesCone.projN_idem
#print axioms Obelisk.StokesCone.pure_mixed_example
#print axioms Obelisk.StokesCone.r_eq_zero_iff
#print axioms Obelisk.StokesCone.rad
#print axioms Obelisk.StokesCone.rad_add_S3_nonneg
#print axioms Obelisk.StokesCone.rad_nonneg
#print axioms Obelisk.StokesCone.rad_sq
#print axioms Obelisk.StokesCone.rad_unit_scale
#print axioms Obelisk.StokesCone.regions_exhaustive
#print axioms Obelisk.StokesCone.regions_real
#print axioms Obelisk.StokesCone.shadowH
#print axioms Obelisk.StokesCone.shadowH_abs
#print axioms Obelisk.StokesCone.shadowH_eq_one_iff
#print axioms Obelisk.StokesCone.shadowH_eq_zero_iff
#print axioms Obelisk.StokesCone.shadowH_le_one
#print axioms Obelisk.StokesCone.shadowH_neg
#print axioms Obelisk.StokesCone.shadowH_nonneg
#print axioms Obelisk.StokesCone.shadowH_one
#print axioms Obelisk.StokesCone.shadowH_strictAntiOn
#print axioms Obelisk.StokesCone.shadowH_zero
#print axioms Obelisk.StokesCone.shadow_entropy
#print axioms Obelisk.StokesCone.shadow_entropy_scalar
#print axioms Obelisk.StokesCone.shadow_gap_one_iff
#print axioms Obelisk.StokesCone.shadow_gap_zero_iff
#print axioms Obelisk.StokesCone.sqrt2_half_sq
#print axioms Obelisk.StokesCone.step_posSemidef
#print axioms Obelisk.StokesCone.stokesJ
#print axioms Obelisk.StokesCone.stokesJ_axis
#print axioms Obelisk.StokesCone.stokesJ_det
#print axioms Obelisk.StokesCone.stokesJ_eigen_max
#print axioms Obelisk.StokesCone.stokesJ_eigen_min
#print axioms Obelisk.StokesCone.stokesJ_eigenvalue
#print axioms Obelisk.StokesCone.stokesJ_entries
#print axioms Obelisk.StokesCone.stokesJ_inj
#print axioms Obelisk.StokesCone.stokesJ_isHermitian
#print axioms Obelisk.StokesCone.stokesJ_posDef_iff
#print axioms Obelisk.StokesCone.stokesJ_posSemidef_iff
#print axioms Obelisk.StokesCone.stokesJ_quad
#print axioms Obelisk.StokesCone.stokesJ_real_slice
#print axioms Obelisk.StokesCone.stokesJ_sq
#print axioms Obelisk.StokesCone.stokesJ_trace
#print axioms Obelisk.StokesCone.stokesQ
#print axioms Obelisk.StokesCone.stokesQ_ge_hom
#print axioms Obelisk.StokesCone.stokesQ_isGreatest
#print axioms Obelisk.StokesCone.stokesQ_isLeast
#print axioms Obelisk.StokesCone.stokesQ_le_hom
#print axioms Obelisk.StokesCone.stokesQ_real_slice
#print axioms Obelisk.StokesCone.stokesQ_smul
#print axioms Obelisk.StokesCone.tangent_inward
#print axioms Obelisk.StokesCone.trace_mul_projN
#print axioms Obelisk.StokesCone.two_angles
#print axioms Obelisk.StokesCone.unit_scale
