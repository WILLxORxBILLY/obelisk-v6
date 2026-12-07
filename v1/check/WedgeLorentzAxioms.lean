import Obelisk.WedgeLorentz

-- Kernel axioms for the wedge-Lorentz module (fold-in 2026-11-10; no tracker issue; lead session
-- 346801cb): the normalized Lorentz form of two cells in terms of half-widths (T1), WedgesApart as
-- form <= -1 (T2), the apart/crossing/nested trichotomy (T3), departure and the half-angle (T4),
-- Theorem C(b) for the round cross-section and its nested corollary under the agent-written
-- light-cone order (T5, T6); surface cells (E1); nested and crossing as relations between the wedge
-- sets (E2, E3); the order as the library's Reach (E4). Research consequences with proof status
-- only; adopts no definition and not the light-cone reading.
#print axioms Obelisk.WedgeLorentz.depthA
#print axioms Obelisk.WedgeLorentz.lform
#print axioms Obelisk.WedgeLorentz.sep
#print axioms Obelisk.WedgeLorentz.nform
#print axioms Obelisk.WedgeLorentz.OutBelow
#print axioms Obelisk.WedgeLorentz.lform_eq_neg_lpair
#print axioms Obelisk.WedgeLorentz.lform_comm
#print axioms Obelisk.WedgeLorentz.OutBelow.rad_pos
#print axioms Obelisk.WedgeLorentz.sep_sq_of_le
#print axioms Obelisk.WedgeLorentz.OutBelow.sep_sq
#print axioms Obelisk.WedgeLorentz.OutBelow.sep_pos
#print axioms Obelisk.WedgeLorentz.OutBelow.halfWidth_eq
#print axioms Obelisk.WedgeLorentz.OutBelow.ratio_mem
#print axioms Obelisk.WedgeLorentz.OutBelow.halfWidth_mem
#print axioms Obelisk.WedgeLorentz.OutBelow.rad_mul_cos
#print axioms Obelisk.WedgeLorentz.OutBelow.rad_mul_sin
#print axioms Obelisk.WedgeLorentz.inner_eq_cos
#print axioms Obelisk.WedgeLorentz.angle_mem
#print axioms Obelisk.WedgeLorentz.lform_add_sep
#print axioms Obelisk.WedgeLorentz.lform_sub_sep
#print axioms Obelisk.WedgeLorentz.nform_eq
#print axioms Obelisk.WedgeLorentz.cos_le_cos_iff
#print axioms Obelisk.WedgeLorentz.wedgesApart_iff_lform
#print axioms Obelisk.WedgeLorentz.wedgesApart_iff_nform
#print axioms Obelisk.WedgeLorentz.wedgesApart_iff_fails_above_A
#print axioms Obelisk.WedgeLorentz.Apart
#print axioms Obelisk.WedgeLorentz.Crossing
#print axioms Obelisk.WedgeLorentz.Nested
#print axioms Obelisk.WedgeLorentz.trichotomy
#print axioms Obelisk.WedgeLorentz.apart_iff_angle
#print axioms Obelisk.WedgeLorentz.abs_sub_halfWidth_lt
#print axioms Obelisk.WedgeLorentz.nested_iff_angle
#print axioms Obelisk.WedgeLorentz.crossing_iff_angle
#print axioms Obelisk.WedgeLorentz.wedge_subset_of_nested
#print axioms Obelisk.WedgeLorentz.sep_sq_eq_departure
#print axioms Obelisk.WedgeLorentz.tan_half_halfWidth
#print axioms Obelisk.WedgeLorentz.place_sep_sq
#print axioms Obelisk.WedgeLorentz.place_tan_half
#print axioms Obelisk.WedgeLorentz.Precedes
#print axioms Obelisk.WedgeLorentz.precedes_two_lform
#print axioms Obelisk.WedgeLorentz.theoremC_b
#print axioms Obelisk.WedgeLorentz.precedes_nested
#print axioms Obelisk.WedgeLorentz.precedes_angle_lt_pi_div_two
#print axioms Obelisk.WedgeLorentz.precedes_not_opposite
#print axioms Obelisk.WedgeLorentz.OnOut
#print axioms Obelisk.WedgeLorentz.OutBelow.onOut
#print axioms Obelisk.WedgeLorentz.onOut_toPoint
#print axioms Obelisk.WedgeLorentz.outBelow_toPoint_iff
#print axioms Obelisk.WedgeLorentz.surface_facts
#print axioms Obelisk.WedgeLorentz.OnOut.sep_eq_zero_iff
#print axioms Obelisk.WedgeLorentz.OnOut.halfWidth_mem
#print axioms Obelisk.WedgeLorentz.OnOut.rad_mul_cos
#print axioms Obelisk.WedgeLorentz.OnOut.rad_mul_sin
#print axioms Obelisk.WedgeLorentz.lform_add_sep'
#print axioms Obelisk.WedgeLorentz.lform_sub_sep'
#print axioms Obelisk.WedgeLorentz.wedgesApart_iff_lform'
#print axioms Obelisk.WedgeLorentz.nested_iff_angle'
#print axioms Obelisk.WedgeLorentz.crossing_iff_angle'
#print axioms Obelisk.WedgeLorentz.trichotomy'
#print axioms Obelisk.WedgeLorentz.sep_nonneg
#print axioms Obelisk.WedgeLorentz.surface_left
#print axioms Obelisk.WedgeLorentz.surface_right
#print axioms Obelisk.WedgeLorentz.exists_unit_rot
#print axioms Obelisk.WedgeLorentz.exists_dir
#print axioms Obelisk.WedgeLorentz.mem_wedge_unit
#print axioms Obelisk.WedgeLorentz.OutBelow.wedge_nonempty
#print axioms Obelisk.WedgeLorentz.wedge_subset_iff
#print axioms Obelisk.WedgeLorentz.wedge_inter_nonempty_iff
#print axioms Obelisk.WedgeLorentz.apart_iff_disjoint
#print axioms Obelisk.WedgeLorentz.nested_iff_subset
#print axioms Obelisk.WedgeLorentz.crossing_iff_sets
#print axioms Obelisk.WedgeLorentz.precedes_iff_reach
