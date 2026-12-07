import Obelisk.Boundary

-- Kernel axioms for the boundary behaviour of the single-expression interior share:
-- exactly 1/2 at height 1 with positive departure, and F ρ → 1/2 as ρ → ∞.
-- Proves consequences of the existing geometry, not empirical applicability.
#print axioms Obelisk.Interior.plane_null
#print axioms Obelisk.Interior.carved_top_eq
#print axioms Obelisk.Interior.iotaE_top_half
#print axioms Obelisk.Interior.Outside_of_top
#print axioms Obelisk.Interior.interior_share_top
#print axioms Obelisk.Interior.F_tendsto_half
#print axioms Obelisk.Interior.relDep_formula_degenerate_at_top
#print axioms Obelisk.Interior.interior_share_boundary

-- 2026-11-11 (agent-written, seal, tracker #132): complete coverage. The lines below print every
-- theorem and lemma written in Obelisk/Boundary.lean that the lines above did not (5), found by an
-- environment scan of the module checked against the source. No private or auxiliary theorem is
-- written in this module, so none is left unprinted.
#print axioms Obelisk.Interior.G_tendsto_half
#print axioms Obelisk.Interior.aOf_tendsto_zero
#print axioms Obelisk.Interior.continuous_g
#print axioms Obelisk.Interior.departure_top
#print axioms Obelisk.Interior.g_zero
