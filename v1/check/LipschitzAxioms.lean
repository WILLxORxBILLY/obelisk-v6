import Obelisk.Lipschitz

-- Kernel axioms for the sharp Lipschitz bound of the single-expression interior share.
-- Proves a consequence of the existing geometry, not empirical applicability.
#print axioms Obelisk.Interior.interior_share_lipschitz
#print axioms Obelisk.Interior.interior_share_lipschitz_optimal
#print axioms Obelisk.Interior.interior_share_zero
#print axioms Obelisk.Interior.relDepPlace
#print axioms Obelisk.Interior.F
#print axioms Obelisk.Interior.L

-- 2026-11-11 (agent-written, seal, tracker #132): complete coverage. The lines below print every
-- theorem and lemma written in Obelisk/Lipschitz.lean that the lines above did not (27), found by an
-- environment scan of the module checked against the source. No private or auxiliary theorem is
-- written in this module, so none is left unprinted.
#print axioms Obelisk.Interior.F_eq_G
#print axioms Obelisk.Interior.F_eq_G'
#print axioms Obelisk.Interior.F_zero
#print axioms Obelisk.Interior.G_lipschitz
#print axioms Obelisk.Interior.G_slope_le_L
#print axioms Obelisk.Interior.G_zero
#print axioms Obelisk.Interior.aOf_lt_one
#print axioms Obelisk.Interior.aOf_pos
#print axioms Obelisk.Interior.aOf_ρstar_sq
#print axioms Obelisk.Interior.a_sq_sqrt_le
#print axioms Obelisk.Interior.continuousOn_G
#print axioms Obelisk.Interior.deriv_G
#print axioms Obelisk.Interior.deriv_G_le_L
#print axioms Obelisk.Interior.deriv_G_nonneg
#print axioms Obelisk.Interior.deriv_G_ρstar
#print axioms Obelisk.Interior.differentiableAt_G
#print axioms Obelisk.Interior.differentiableOn_G_Ioo
#print axioms Obelisk.Interior.hasDerivAt_G
#print axioms Obelisk.Interior.hasDerivAt_aOf
#print axioms Obelisk.Interior.hasDerivAt_g
#print axioms Obelisk.Interior.relDepPlace_Outside
#print axioms Obelisk.Interior.relDepPlace_axisDist
#print axioms Obelisk.Interior.relDepPlace_departure
#print axioms Obelisk.Interior.relDepPlace_height
#print axioms Obelisk.Interior.relDepPlace_segA
#print axioms Obelisk.Interior.x_sq_mul_one_sub_le
#print axioms Obelisk.Interior.ρstar_pos
