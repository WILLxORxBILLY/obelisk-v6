import Obelisk.ShadowKernel

-- Agent-written 2026-11-14 (alpha-trion for the head session b7231f99), tracker #221. Kernel
-- axioms for Obelisk/ShadowKernel.lean (C-086: the flat landing's arrival is the running total of
-- the divergence; the divergence sums to zero). Every declaration the module adds to the
-- environment is listed, from an environment scan of the built module (prefix
-- Obelisk.ShadowKernel); proof auxiliaries included; 9 declarations named here.
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false

#print axioms Obelisk.ShadowKernel.div_total
#print axioms Obelisk.ShadowKernel.shadow_running
#print axioms Obelisk.ShadowKernel.shadow_running._proof_1_3
#print axioms Obelisk.ShadowKernel.shadow_running._proof_1_4
#print axioms Obelisk.ShadowKernel.shadow_running._proof_1_5
#print axioms Obelisk.ShadowKernel.shadow_running._proof_1_6
#print axioms Obelisk.ShadowKernel.shadow_running._proof_1_7
#print axioms Obelisk.ShadowKernel.shadow_running._simp_1_1
#print axioms Obelisk.ShadowKernel.shadow_running._simp_1_2
