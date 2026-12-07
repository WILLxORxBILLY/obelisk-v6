import Obelisk.MarginFacts

-- Agent-written (Claude Code subagent alpha-trion for the session 58aa4fb9, 2026-11-12),
-- tracker #196 (records/runs/20261112-margin-bridge/lean/lean-RESULTS.md). Kernel axioms for the
-- margin of C-049's memory example under an added loss: the lit resting states under the added
-- loss and their two descriptions (the existence threshold at the margin, the quadratic in the
-- share sent back), the bridge to InteriorStore.plainRate and CoupledMemory.answer, the ordering
-- of the attacked divide and lit state as the added loss grows, and, at the record's values, the
-- unattacked run from an attacked resting state climbing back to the lit state. Every definition
-- in the module is an ADDED candidate encoding and adopts nothing; the opposing cast as an added
-- loss rate is an agent construction. Every declaration the module adds to the environment is
-- listed, from an environment scan of the built module (proof auxiliaries included; 53
-- declarations named here; no private auxiliaries).
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false

#print axioms Obelisk.MarginFacts.RestA
#print axioms Obelisk.MarginFacts.attacked_patch_record
#print axioms Obelisk.MarginFacts.eDiv
#print axioms Obelisk.MarginFacts.eDiv._proof_1
#print axioms Obelisk.MarginFacts.eDiv_eLit_quad
#print axioms Obelisk.MarginFacts.eDiv_le_eLit
#print axioms Obelisk.MarginFacts.eLit
#print axioms Obelisk.MarginFacts.eLit_lt
#print axioms Obelisk.MarginFacts.eLit_record_gt_half
#print axioms Obelisk.MarginFacts.eQuad_bounds
#print axioms Obelisk.MarginFacts.eQuad_cases
#print axioms Obelisk.MarginFacts.margin
#print axioms Obelisk.MarginFacts.margin._proof_1
#print axioms Obelisk.MarginFacts.margin_record
#print axioms Obelisk.MarginFacts.margin_sub_eq
#print axioms Obelisk.MarginFacts.restA_core
#print axioms Obelisk.MarginFacts.restA_iff
#print axioms Obelisk.MarginFacts.restA_iff_repo
#print axioms Obelisk.MarginFacts.restA_of_eq
#print axioms Obelisk.MarginFacts.rest_div_lit
#print axioms Obelisk.MarginFacts.rest_div_lit._simp_1_1
#print axioms Obelisk.MarginFacts.rest_div_lit._simp_1_2
#print axioms Obelisk.MarginFacts.rest_div_lit._simp_1_3
#print axioms Obelisk.MarginFacts.rest_div_lit._simp_1_4
#print axioms Obelisk.MarginFacts.rest_div_lit._simp_1_5
#print axioms Obelisk.MarginFacts.rest_div_lit._simp_1_6
#print axioms Obelisk.MarginFacts.rest_div_lit._simp_1_7
#print axioms Obelisk.MarginFacts.rest_e_gt_half
#print axioms Obelisk.MarginFacts.rhoDiv
#print axioms Obelisk.MarginFacts.rhoLit
#print axioms Obelisk.MarginFacts.rhoQuad
#print axioms Obelisk.MarginFacts.s1_exists_iff
#print axioms Obelisk.MarginFacts.s1_rest_cases
#print axioms Obelisk.MarginFacts.s1_rest_of_root
#print axioms Obelisk.MarginFacts.s1_root_of_rest
#print axioms Obelisk.MarginFacts.s1_root_range
#print axioms Obelisk.MarginFacts.s1_roots
#print axioms Obelisk.MarginFacts.s2_chain
#print axioms Obelisk.MarginFacts.s2_strict
#print axioms Obelisk.MarginFacts.s3_any_attacked_rest_returns
#print axioms Obelisk.MarginFacts.s3_attacked_lit_returns
#print axioms Obelisk.MarginFacts.sroot
#print axioms Obelisk.MarginFacts.sroot_anti
#print axioms Obelisk.MarginFacts.sroot_nonneg
#print axioms Obelisk.MarginFacts.sroot_sq
#print axioms Obelisk.MarginFacts.sroot_sq._simp_1_1
#print axioms Obelisk.MarginFacts.sroot_sq._simp_1_2
#print axioms Obelisk.MarginFacts.sroot_sq._simp_1_3
#print axioms Obelisk.MarginFacts.sroot_sq._simp_1_4
#print axioms Obelisk.MarginFacts.sroot_sq._simp_1_5
#print axioms Obelisk.MarginFacts.sroot_sq._simp_1_6
#print axioms Obelisk.MarginFacts.sroot_sq._simp_1_7
#print axioms Obelisk.MarginFacts.upperLens_of_rest
