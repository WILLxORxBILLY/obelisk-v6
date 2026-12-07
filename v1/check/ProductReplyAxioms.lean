import Obelisk.ProductReply

-- Agent-written (Claude Code subagent alpha-trion for the session e13cf057, 2026-11-12),
-- tracker #187 (records/runs/20261112-product-reply/RESULTS.md). Axioms for the product reply on
-- C-057's lattice of places, Phi(e)(i, j) = g(c Dn(e)(i) Ac(e)(j)) with g in a stated class (two
-- instances: answer 1 of CoupledMemory, and clipping at a ceiling): order preservation, the box,
-- the least resting state is silence and a greatest exists; silence at every gain (one step
-- Phi(e) <= (G eps) eps with G = c n^2, the iterates below eps (G eps)^(2^k - 1), convergence to
-- silence when G eps < 1, and no small non-silent resting state); dependence on gain and share
-- only through c, degree two and the scaling c Q_c = Q_1(c .); the first reply to a level pattern
-- c s^2 (i + 1)(n - j); level patterns not level before saturation or under a strictly
-- increasing answer, and the clipped counterexample; the block pattern below its own reply, the
-- greatest resting state not silence, level starts at or above 8/G lighting and below 1/G ending
-- silent (answer 1, even n, G >= 16); the per-unit-of-surface form with G replaced by c; and
-- repetition from the ceiling reaching the greatest resting state (continuous answer). Every
-- definition in the module is an ADDED candidate encoding and adopts nothing. Every declaration
-- the module adds to the environment is listed, from an environment scan of the built module
-- (proof auxiliaries, structure auxiliaries and equation lemmas included; 154 declarations).
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false
#print axioms Obelisk.ProductReply.Ans
#print axioms Obelisk.ProductReply.Ans._sizeOf_1
#print axioms Obelisk.ProductReply.Ans._sizeOf_inst
#print axioms Obelisk.ProductReply.Ans.casesOn
#print axioms Obelisk.ProductReply.Ans.ctorIdx
#print axioms Obelisk.ProductReply.Ans.g
#print axioms Obelisk.ProductReply.Ans.le_self
#print axioms Obelisk.ProductReply.Ans.le_top
#print axioms Obelisk.ProductReply.Ans.mk
#print axioms Obelisk.ProductReply.Ans.mk._flat_ctor
#print axioms Obelisk.ProductReply.Ans.mk.inj
#print axioms Obelisk.ProductReply.Ans.mk.injEq
#print axioms Obelisk.ProductReply.Ans.mk.noConfusion
#print axioms Obelisk.ProductReply.Ans.mk.sizeOf_spec
#print axioms Obelisk.ProductReply.Ans.mono
#print axioms Obelisk.ProductReply.Ans.noConfusion
#print axioms Obelisk.ProductReply.Ans.noConfusionType
#print axioms Obelisk.ProductReply.Ans.nonneg
#print axioms Obelisk.ProductReply.Ans.rec
#print axioms Obelisk.ProductReply.Ans.recOn
#print axioms Obelisk.ProductReply.Ans.top
#print axioms Obelisk.ProductReply.Ans.top_nonneg
#print axioms Obelisk.ProductReply.Ans.zero
#print axioms Obelisk.ProductReply.acL_block
#print axioms Obelisk.ProductReply.acL_block._proof_1_1
#print axioms Obelisk.ProductReply.acL_block._proof_1_2
#print axioms Obelisk.ProductReply.acL_le_level
#print axioms Obelisk.ProductReply.acL_level
#print axioms Obelisk.ProductReply.acL_level._simp_1_1
#print axioms Obelisk.ProductReply.acL_mono
#print axioms Obelisk.ProductReply.acL_nonneg
#print axioms Obelisk.ProductReply.answerOne
#print axioms Obelisk.ProductReply.answerOne._proof_1
#print axioms Obelisk.ProductReply.answerOne._proof_2
#print axioms Obelisk.ProductReply.answerOne._proof_3
#print axioms Obelisk.ProductReply.answerOne._proof_4
#print axioms Obelisk.ProductReply.answerOne_cond
#print axioms Obelisk.ProductReply.answerOne_continuous
#print axioms Obelisk.ProductReply.answerOne_g
#print axioms Obelisk.ProductReply.answerOne_lights
#print axioms Obelisk.ProductReply.answerOne_strictMonoOn
#print axioms Obelisk.ProductReply.answerOne_strictMonoOn._simp_1_1
#print axioms Obelisk.ProductReply.answerOne_threshold
#print axioms Obelisk.ProductReply.answerOne_threshold._proof_1_1
#print axioms Obelisk.ProductReply.answerOne_threshold._simp_1_2
#print axioms Obelisk.ProductReply.answerOne_threshold._simp_1_3
#print axioms Obelisk.ProductReply.answerOne_threshold._simp_1_4
#print axioms Obelisk.ProductReply.answerOne_threshold._simp_1_5
#print axioms Obelisk.ProductReply.answerOne_threshold._simp_1_6
#print axioms Obelisk.ProductReply.answerOne_threshold._simp_1_7
#print axioms Obelisk.ProductReply.answerOne_threshold._simp_1_8
#print axioms Obelisk.ProductReply.apex
#print axioms Obelisk.ProductReply.apex._proof_1
#print axioms Obelisk.ProductReply.apex.congr_simp
#print axioms Obelisk.ProductReply.apex.eq_1
#print axioms Obelisk.ProductReply.block
#print axioms Obelisk.ProductReply.block_corner
#print axioms Obelisk.ProductReply.block_in
#print axioms Obelisk.ProductReply.block_le_level
#print axioms Obelisk.ProductReply.block_le_reply
#print axioms Obelisk.ProductReply.block_nonneg
#print axioms Obelisk.ProductReply.block_out
#print axioms Obelisk.ProductReply.cOf
#print axioms Obelisk.ProductReply.cOf._proof_1
#print axioms Obelisk.ProductReply.ceil
#print axioms Obelisk.ProductReply.ceil_tendsto_greatest
#print axioms Obelisk.ProductReply.clip
#print axioms Obelisk.ProductReply.clip._proof_1
#print axioms Obelisk.ProductReply.clip_level
#print axioms Obelisk.ProductReply.corner
#print axioms Obelisk.ProductReply.corner._proof_1
#print axioms Obelisk.ProductReply.corner._proof_2
#print axioms Obelisk.ProductReply.corner._proof_3
#print axioms Obelisk.ProductReply.corner._proof_4
#print axioms Obelisk.ProductReply.corner.congr_simp
#print axioms Obelisk.ProductReply.corner.eq_1
#print axioms Obelisk.ProductReply.corner_mem
#print axioms Obelisk.ProductReply.corner_mem._proof_1_2
#print axioms Obelisk.ProductReply.count_ge
#print axioms Obelisk.ProductReply.count_ge._proof_1_1
#print axioms Obelisk.ProductReply.count_ge._proof_1_2
#print axioms Obelisk.ProductReply.count_lt
#print axioms Obelisk.ProductReply.count_lt._proof_1_1
#print axioms Obelisk.ProductReply.count_lt._proof_1_2
#print axioms Obelisk.ProductReply.count_lt._proof_1_3
#print axioms Obelisk.ProductReply.dnL_block
#print axioms Obelisk.ProductReply.dnL_block._proof_1_1
#print axioms Obelisk.ProductReply.dnL_block._proof_1_2
#print axioms Obelisk.ProductReply.dnL_le_level
#print axioms Obelisk.ProductReply.dnL_level
#print axioms Obelisk.ProductReply.dnL_level._proof_1_1
#print axioms Obelisk.ProductReply.dnL_level._simp_1_2
#print axioms Obelisk.ProductReply.dnL_level._simp_1_3
#print axioms Obelisk.ProductReply.dnL_mono
#print axioms Obelisk.ProductReply.dnL_nonneg
#print axioms Obelisk.ProductReply.fixed_eq_zero
#print axioms Obelisk.ProductReply.greatest_ne_zero
#print axioms Obelisk.ProductReply.greatest_ne_zero._proof_1_1
#print axioms Obelisk.ProductReply.iterate_le
#print axioms Obelisk.ProductReply.iterate_le._proof_1_1
#print axioms Obelisk.ProductReply.least_eq_zero
#print axioms Obelisk.ProductReply.least_greatest
#print axioms Obelisk.ProductReply.level_lights
#print axioms Obelisk.ProductReply.level_silent_of_le
#print axioms Obelisk.ProductReply.not_tendsto_zero
#print axioms Obelisk.ProductReply.not_tendsto_zero._proof_1_1
#print axioms Obelisk.ProductReply.pos
#print axioms Obelisk.ProductReply.pos_mono
#print axioms Obelisk.ProductReply.pos_nonneg
#print axioms Obelisk.ProductReply.pos_of_nonneg
#print axioms Obelisk.ProductReply.pos_zero
#print axioms Obelisk.ProductReply.quad
#print axioms Obelisk.ProductReply.quad.eq_1
#print axioms Obelisk.ProductReply.quad_iterate_scale
#print axioms Obelisk.ProductReply.quad_level
#print axioms Obelisk.ProductReply.quad_level_apex
#print axioms Obelisk.ProductReply.quad_level_corner
#print axioms Obelisk.ProductReply.quad_level_corner._proof_1_2
#print axioms Obelisk.ProductReply.quad_level_not_level
#print axioms Obelisk.ProductReply.quad_level_not_level._proof_1_1
#print axioms Obelisk.ProductReply.quad_level_surface
#print axioms Obelisk.ProductReply.quad_scale
#print axioms Obelisk.ProductReply.quad_smul
#print axioms Obelisk.ProductReply.reply
#print axioms Obelisk.ProductReply.reply.eq_1
#print axioms Obelisk.ProductReply.replyU
#print axioms Obelisk.ProductReply.replyU.eq_1
#print axioms Obelisk.ProductReply.replyU_eq
#print axioms Obelisk.ProductReply.replyU_silence
#print axioms Obelisk.ProductReply.replyU_threshold
#print axioms Obelisk.ProductReply.replyU_threshold._proof_1_1
#print axioms Obelisk.ProductReply.reply_block_in
#print axioms Obelisk.ProductReply.reply_cOf
#print axioms Obelisk.ProductReply.reply_continuous
#print axioms Obelisk.ProductReply.reply_eq_quad
#print axioms Obelisk.ProductReply.reply_le_G
#print axioms Obelisk.ProductReply.reply_le_ceil
#print axioms Obelisk.ProductReply.reply_le_count
#print axioms Obelisk.ProductReply.reply_level
#print axioms Obelisk.ProductReply.reply_level_not_level
#print axioms Obelisk.ProductReply.reply_level_not_level._proof_1_1
#print axioms Obelisk.ProductReply.reply_maps_box
#print axioms Obelisk.ProductReply.reply_mono
#print axioms Obelisk.ProductReply.reply_nonneg
#print axioms Obelisk.ProductReply.reply_of_nonneg
#print axioms Obelisk.ProductReply.reply_zero
#print axioms Obelisk.ProductReply.silence_stable
#print axioms Obelisk.ProductReply.stays_above
#print axioms Obelisk.ProductReply.sum_ac
#print axioms Obelisk.ProductReply.sum_dn
#print axioms Obelisk.ProductReply.sum_place'
#print axioms Obelisk.ProductReply.tendsto_silence
#print axioms Obelisk.ProductReply.tendsto_silence._proof_1_1
#print axioms Obelisk.ProductReply.zero_le_ceil
