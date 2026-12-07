import Obelisk.ReplyConservation

-- Agent-written (Claude Code subagent alpha-trion for the head session b7231f99, 2026-11-13),
-- tracker #211, workstream R (records/runs/20261113-reply-conservation/RESULTS.md). Kernel axioms
-- for which reply conserves what the cone reflects: the conservation identity on any finite medium
-- (the place-weighted total heard is the sum over cells of w times feed times the reply); the
-- shared-out reply as the only weight under which every reply produced by a one-place sending is
-- conserved, and the bookkeeping sent = heard + kept (+ an imbalance that is zero shared out);
-- round the axis (C-059's lattice) the closed form of each cell's feed, the per-unit-of-surface
-- factor (n/2 at the cell nearest A, 1/2 at the rim at an even split; the rim below one at every
-- split; not level from three cells on; level 5/8 with two cells at p = 3/4), the heard-in-full
-- factor (below 1/n, level exactly at p = 1/3), and the head's test (every one-place sending,
-- every share one) passing shared out and failing per unit of surface and heard in full; with the
-- reply shared out and any store, silence the only resting state at gain at most one; and for the
-- family's store counting per unit of surface, a lit resting state on every lattice for every gain
-- at least 1 + 2 sqrt(2 lam / kappa) at an even split (exact on the one-cell lattice). Every
-- definition in the module is an ADDED candidate encoding and adopts nothing. Every declaration
-- the module adds to the environment is listed, from an environment scan of the module (proof
-- auxiliaries and equation lemmas included; 127 declarations).
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false
#print axioms Obelisk.ReplyConservation.arrive
#print axioms Obelisk.ReplyConservation.arrive_nonneg
#print axioms Obelisk.ReplyConservation.arrive_onePlace
#print axioms Obelisk.ReplyConservation.arrive_zero_of_feed
#print axioms Obelisk.ReplyConservation.axisT_eq_replyT
#print axioms Obelisk.ReplyConservation.axis_conserves_iff
#print axioms Obelisk.ReplyConservation.axis_conserves_iff._simp_1_1
#print axioms Obelisk.ReplyConservation.axis_count_no_lit
#print axioms Obelisk.ReplyConservation.axis_fed
#print axioms Obelisk.ReplyConservation.axis_full_fails
#print axioms Obelisk.ReplyConservation.axis_full_fails._proof_1_1
#print axioms Obelisk.ReplyConservation.axis_shared_conserves
#print axioms Obelisk.ReplyConservation.axis_surface_fails
#print axioms Obelisk.ReplyConservation.balance
#print axioms Obelisk.ReplyConservation.balance_shared
#print axioms Obelisk.ReplyConservation.coneK_diag
#print axioms Obelisk.ReplyConservation.conserves_fed_iff
#print axioms Obelisk.ReplyConservation.conserves_iff
#print axioms Obelisk.ReplyConservation.conserves_of_fed
#print axioms Obelisk.ReplyConservation.conserves_sent_iff
#print axioms Obelisk.ReplyConservation.conserves_sent_iff._simp_1_2
#print axioms Obelisk.ReplyConservation.countSys
#print axioms Obelisk.ReplyConservation.countSys_K_nonneg
#print axioms Obelisk.ReplyConservation.countSys_R_nonneg
#print axioms Obelisk.ReplyConservation.countSys_arrivals
#print axioms Obelisk.ReplyConservation.countSys_fixed_nonneg
#print axioms Obelisk.ReplyConservation.countSys_sendMap
#print axioms Obelisk.ReplyConservation.countSys_sendMap._simp_1_1
#print axioms Obelisk.ReplyConservation.countSys_sendMap._simp_1_2
#print axioms Obelisk.ReplyConservation.countSys_sendMap._simp_1_3
#print axioms Obelisk.ReplyConservation.countSys_sendMap._simp_1_4
#print axioms Obelisk.ReplyConservation.countSys_sendMap._simp_1_5
#print axioms Obelisk.ReplyConservation.countSys_sendMap._simp_1_6
#print axioms Obelisk.ReplyConservation.countSys_sendMap._simp_1_7
#print axioms Obelisk.ReplyConservation.count_no_lit
#print axioms Obelisk.ReplyConservation.densSys
#print axioms Obelisk.ReplyConservation.dens_arrivals_level
#print axioms Obelisk.ReplyConservation.dens_arrivals_level._simp_1_1
#print axioms Obelisk.ReplyConservation.dens_arrivals_level._simp_1_2
#print axioms Obelisk.ReplyConservation.dens_arrivals_level._simp_1_3
#print axioms Obelisk.ReplyConservation.dens_arrivals_level._simp_1_4
#print axioms Obelisk.ReplyConservation.dens_arrivals_level._simp_1_5
#print axioms Obelisk.ReplyConservation.dens_arrivals_level._simp_1_6
#print axioms Obelisk.ReplyConservation.dens_arrivals_level._simp_1_7
#print axioms Obelisk.ReplyConservation.dens_level_up
#print axioms Obelisk.ReplyConservation.dens_lit
#print axioms Obelisk.ReplyConservation.dens_lit_any
#print axioms Obelisk.ReplyConservation.dens_lit_atRest
#print axioms Obelisk.ReplyConservation.dens_lit_half
#print axioms Obelisk.ReplyConservation.dens_no_lit
#print axioms Obelisk.ReplyConservation.dens_no_lit._simp_1_1
#print axioms Obelisk.ReplyConservation.dens_no_lit._simp_1_2
#print axioms Obelisk.ReplyConservation.dens_no_lit._simp_1_3
#print axioms Obelisk.ReplyConservation.dens_no_lit._simp_1_4
#print axioms Obelisk.ReplyConservation.dens_no_lit._simp_1_5
#print axioms Obelisk.ReplyConservation.dens_no_lit._simp_1_6
#print axioms Obelisk.ReplyConservation.dens_no_lit._simp_1_7
#print axioms Obelisk.ReplyConservation.dens_no_lit_half
#print axioms Obelisk.ReplyConservation.dens_one_sharp
#print axioms Obelisk.ReplyConservation.diag
#print axioms Obelisk.ReplyConservation.diag._proof_1
#print axioms Obelisk.ReplyConservation.famPatch_restShare
#print axioms Obelisk.ReplyConservation.feed_no_lit
#print axioms Obelisk.ReplyConservation.full_hearing
#print axioms Obelisk.ReplyConservation.full_hearing_lt
#print axioms Obelisk.ReplyConservation.full_hearing_lt._proof_1_1
#print axioms Obelisk.ReplyConservation.full_level_iff
#print axioms Obelisk.ReplyConservation.full_level_iff._proof_1_1
#print axioms Obelisk.ReplyConservation.full_level_iff._proof_1_2
#print axioms Obelisk.ReplyConservation.heard
#print axioms Obelisk.ReplyConservation.hearing
#print axioms Obelisk.ReplyConservation.onePlace
#print axioms Obelisk.ReplyConservation.onePlace.congr_simp
#print axioms Obelisk.ReplyConservation.one_place_heard
#print axioms Obelisk.ReplyConservation.reachE
#print axioms Obelisk.ReplyConservation.reachE._proof_1
#print axioms Obelisk.ReplyConservation.reachE._proof_2
#print axioms Obelisk.ReplyConservation.reachE.eq_1
#print axioms Obelisk.ReplyConservation.reachE_pos
#print axioms Obelisk.ReplyConservation.reach_axis
#print axioms Obelisk.ReplyConservation.reach_axis._simp_1_1
#print axioms Obelisk.ReplyConservation.reach_axis._simp_1_2
#print axioms Obelisk.ReplyConservation.reach_axis._simp_1_3
#print axioms Obelisk.ReplyConservation.reach_axis._simp_1_4
#print axioms Obelisk.ReplyConservation.reach_axis._simp_1_5
#print axioms Obelisk.ReplyConservation.reach_axis._simp_1_6
#print axioms Obelisk.ReplyConservation.reach_axis._simp_1_7
#print axioms Obelisk.ReplyConservation.replyOf
#print axioms Obelisk.ReplyConservation.replyOf.eq_1
#print axioms Obelisk.ReplyConservation.replyT
#print axioms Obelisk.ReplyConservation.replyT_apply
#print axioms Obelisk.ReplyConservation.replyT_total
#print axioms Obelisk.ReplyConservation.sent_eq_arrive
#print axioms Obelisk.ReplyConservation.sharedT_eq_replyT
#print axioms Obelisk.ReplyConservation.sharedW
#print axioms Obelisk.ReplyConservation.shared_conserves
#print axioms Obelisk.ReplyConservation.shared_hearing
#print axioms Obelisk.ReplyConservation.shared_only
#print axioms Obelisk.ReplyConservation.shared_rest_silent
#print axioms Obelisk.ReplyConservation.surf_const_two
#print axioms Obelisk.ReplyConservation.surf_hearing
#print axioms Obelisk.ReplyConservation.surf_hearing._simp_1_1
#print axioms Obelisk.ReplyConservation.surf_hearing._simp_1_2
#print axioms Obelisk.ReplyConservation.surf_hearing._simp_1_3
#print axioms Obelisk.ReplyConservation.surf_hearing._simp_1_4
#print axioms Obelisk.ReplyConservation.surf_hearing._simp_1_5
#print axioms Obelisk.ReplyConservation.surf_hearing._simp_1_6
#print axioms Obelisk.ReplyConservation.surf_hearing._simp_1_7
#print axioms Obelisk.ReplyConservation.surf_hearing_A
#print axioms Obelisk.ReplyConservation.surf_hearing_anti
#print axioms Obelisk.ReplyConservation.surf_hearing_ge
#print axioms Obelisk.ReplyConservation.surf_hearing_ge._proof_1_1
#print axioms Obelisk.ReplyConservation.surf_hearing_ge_half
#print axioms Obelisk.ReplyConservation.surf_hearing_half
#print axioms Obelisk.ReplyConservation.surf_hearing_le_half
#print axioms Obelisk.ReplyConservation.surf_hearing_le_half._proof_1_1
#print axioms Obelisk.ReplyConservation.surf_hearing_one
#print axioms Obelisk.ReplyConservation.surf_hearing_rim
#print axioms Obelisk.ReplyConservation.surf_hearing_rim._proof_1_1
#print axioms Obelisk.ReplyConservation.surf_hearing_rim_lt
#print axioms Obelisk.ReplyConservation.surf_not_const
#print axioms Obelisk.ReplyConservation.surf_not_const._proof_1_1
#print axioms Obelisk.ReplyConservation.surf_not_const._proof_1_2
#print axioms Obelisk.ReplyConservation.surf_not_const._proof_1_3
#print axioms Obelisk.ReplyConservation.total_heard
#print axioms Obelisk.ReplyConservation.wcast
#print axioms Obelisk.ReplyConservation.wcast._simp_1_1
