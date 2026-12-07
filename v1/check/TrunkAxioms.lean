import Obelisk.Trunk
import Obelisk.ArrowRate

-- Agent-written (Claude Code subagent alpha-trion for the head session b7231f99, 2026-11-13),
-- tracker #211, workstream P4 (theory/conjectures/C-080-the-trunk.md). Kernel axioms for the
-- trunk: the cone counted round the axis at an even split, with stores that count arrivals per
-- unit of surface and the reply shared out (Obelisk.Trunk.trunk, C-079's densSys at p = 1/2).
-- T1 the places hear back exactly what the bands send back, and per unit of surface and heard in
-- full do not; T2 silence rests, and at gain at most one it is the only resting state, any store;
-- T3 lit for every gain at least 1 + 2 sqrt(2 lam / kappa), silent below 1 + 2 sqrt(2 lam /
-- (kappa n)), the ends meeting on one band; T4 exactly one run for all later time from every start in
-- the box (C-063); T5 order kept in time, the run from silence silent, the run from the top ending
-- at the loudest resting state, lit everywhere above the bracket, every run silent below it; T6 on
-- two bands or more the only level resting state is silence, so the lit resting state is not
-- level; T7 on two bands, under the #203 falsifier's medium the same in every direction round the
-- axis, an explicit run from a folded product along which shared information of the unfolding
-- rises above zero at once (the arrow fails there). Every definition in the module is an ADDED
-- candidate encoding and adopts nothing. Every declaration the module adds to the environment is
-- listed, from an environment scan of the module (proof auxiliaries and equation lemmas included;
-- 146 declarations). Expected: only propext, Classical.choice, Quot.sound (or none).
--
-- The restated definitions of Obelisk.Trunk.Arrow agree with their originals by rfl (the reason
-- they are restated is in the module's header). This file imports Obelisk.ArrowRate, so
-- reproduce.sh runs it after the ArrowRate step.
example (n : ℕ) (p q : ℕ → ℝ) :
    Obelisk.Trunk.Arrow.nbRate (n := n) p q = Obelisk.TheWall.nbRate p q := rfl
example (n : ℕ) (kI kJ : Fin n → Fin n → ℝ) :
    Obelisk.Trunk.Arrow.rectRate kI kJ = Obelisk.RectangleSplit.rectRate kI kJ := rfl
example (n : ℕ) (kD kA : Fin n → Fin n → ℝ) :
    Obelisk.Trunk.Arrow.coneRate kD kA = Obelisk.RectangleSplit.coneRate kD kA := rfl
example (n : ℕ) (pD qD pA qA : ℕ → ℝ) :
    Obelisk.Trunk.Arrow.wallRate (n := n) pD qD pA qA = Obelisk.TheWall.wallRate pD qD pA qA := rfl
example (n : ℕ) (pD qD pA qA : ℕ → ℝ) :
    Obelisk.Trunk.Arrow.halfRate4 (n := n) pD qD pA qA = Obelisk.TheWall.halfRate4 pD qD pA qA :=
  rfl
example (n : ℕ) :
    Obelisk.Trunk.Arrow.ringRate n =
      Obelisk.TheWall.halfRate4 Obelisk.Trunk.Arrow.ringP Obelisk.Trunk.Arrow.ringQ
        Obelisk.Trunk.Arrow.flatOne Obelisk.Trunk.Arrow.flatOne := rfl
example (n : ℕ) (k l : Fin n) : Obelisk.Trunk.Arrow.pl k l = Obelisk.ConeFolds.pl k l := rfl
example (n : ℕ) (v : Obelisk.ConeSwitch.Place n → ℝ) :
    Obelisk.Trunk.Arrow.fold v = Obelisk.TheWall.fold v := rfl
example (n : ℕ) (u : Fin n × Fin n → ℝ) :
    Obelisk.Trunk.Arrow.rowTot u = Obelisk.RectangleSplit.rowTot u := rfl
example (n : ℕ) (u : Fin n × Fin n → ℝ) :
    Obelisk.Trunk.Arrow.colTot u = Obelisk.RectangleSplit.colTot u := rfl
example (n : ℕ) (u : Fin n × Fin n → ℝ) :
    Obelisk.Trunk.Arrow.grand u = Obelisk.RectangleSplit.grand u := rfl
example (n : ℕ) (a b : Fin n → ℝ) :
    Obelisk.Trunk.Arrow.prod a b = Obelisk.RectangleSplit.prod a b := rfl
example (n : ℕ) (u : Fin n × Fin n → ℝ) :
    Obelisk.Trunk.Arrow.productPart u = Obelisk.RectangleSplit.productPart u := rfl
example (n : ℕ) (p q : Fin n × Fin n → ℝ) :
    Obelisk.Trunk.Arrow.relEnt p q = Obelisk.ArrowRate.relEnt p q := rfl
example (n : ℕ) (P : Fin n × Fin n → ℝ) :
    Obelisk.Trunk.Arrow.sharedInfo P = Obelisk.ArrowRate.sharedInfo P := rfl
example (n : ℕ) (U V : Fin n × Fin n → ℝ) :
    Obelisk.Trunk.Arrow.dShared U V = Obelisk.ArrowRate.dShared U V := rfl

set_option linter.auxLemma false
#print axioms Obelisk.ConeSwitch.coneA.eq_1
#print axioms Obelisk.ConeSwitch.mid.eq_1
#print axioms Obelisk.ConeSwitch.tri.eq_1
#print axioms Obelisk.RoundTheAxis.vol.eq_1
#print axioms Obelisk.Trunk.Arrow.arrow_fails_on_trunk
#print axioms Obelisk.Trunk.Arrow.arrow_fails_rate
#print axioms Obelisk.Trunk.Arrow.arrow_not_antitone
#print axioms Obelisk.Trunk.Arrow.colTot
#print axioms Obelisk.Trunk.Arrow.colTot.eq_1
#print axioms Obelisk.Trunk.Arrow.coneRate
#print axioms Obelisk.Trunk.Arrow.coneRate.eq_1
#print axioms Obelisk.Trunk.Arrow.dShared
#print axioms Obelisk.Trunk.Arrow.dShared.eq_1
#print axioms Obelisk.Trunk.Arrow.flatOne
#print axioms Obelisk.Trunk.Arrow.flatOne.eq_1
#print axioms Obelisk.Trunk.Arrow.fold
#print axioms Obelisk.Trunk.Arrow.fold.eq_1
#print axioms Obelisk.Trunk.Arrow.fold_pat2
#print axioms Obelisk.Trunk.Arrow.fold_ringRun_zero
#print axioms Obelisk.Trunk.Arrow.grand
#print axioms Obelisk.Trunk.Arrow.grand.eq_1
#print axioms Obelisk.Trunk.Arrow.halfRate4
#print axioms Obelisk.Trunk.Arrow.halfRate4.eq_1
#print axioms Obelisk.Trunk.Arrow.hasDerivAt_runE
#print axioms Obelisk.Trunk.Arrow.nbRate
#print axioms Obelisk.Trunk.Arrow.nbRate.eq_1
#print axioms Obelisk.Trunk.Arrow.nbRate_nonneg
#print axioms Obelisk.Trunk.Arrow.netFlow_ring2
#print axioms Obelisk.Trunk.Arrow.p00
#print axioms Obelisk.Trunk.Arrow.p00._proof_1
#print axioms Obelisk.Trunk.Arrow.p00._proof_2
#print axioms Obelisk.Trunk.Arrow.p00.eq_1
#print axioms Obelisk.Trunk.Arrow.p10
#print axioms Obelisk.Trunk.Arrow.p10._proof_1
#print axioms Obelisk.Trunk.Arrow.p10.eq_1
#print axioms Obelisk.Trunk.Arrow.p11
#print axioms Obelisk.Trunk.Arrow.p11._proof_1
#print axioms Obelisk.Trunk.Arrow.p11.eq_1
#print axioms Obelisk.Trunk.Arrow.pat2
#print axioms Obelisk.Trunk.Arrow.pat2.eq_1
#print axioms Obelisk.Trunk.Arrow.pat2_00
#print axioms Obelisk.Trunk.Arrow.pat2_10
#print axioms Obelisk.Trunk.Arrow.pat2_11
#print axioms Obelisk.Trunk.Arrow.pat2_eta
#print axioms Obelisk.Trunk.Arrow.pl
#print axioms Obelisk.Trunk.Arrow.pl._proof_1
#print axioms Obelisk.Trunk.Arrow.pl.eq_1
#print axioms Obelisk.Trunk.Arrow.place2_cases
#print axioms Obelisk.Trunk.Arrow.prod
#print axioms Obelisk.Trunk.Arrow.prod.eq_1
#print axioms Obelisk.Trunk.Arrow.productPart
#print axioms Obelisk.Trunk.Arrow.productPart.eq_1
#print axioms Obelisk.Trunk.Arrow.productPart_apply
#print axioms Obelisk.Trunk.Arrow.rectRate
#print axioms Obelisk.Trunk.Arrow.rectRate.eq_1
#print axioms Obelisk.Trunk.Arrow.relEnt
#print axioms Obelisk.Trunk.Arrow.ringP
#print axioms Obelisk.Trunk.Arrow.ringP.eq_1
#print axioms Obelisk.Trunk.Arrow.ringP_mid
#print axioms Obelisk.Trunk.Arrow.ringQ
#print axioms Obelisk.Trunk.Arrow.ringQ._proof_1
#print axioms Obelisk.Trunk.Arrow.ringQ.eq_1
#print axioms Obelisk.Trunk.Arrow.ringQ_mid
#print axioms Obelisk.Trunk.Arrow.ringRate
#print axioms Obelisk.Trunk.Arrow.ringRate.eq_1
#print axioms Obelisk.Trunk.Arrow.ringRate_nonneg
#print axioms Obelisk.Trunk.Arrow.ringRun
#print axioms Obelisk.Trunk.Arrow.ringRun._proof_1
#print axioms Obelisk.Trunk.Arrow.ringRun._proof_2
#print axioms Obelisk.Trunk.Arrow.ringRun._proof_3
#print axioms Obelisk.Trunk.Arrow.ringRun._proof_4
#print axioms Obelisk.Trunk.Arrow.ringRun._proof_5
#print axioms Obelisk.Trunk.Arrow.ringRun._proof_6
#print axioms Obelisk.Trunk.Arrow.ringRun._proof_7
#print axioms Obelisk.Trunk.Arrow.ringRun._proof_8
#print axioms Obelisk.Trunk.Arrow.ringRun.eq_1
#print axioms Obelisk.Trunk.Arrow.ringRun_hidden
#print axioms Obelisk.Trunk.Arrow.ringRun_isFlow
#print axioms Obelisk.Trunk.Arrow.ringRun_pos
#print axioms Obelisk.Trunk.Arrow.ringRun_zero
#print axioms Obelisk.Trunk.Arrow.ring_rest_hidden
#print axioms Obelisk.Trunk.Arrow.ring_rests_at_count
#print axioms Obelisk.Trunk.Arrow.rowTot
#print axioms Obelisk.Trunk.Arrow.rowTot.eq_1
#print axioms Obelisk.Trunk.Arrow.rowTot_fold2
#print axioms Obelisk.Trunk.Arrow.runE
#print axioms Obelisk.Trunk.Arrow.runE.eq_1
#print axioms Obelisk.Trunk.Arrow.runE_le_one
#print axioms Obelisk.Trunk.Arrow.runE_pos
#print axioms Obelisk.Trunk.Arrow.sharedInfo
#print axioms Obelisk.Trunk.Arrow.sharedInfo_pos
#print axioms Obelisk.Trunk.Arrow.sharedInfo_pos._simp_1_3
#print axioms Obelisk.Trunk.Arrow.sharedInfo_pos._simp_1_4
#print axioms Obelisk.Trunk.Arrow.sharedInfo_pos._simp_1_5
#print axioms Obelisk.Trunk.Arrow.sharedInfo_pos._simp_1_6
#print axioms Obelisk.Trunk.Arrow.sharedInfo_pos._simp_1_7
#print axioms Obelisk.Trunk.Arrow.sharedInfo_pos._simp_1_8
#print axioms Obelisk.Trunk.Arrow.sharedInfo_pos._simp_1_9
#print axioms Obelisk.Trunk.Arrow.sharedInfo_ringRun_zero
#print axioms Obelisk.Trunk.Arrow.sum_place2
#print axioms Obelisk.Trunk.Arrow.sum_productPart
#print axioms Obelisk.Trunk.Arrow.sum_sq2
#print axioms Obelisk.Trunk.Arrow.univ_place2
#print axioms Obelisk.Trunk.Arrow.volP_two
#print axioms Obelisk.Trunk.Arrow.wallRate
#print axioms Obelisk.Trunk.Arrow.wallRate.eq_1
#print axioms Obelisk.Trunk.half_le_one'
#print axioms Obelisk.Trunk.half_nonneg'
#print axioms Obelisk.Trunk.trunk
#print axioms Obelisk.Trunk.trunkWith
#print axioms Obelisk.Trunk.trunkWith._proof_1
#print axioms Obelisk.Trunk.trunk_balance
#print axioms Obelisk.Trunk.trunk_below_endsSilent
#print axioms Obelisk.Trunk.trunk_conserves
#print axioms Obelisk.Trunk.trunk_eq_densSys
#print axioms Obelisk.Trunk.trunk_fed
#print axioms Obelisk.Trunk.trunk_flowLip
#print axioms Obelisk.Trunk.trunk_from_silence
#print axioms Obelisk.Trunk.trunk_from_top
#print axioms Obelisk.Trunk.trunk_full_fails
#print axioms Obelisk.Trunk.trunk_greatest_lit
#print axioms Obelisk.Trunk.trunk_hearing
#print axioms Obelisk.Trunk.trunk_hyp
#print axioms Obelisk.Trunk.trunk_least
#print axioms Obelisk.Trunk.trunk_level_diag
#print axioms Obelisk.Trunk.trunk_level_diag._simp_1_1
#print axioms Obelisk.Trunk.trunk_level_rest_silent
#print axioms Obelisk.Trunk.trunk_level_rest_silent._proof_1_1
#print axioms Obelisk.Trunk.trunk_level_rest_silent._proof_1_2
#print axioms Obelisk.Trunk.trunk_level_rest_silent._proof_1_3
#print axioms Obelisk.Trunk.trunk_lit
#print axioms Obelisk.Trunk.trunk_lit_atRest
#print axioms Obelisk.Trunk.trunk_lit_not_level
#print axioms Obelisk.Trunk.trunk_lit_not_level._proof_1_1
#print axioms Obelisk.Trunk.trunk_no_lit_low
#print axioms Obelisk.Trunk.trunk_one_ring_sharp
#print axioms Obelisk.Trunk.trunk_order_kept
#print axioms Obelisk.Trunk.trunk_run_existsUnique
#print axioms Obelisk.Trunk.trunk_sendMap
#print axioms Obelisk.Trunk.trunk_sendMap_zero
#print axioms Obelisk.Trunk.trunk_shared_only
#print axioms Obelisk.Trunk.trunk_silence_rests
#print axioms Obelisk.Trunk.trunk_silent_below
#print axioms Obelisk.Trunk.trunk_surface_fails
#print axioms Obelisk.Trunk.trunk_top_ends_not_level
#print axioms Obelisk.Trunk.trunk_top_ends_not_level._proof_1_1
