import Obelisk.ConeSwitch

-- Agent-written (Claude Code subagent alpha-trion for the session e13cf057, 2026-11-12),
-- tracker #169 (records/runs/20261112-cone-switch/RESULTS.md). Kernel axioms for the cone's own
-- switch: the exact lattice form of the round trip seen from the surface, the even split, the
-- secular root for an uneven split, the continuum form and largest value, the C-044 threshold on
-- the lattice, the first pattern to light, the link to C-054's arrival line, and the round trip
-- round the axis. Every definition in the module is an ADDED candidate encoding and adopts nothing.
-- Every declaration the module adds to the environment is listed, from an environment scan of the
-- module (proof auxiliaries and equation lemmas included; code-generation auxiliaries such as
-- `_redArg` and `_boxed` are not kernel declarations and are left out; the scan found none).
-- Expected: only propext, Classical.choice, Quot.sound (or none).
set_option linter.auxLemma false

#print axioms Obelisk.ConeSwitch.Place
#print axioms Obelisk.ConeSwitch.backK
#print axioms Obelisk.ConeSwitch.backK.eq_1
#print axioms Obelisk.ConeSwitch.castK
#print axioms Obelisk.ConeSwitch.castK.eq_1
#print axioms Obelisk.ConeSwitch.castK_apply
#print axioms Obelisk.ConeSwitch.castK_apply._simp_1_2
#print axioms Obelisk.ConeSwitch.castK_nonneg
#print axioms Obelisk.ConeSwitch.cell_midpoint
#print axioms Obelisk.ConeSwitch.col_sum
#print axioms Obelisk.ConeSwitch.coneA
#print axioms Obelisk.ConeSwitch.coneA_pos
#print axioms Obelisk.ConeSwitch.coneK
#print axioms Obelisk.ConeSwitch.cone_gram
#print axioms Obelisk.ConeSwitch.cone_switch_half
#print axioms Obelisk.ConeSwitch.cone_switch_iff
#print axioms Obelisk.ConeSwitch.contM
#print axioms Obelisk.ConeSwitch.contM3
#print axioms Obelisk.ConeSwitch.contM3_diag_unbounded
#print axioms Obelisk.ConeSwitch.contM3_form
#print axioms Obelisk.ConeSwitch.contM3_one
#print axioms Obelisk.ConeSwitch.contM_eigen
#print axioms Obelisk.ConeSwitch.contM_form
#print axioms Obelisk.ConeSwitch.contM_half_const
#print axioms Obelisk.ConeSwitch.contM_half_rayleigh
#print axioms Obelisk.ConeSwitch.contM_half_zero
#print axioms Obelisk.ConeSwitch.contM_one
#print axioms Obelisk.ConeSwitch.contM_rayleigh
#print axioms Obelisk.ConeSwitch.exp_tExp_ne
#print axioms Obelisk.ConeSwitch.gram
#print axioms Obelisk.ConeSwitch.gram._simp_1_2
#print axioms Obelisk.ConeSwitch.half_apply
#print axioms Obelisk.ConeSwitch.half_bound
#print axioms Obelisk.ConeSwitch.half_bound_eq_iff
#print axioms Obelisk.ConeSwitch.half_const
#print axioms Obelisk.ConeSwitch.half_quad
#print axioms Obelisk.ConeSwitch.half_spectrum
#print axioms Obelisk.ConeSwitch.half_zero_sum
#print axioms Obelisk.ConeSwitch.ii_of
#print axioms Obelisk.ConeSwitch.lagrange
#print axioms Obelisk.ConeSwitch.latA
#print axioms Obelisk.ConeSwitch.latA_apply
#print axioms Obelisk.ConeSwitch.latA_apply._simp_1_1
#print axioms Obelisk.ConeSwitch.latA_eq
#print axioms Obelisk.ConeSwitch.latA_nonneg
#print axioms Obelisk.ConeSwitch.latA_rk1
#print axioms Obelisk.ConeSwitch.latA_symm
#print axioms Obelisk.ConeSwitch.lattice_arrival
#print axioms Obelisk.ConeSwitch.lattice_arrival._simp_1_2
#print axioms Obelisk.ConeSwitch.lattice_le_cont
#print axioms Obelisk.ConeSwitch.lattice_ones
#print axioms Obelisk.ConeSwitch.lattice_pattern_strictAnti
#print axioms Obelisk.ConeSwitch.lattice_pattern_strictMono
#print axioms Obelisk.ConeSwitch.lattice_top
#print axioms Obelisk.ConeSwitch.lattice_top._simp_1_1
#print axioms Obelisk.ConeSwitch.lattice_top._simp_1_2
#print axioms Obelisk.ConeSwitch.lattice_top._simp_1_3
#print axioms Obelisk.ConeSwitch.lattice_top._simp_1_4
#print axioms Obelisk.ConeSwitch.lattice_top._simp_1_5
#print axioms Obelisk.ConeSwitch.lattice_top._simp_1_6
#print axioms Obelisk.ConeSwitch.lattice_top._simp_1_7
#print axioms Obelisk.ConeSwitch.mLine
#print axioms Obelisk.ConeSwitch.mLine_half
#print axioms Obelisk.ConeSwitch.mLine_lt
#print axioms Obelisk.ConeSwitch.mLine_nonneg
#print axioms Obelisk.ConeSwitch.mLine_one
#print axioms Obelisk.ConeSwitch.mLine_sub
#print axioms Obelisk.ConeSwitch.mLine_zero
#print axioms Obelisk.ConeSwitch.mid
#print axioms Obelisk.ConeSwitch.mid_mem
#print axioms Obelisk.ConeSwitch.mid_strictMono
#print axioms Obelisk.ConeSwitch.midpoint_sum
#print axioms Obelisk.ConeSwitch.muC
#print axioms Obelisk.ConeSwitch.muC_gt
#print axioms Obelisk.ConeSwitch.muC_ratio
#print axioms Obelisk.ConeSwitch.muC_secular
#print axioms Obelisk.ConeSwitch.muC_sub_a
#print axioms Obelisk.ConeSwitch.muC_sub_b
#print axioms Obelisk.ConeSwitch.muC_tendsto
#print axioms Obelisk.ConeSwitch.muC_tendsto._simp_1_1
#print axioms Obelisk.ConeSwitch.muC_tendsto._simp_1_2
#print axioms Obelisk.ConeSwitch.muC_tendsto._simp_1_3
#print axioms Obelisk.ConeSwitch.muC_tendsto._simp_1_4
#print axioms Obelisk.ConeSwitch.muC_tendsto._simp_1_5
#print axioms Obelisk.ConeSwitch.muC_tendsto._simp_1_6
#print axioms Obelisk.ConeSwitch.muC_tendsto._simp_1_7
#print axioms Obelisk.ConeSwitch.pattern_gt
#print axioms Obelisk.ConeSwitch.pattern_half
#print axioms Obelisk.ConeSwitch.pattern_lt
#print axioms Obelisk.ConeSwitch.pattern_ratio
#print axioms Obelisk.ConeSwitch.placeT
#print axioms Obelisk.ConeSwitch.placeT.eq_1
#print axioms Obelisk.ConeSwitch.push_eig
#print axioms Obelisk.ConeSwitch.rk1
#print axioms Obelisk.ConeSwitch.rk1.eq_1
#print axioms Obelisk.ConeSwitch.rk1_apply
#print axioms Obelisk.ConeSwitch.rk1_apply._simp_1_2
#print axioms Obelisk.ConeSwitch.rk1_bound_of_secular_le
#print axioms Obelisk.ConeSwitch.rk1_nonneg
#print axioms Obelisk.ConeSwitch.rk1_symm
#print axioms Obelisk.ConeSwitch.rk1_top
#print axioms Obelisk.ConeSwitch.row_sum
#print axioms Obelisk.ConeSwitch.secular_eigen
#print axioms Obelisk.ConeSwitch.secular_exists
#print axioms Obelisk.ConeSwitch.sharpDensity_eq
#print axioms Obelisk.ConeSwitch.sign_match
#print axioms Obelisk.ConeSwitch.sum_gt
#print axioms Obelisk.ConeSwitch.sum_gt._proof_1_1
#print axioms Obelisk.ConeSwitch.sum_gt._proof_1_2
#print axioms Obelisk.ConeSwitch.sum_lt
#print axioms Obelisk.ConeSwitch.sum_place
#print axioms Obelisk.ConeSwitch.tExp
#print axioms Obelisk.ConeSwitch.tExp_ne
#print axioms Obelisk.ConeSwitch.tri
#print axioms Obelisk.ConeSwitch.tri._proof_1
#print axioms Obelisk.ConeSwitch.tri_nonneg
#print axioms Obelisk.ConeSwitch.tri_swap
#print axioms Obelisk.ConeSwitch.weighted_switch_iff
