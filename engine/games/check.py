"""Full-gate check: recompute the games certificates and compare with certs/*.json."""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import two_port_ess, port_graph, triangle_graph, commutator, cubic, three_strategy, complex_ports, hypergraph, response_game, two_cells, chsh, ghz, magic_square, shared_parity, two_port_gluing, parity_wyner

here = os.path.dirname(os.path.abspath(__file__))


def same(mod, name):
    stored = json.load(open(os.path.join(here, "certs", name)))
    fresh = json.loads(json.dumps(mod.run(), sort_keys=True))
    return fresh == stored, fresh


ok1, t = same(two_port_ess, "two_port_ess.json")
ok1 = ok1 and t["closed_form_mismatches"] == 0 and t["swap_covariance_failures"] == 0 \
    and t["cells_with_stable_set_not_one_half"] == 0 and t["null_control_games_not_covariant_without_swap"] > 0
ok2, g = same(port_graph, "port_graph.json")
ok2 = ok2 and g["rosenthal_failures"] == 0 and g["rest_mismatch_equal_degree"] == 0 \
    and g["rest_mismatch_regular_parts"] == 0 and g["linearisation_mismatches"] == 0 \
    and g["cycle_vector_failures"] == 0 and g["rest_graphs_stable"] == 0 \
    and g["null_coordination_cycle_directions_stable"] == g["rest_graphs_breaking_along_a_cycle"] > 0
ok3, tg = same(triangle_graph, "triangle_graph.json")
ok3 = ok3 and tg["star_nonzero"] == 0 and tg["triangle_formula_failures"] == 0 \
    and tg["coboundary_mismatch_triangle_free"] == 0 and tg["linking_changes_field"] == 0 \
    and tg["control_contact_game_cyclic"] == 0
ok4, cm = same(commutator, "commutator.json")
pop, rp, spl = cm["population"], cm["replicator"], cm["splits"]
ok4 = ok4 and all(pop[k] == 0 for k in ("sq_changed", "sum_changed", "pair_changed", "triple_changed",
                                         "cross_changed", "ports_lost")) \
    and pop["euler_sq_changed"] > 0 and rp["mismatch"] == 0 and rp["interior_rest_and_commutator"] == 0 \
    and all(spl[k] == 0 for k in ("portswap_not_conjugation", "zerosum_J_mismatch", "common_J_mismatch"))
ok5, cu = same(cubic, "cubic.json")
ok5 = ok5 and all(cu[k] == 0 for k in ("rest_mismatch", "disc_mismatch", "linked_mismatch", "cross_mismatch",
                                       "swap_mismatch", "stability_mismatch", "hessian_mismatch",
                                       "form_class_mismatch", "kl_mismatch")) \
    and cu["interior_cross_ratios_up_to_inversion"] > 1
ok6, ts = same(three_strategy, "three_strategy.json")
ok6 = ok6 and all(ts[k] == 0 for k in ("candidate_not_rest", "reconstruct_failures", "same_invariants_not_multiple",
                                       "conservation_failures", "rps_invariant_failure", "linking_mismatch")) \
    and ts["count_histogram"].get("7", 0) > 0 and ts["zero_sum_with_interior_rest"] > 0
ok7, cp = same(complex_ports, "complex_ports.json")
ok7 = ok7 and all(cp[k] == 0 for k in ("invariance_failures", "swap_flip_failures", "tau_failures",
                                       "concyclic_mismatch", "separation_mismatch", "real_resultant_failures",
                                       "star_nonzero", "triangle_failures")) and cp["concyclic_not_linked"] > 0
ok8, hg = same(hypergraph, "hypergraph.json")
ok8 = ok8 and hg["rosenthal_failures"] == 0 and hg["rest_mismatch"] == 0 and hg["config_failures"] == 0 \
    and hg["uniform_rest"] > 0
ok9, rg = same(response_game, "response_game.json")
ok9 = ok9 and all(rg[k] == 0 for k in ("harmonic_not_strict_max", "sharp_strict_max", "odds_failures",
                                       "crossing_failures", "collision_below_half", "runs_not_crossing",
                                       "coord_tau_failures", "one_bit_not_harmonic")) \
    and rg["below_one_bit_without_identity_majority"] > 0
ok10, tc = same(two_cells, "two_cells.json")
ok10 = ok10 and all(tc[k] == 0 for k in ("blind_failures", "product_failures", "bell_failures",
                                         "coupling_failures", "orthogonality_failures", "uncoupled_differ",
                                         "coupled_mean_failures")) and tc["Y_sees_Q"] == 1
ok11, ch = same(chsh, "chsh.json")
from fractions import Fraction as _F
ok11 = ok11 and ch["square_identity_failures"] == 0 and ch["bound_violations"] == 0 \
    and ch["value_correct"] == 1 and ch["classical_max_wins"] == 3 and _F(ch["max_S2"]) < 8
ok12, gz = same(ghz, "ghz.json")
ok12 = ok12 and gz["lagrangians"] == 135 and gz["ghz_is_lagrangian"] == 1 and gz["ghz_is_real"] == 1 \
    and gz["quantum_certain"] == 1 and gz["classical_max_wins"] == 3
ok13, ms = same(magic_square, "magic_square.json")
ok13 = ok13 and ms["commute_failures"] == 0 and ms["product_failures"] == 0 and ms["classical_max_wins"] == 8 \
    and ms["quantum_agree_all"] == 1 and ms["row3_closers"] == ["JJ"] and ms["Q_orthogonal_to_local"] == 1
ok14, sp = same(shared_parity, "shared_parity.json")
ok14 = ok14 and all(sp[k] == 0 for k in ("marginal_failures", "port_failures", "entropy_failures", "cells_failures")) \
    and sp["null_pair_law_seen_by_pair_marginal"] == sp["null_cases"] > 0
ok15, tg2 = same(two_port_gluing, "two_port_gluing.json")
ok15 = ok15 and all(tg2[k] == 0 for k in ("series_failures", "parallel_failures", "agree_failures",
                                          "duality_failures", "split_failures", "rank_failures")) \
    and tg2["null_unconditioned_differs"] > 0
ok16, pw = same(parity_wyner, "parity_wyner.json")
ok16 = ok16 and all(c["supporting_lines_certified"] for c in pw["cases"]) \
    and all(c["line_minorant_certified"] and c["control_steeper_line_violated"]
            and c["control_single_source_dearer"] for c in pw["cases"] if c["n"] >= 3) \
    and all(c["C_at_one_bits"] == c["n"] - 1 for c in pw["cases"])
print("engine/games: noisy parity common information certificate", "OK" if ok16 else "FAILED")
print("engine/games: two-port gluing certificate", "OK" if ok15 else "FAILED")
print("engine/games: shared parity certificate", "OK" if ok14 else "FAILED")
print("engine/games: two-port ESS certificate", "OK" if ok1 else "FAILED")
print("engine/games: magic square certificate", "OK" if ok13 else "FAILED")
print("engine/games: GHZ certificate", "OK" if ok12 else "FAILED")
print("engine/games: CHSH certificate", "OK" if ok11 else "FAILED")
print("engine/games: two cells certificate", "OK" if ok10 else "FAILED")
print("engine/games: response game certificate", "OK" if ok9 else "FAILED")
print("engine/games: hypergraph certificate", "OK" if ok8 else "FAILED")
print("engine/games: complex ports certificate", "OK" if ok7 else "FAILED")
print("engine/games: three-strategy certificate", "OK" if ok6 else "FAILED")
print("engine/games: cubic of a game certificate", "OK" if ok5 else "FAILED")
print("engine/games: commutator flow certificate", "OK" if ok4 else "FAILED")
print("engine/games: triangles, stars and linking certificate", "OK" if ok3 else "FAILED")
print("engine/games: port-graph congestion certificate", "OK" if ok2 else "FAILED")
sys.exit(0 if ok1 and ok2 and ok3 and ok4 and ok5 and ok6 and ok7 and ok8 and ok9 and ok10 and ok11 and ok12 and ok13 and ok14 and ok15 and ok16 else 1)
