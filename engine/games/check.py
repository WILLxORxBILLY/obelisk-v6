"""Full-gate check: recompute the games certificates and compare with certs/*.json."""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import two_port_ess, port_graph, triangle_graph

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
print("engine/games: two-port ESS certificate", "OK" if ok1 else "FAILED")
print("engine/games: triangles, stars and linking certificate", "OK" if ok3 else "FAILED")
print("engine/games: port-graph congestion certificate", "OK" if ok2 else "FAILED")
sys.exit(0 if ok1 and ok2 and ok3 else 1)
