"""Full-gate check: recompute the two-port certificate and compare with certs/two_port_ess.json."""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from two_port_ess import run

here = os.path.dirname(os.path.abspath(__file__))
stored = json.load(open(os.path.join(here, "certs", "two_port_ess.json")))
fresh = json.loads(json.dumps(run(), sort_keys=True))
ok = (fresh == stored and fresh["closed_form_mismatches"] == 0
      and fresh["swap_covariance_failures"] == 0 and fresh["cells_with_stable_set_not_one_half"] == 0
      and fresh["null_control_games_not_covariant_without_swap"] > 0)
print("engine/games: two-port ESS certificate", "OK" if ok else "FAILED")
sys.exit(0 if ok else 1)
