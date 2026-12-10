"""Full-gate check: recompute the two-block code-boundary certificate and compare with
certs/code_boundaries.json."""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from code_boundaries import run

here = os.path.dirname(os.path.abspath(__file__))
stored = json.load(open(os.path.join(here, "certs", "code_boundaries.json")))
fresh = json.loads(json.dumps(run(), sort_keys=True))
ok = (fresh == stored and fresh["codes"] == 67 and fresh["odd"] == 45 and fresh["even"] == 22
      and fresh["annulus_histogram"] == {"1": 432, "2": 720, "4": 612, "8": 216, "16": 45}
      and len(fresh["residual_signatures"]) == 1
      and fresh["null_control_self_dual_for_zero_form"] == 0
      and fresh["ramond_trace_is_plus_minus_annulus"] == 2025
      and fresh["ramond_sign_rule_holds"] == 2025 and fresh["ramond_trace_negative"] == 432)
print("engine/sandwich: code-boundary certificate", "OK" if ok else "FAILED")
sys.exit(0 if ok else 1)
