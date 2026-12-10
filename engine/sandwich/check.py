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

from four_block import run as run4
stored4 = json.load(open(os.path.join(here, "certs", "four_block.json")))
fresh4 = json.loads(json.dumps(run4(), sort_keys=True))
ok4 = (fresh4 == stored4 and fresh4["singular_subspaces_by_rank"] == [1, 135, 1575, 2025, 270]
       and fresh4["odd_codes_by_rank"] == fresh4["catalogue_odd_by_rank"]
       and fresh4["odd_total"] == 382185 and fresh4["even_total"] == 36766
       and fresh4["all_total"] == 418951 and fresh4["catalogue_orbits"] == 935)
print("engine/sandwich: four-block count certificate", "OK" if ok4 else "FAILED")
# The orbit count by Burnside takes about 30 minutes, so it is not recomputed here: the stored
# certificate (replay: python3 engine/sandwich/four_block_orbits.py) must agree with the catalogue.
orb = json.load(open(os.path.join(here, "certs", "four_block_orbits.json")))
cat_ranks = {}
with open(os.path.join(here, "..", "..", "research", "code-boundaries", "four_block_orbits.tsv")) as fh:
    next(fh)
    for line in fh:
        r = line.split("\t")[1]
        cat_ranks[r] = cat_ranks.get(r, 0) + 1
ok5 = (orb["group_order"] == 6144 and orb["orbits"] == 935 and orb["orbits_by_rank"] == cat_ranks)
print("engine/sandwich: four-block orbit certificate (stored)", "OK" if ok5 else "FAILED")
sys.exit(0 if ok and ok4 and ok5 else 1)
