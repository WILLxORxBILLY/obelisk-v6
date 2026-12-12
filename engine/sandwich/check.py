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

from gapped_boundaries import run as run_gb
stored_gb = json.load(open(os.path.join(here, "certs", "gapped_boundaries.json")))
fresh_gb = json.loads(json.dumps(run_gb(), sort_keys=True))
ok_gb = (
    fresh_gb == stored_gb
    and fresh_gb["d8"]["subgroups"] == 10
    and fresh_gb["d8"]["conjugacy_classes"] == 8
    and fresh_gb["d8"]["anomaly_free_subgroups"] == 8
    and fresh_gb["d8"]["obstructed_subgroups"] == 2
    and fresh_gb["d8"]["anomaly_free_conjugacy_classes"] == 6
    and fresh_gb["d8"]["minimal_boundaries"] == 14
    and fresh_gb["d8"]["gauge_control"]["minimal_boundaries"] == 14
    and fresh_gb["d8"]["null_control_pi_zero"]["anomaly_free_subgroups"] == 10
    and fresh_gb["gt"]["subgroups"] == 54
    and fresh_gb["gt"]["unobstructed_subgroups"] == 37
    and fresh_gb["gt"]["obstructed_subgroups"] == 17
    and fresh_gb["gt"]["null_control_omega_zero_unobstructed"] == 54
)
print("engine/sandwich: gapped-boundaries certificate", "OK" if ok_gb else "FAILED")

from ising_pairing_gram import run as run_ipg
stored_ipg = json.load(open(os.path.join(here, "certs", "ising_pairing_gram.json")))
fresh_ipg = json.loads(json.dumps(run_ipg(), sort_keys=True))
ok_ipg = (
    fresh_ipg == stored_ipg
    and [fresh_ipg["gram_ising"][str(m)]["rank"] for m in range(1, 6)] == [1, 2, 4, 8, 16]
    and fresh_ipg["jw3_in_ker_G3"] is True
    and fresh_ipg["three_halves_witness"]["witness_value"] == "-2475/16"
    and fresh_ipg["rival_controls"]["d_2"]["rank"] == 14
    and fresh_ipg["rival_controls"]["d_1"]["rank"] == 1
    and fresh_ipg["majorana_even8"]["total_basis_rank"] == 64
    and fresh_ipg["majorana_even8"]["pair_parities_vanish"] is True
)
print("engine/sandwich: ising-pairing-gram certificate", "OK" if ok_ipg else "FAILED")

sys.exit(0 if ok and ok4 and ok5 and ok_gb and ok_ipg else 1)
