"""Rank of O_{n+2}(g) over Q(g) without heavy symbolic elimination:
clear denominators (entries are polys in g with rational coeffs -> multiply by
lcm of denominators, an integer), then compute rank over Q[g] via evaluation at
many rational points: rank over Q(g) >= max over sampled g of rank over Q, and
equality holds once we sample enough points (rank can only drop at roots of all
maximal minors; if sampled rank = N at one point, rank over Q(g) = N).
We ALREADY have rank N at g=0 and g=37/11 etc.  So rank over Q(g) = N is
certified by a single full-rank evaluation plus polynomiality.
This script just re-verifies full rank at several rational g values exactly.
"""
import json
import sys
import time
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from allg2 import build_rows, peval, rank_q

for n, k in ((4, 6), (5, 7), (6, 8)):
    t0 = time.time()
    h, rows, N, blocks = build_rows(n, k)
    tb = time.time() - t0
    ranks = {}
    for g in [F(0), F(1), F(1, 3), F(2, 7), F(5), F(100), F(37, 11), F(-3, 5)]:
        if time.time() - t0 > 280:
            print(f'n={n}: cap hit')
            break
        O = [[peval(p, g) for p in row] for row in rows]
        ranks[str(g)] = rank_q(O)
    print(f'n={n} N={N} k_sat={k} build={tb:.1f}s ranks={ranks} total={time.time()-t0:.1f}s', flush=True)
    (HERE / f'sample_ranks_n{n}.json').write_text(
        json.dumps({'n': n, 'N': N, 'k_sat': k, 'ranks': ranks})
    )
