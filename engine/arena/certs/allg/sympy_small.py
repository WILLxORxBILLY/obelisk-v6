"""sympy rank over QQ(g) of O_k(g) for a SMALL case to demonstrate the field-rank
route works (n=2 or n=3 Cone3D), since n=4 timed out. Also note: rank of O over QQ(g)
is >= rank at any single rational specialization; we already have rank N at g=0, so
rank over QQ(g) = N is certified. This script demonstrates on n=2, 3.
"""
import json
import sys
import time
from pathlib import Path

import sympy as sp

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from allg2 import _sp, build_rows

for n, k in ((2, 4), (3, 5)):
    t0 = time.time()
    h, rows, N, blocks = build_rows(n, k)
    G = sp.Symbol('g')
    Omat = sp.Matrix([[_sp(rows[i][c], G) for c in range(N)] for i in range(len(rows))])
    r = Omat.rank()
    print(f'n={n}: N={N}, sympy rank over QQ(g) of O_{k}(g) = {r} ({time.time()-t0:.1f}s)', flush=True)
    (HERE / f'sympy_rank_n{n}.json').write_text(
        json.dumps({'n': n, 'N': N, 'k': k, 'rank_over_QQ_g': int(r)})
    )
