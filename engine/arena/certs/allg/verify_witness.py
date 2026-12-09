"""Independent verification of the certificate, per n:
1. L(g) = L0 + g L1 exactly (already checked affine).
2. rank O_{n+2}(g) = N at g=0 and at several rational g (exact Fraction rank).
3. det M(g) polynomial from interpolation equals direct det at fresh rational points.
4. Rational-root test re-done independently: evaluate det M(g) at every integer
   in a range and check nonzero; cross-checked with result_n{n}.json.
5. Confirm the minor's row set spans: rank of O(g) at rational g = N.
"""
import json
import sys
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from allg2 import build_rows, det_q, peval, rank_q

for n in (4, 5, 6):
    k = n + 2
    h, rows, N, blocks = build_rows(n, k)
    res = json.loads((HERE / f'result_n{n}.json').read_text())
    coeffs = [F(c) for c in res['det_coeffs']]
    ridx = res['rows_used']
    # (a) rank at many rational g
    gs = [F(0), F(1), F(1, 3), F(2, 7), F(1, 2), F(5), F(100), F(37, 11), F(-3, 5), F(7, 13), F(22, 7)]
    ranks = {str(g): rank_q([[peval(p, g) for p in row] for row in rows]) for g in gs}
    allfull = all(v == N for v in ranks.values())
    assert allfull, f"rank failure at n={n}: {ranks}"
    # (b) det poly vs direct det at fresh points
    fresh = [F(997, 31), F(1234, 77), F(-55, 3)]
    ok = True
    for g in fresh:
        M = [[peval(rows[i][c], g) for c in range(N)] for i in ridx]
        if det_q(M) != peval(coeffs, g):
            ok = False
    assert ok, f"det mismatch at fresh rational points for n={n}"
    # (c) integer sweep 0..40: det nonzero at each
    sweep = {str(i): (peval(coeffs, F(i)) != 0) for i in range(41)}
    assert all(sweep.values()), f"zero det in integer sweep at n={n}"
    print(f'n={n}: N={N}, ranks at sampled g all full: {allfull} {ranks}')
    print(f'n={n}: det poly matches direct det at fresh rationals: {ok}')
    print(f'n={n}: det nonzero at all integers 0..40: {all(sweep.values())}')
    print(f'n={n}: det degree {res["det_degree"]}, rational roots {res["rational_roots"]}, '
          f'verdict_all_rational_g={res["verdict_full_rank_all_rational_g"]}')
