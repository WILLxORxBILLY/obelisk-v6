"""Main driver: for each n, build O_{n+2}(g) as exact polys in g, pick an
N x N minor full-rank at g=0, interpolate det M(g) over Q, factor, rational roots.
Usage: python3 allg_main.py --n 4 [--n 5] [--cap 300] [--k K]
"""
import argparse
import json
import sys
import time
from fractions import Fraction as F
from pathlib import Path

import sympy as sp

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from allg2 import build_rows, choose_rows, det_q, lagrange, peval, rank_q


def run_one(n, k, cap):
    t0 = time.time()
    h, rows, N, blocks = build_rows(n, k)
    tb = time.time() - t0
    O0 = [[peval(p, F(0)) for p in row] for row in rows]
    rk0 = rank_q(O0)
    print(f'[n={n}] N={N} k_sat={k}: O is {len(rows)}x{N}; build {tb:.1f}s; rank(g=0)={rk0}', flush=True)
    if rk0 < N:
        return {'n': n, 'error': 'rank deficit at g=0', 'rank': rk0}
    ridx = choose_rows(O0, N)
    deg = sum(blocks[i] for i in ridx)
    npts = deg + 1
    print(f'[n={n}] minor: {len(ridx)} rows, det-degree bound {deg}, {npts} eval points', flush=True)
    xs = [F(i) for i in range(npts)]
    ys = []
    for x in xs:
        if time.time() - t0 > cap:
            return {'n': n, 'error': 'time cap', 'points_done': len(ys), 'cap': cap}
        M = [[peval(rows[i][c], x) for c in range(N)] for i in ridx]
        ys.append(det_q(M))
    print(f'[n={n}] {npts} dets done {time.time()-t0:.1f}s', flush=True)
    coeffs = lagrange(xs, ys)
    while coeffs and coeffs[-1] == 0:
        coeffs.pop()
    d0 = peval(coeffs, F(0))
    gx = F(2 * npts + 1, 3)
    Mx = [[peval(rows[i][c], gx) for c in range(N)] for i in ridx]
    check_ok = det_q(Mx) == peval(coeffs, gx)
    g = sp.symbols('g')
    expr = sum(sp.Rational(c.numerator, c.denominator) * g**i for i, c in enumerate(coeffs))
    fac = sp.factor_list(expr)
    roots = sp.roots(expr, g)
    rat_roots = sorted({r for r in roots if r.is_Rational}, key=sp.Rational)
    verdict = bool(rk0 == N and d0 != 0 and not rat_roots)
    res = {'n': n, 'N': N, 'k_sat': k, 'rank_at_g0': rk0,
           'det_degree': len(coeffs) - 1, 'det_coeffs': [str(c) for c in coeffs],
           'det_factor': str(fac), 'all_roots': {str(r): m for r, m in roots.items()},
           'rational_roots': [str(r) for r in rat_roots],
           'det_at_0': str(d0), 'det_check_ok': bool(check_ok),
           'rows_used': ridx, 'verdict_full_rank_all_rational_g': verdict,
           'elapsed_s': round(time.time() - t0, 1)}
    print(f'[n={n}] deg det = {res["det_degree"]}; det(0)!={0}: {d0 != 0}; check_ok={check_ok}')
    print(f'[n={n}] factor = {fac}')
    print(f'[n={n}] rational roots = {rat_roots}')
    print(f'[n={n}] VERDICT all-rational-g full rank: {verdict}  ({res["elapsed_s"]}s)', flush=True)
    (HERE / f'result_n{n}.json').write_text(json.dumps(res, indent=1))
    return res


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--n', type=int, action='append', required=True)
    ap.add_argument('--k', type=int, default=None)
    ap.add_argument('--cap', type=float, default=300.0)
    a = ap.parse_args()
    for n in a.n:
        k = a.k if a.k else n + 2
        run_one(n, k, a.cap)
