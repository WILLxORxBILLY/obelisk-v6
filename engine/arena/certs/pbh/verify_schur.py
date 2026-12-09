"""Exact outer-ring Schur reduction and PBH certificates for Cone3D sheets.

Self-contained exact-Fraction sheet operators verified entrywise against
engine/arena/hosts.py and engine/arena/evaluate.py.
"""
from fractions import Fraction as F
from pathlib import Path
import sys
import time

import sympy as s

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import evaluate
import hosts

x = s.symbols('x')


def _coords(n):
    return [(p, q) for p in range(n) for q in range(p + 1)]


def L_E_closed(n):
    r, rh = hosts.rings(n)
    coords = _coords(n)
    ix = {c: a for a, c in enumerate(coords)}
    M = len(coords)
    vol = [r[p] / 2 if p == q else r[p] for (p, q) in coords]
    A = [[F(0)] * M for _ in range(M)]
    for (p, q) in coords:
        a = ix[(p, q)]
        if p + 1 < n:
            b = ix[(p + 1, q)]
            A[b][a] += rh[p] / vol[a]
            A[a][b] += rh[p] / vol[b]
        if p > q and q + 1 < n:
            b = ix[(p, q + 1)]
            A[b][a] += r[p] / vol[a]
            A[a][b] += r[p] / vol[b]
    for a in range(M):
        A[a][a] = -sum(A[b][a] for b in range(M))
    return coords, A, vol


def L_IT_closed(n):
    r, rh = hosts.rings(n)
    coords = _coords(n)
    ix = {c: a for a, c in enumerate(coords)}
    M = len(coords)
    vol = [r[q] / 2 if p == q else r[q] for (p, q) in coords]
    A = [[F(0)] * M for _ in range(M)]
    for (p, q) in coords:
        a = ix[(p, q)]
        if p + 1 < n:
            b = ix[(p + 1, q)]
            A[b][a] += r[q] / vol[a]
            A[a][b] += r[q] / vol[b]
        if q + 1 <= p:
            b = ix[(p, q + 1)]
            A[b][a] += rh[q] / vol[a]
            A[a][b] += rh[q] / vol[b]
    for a in range(M):
        A[a][a] = -sum(A[b][a] for b in range(M))
    return coords, A, vol


def verify_closed_against_arena(n):
    h = hosts.Cone3D(n)
    L = evaluate.generator(h, F(0))
    ix = {s_site: i for i, s_site in enumerate(h.sites)}
    coords = _coords(n)
    M = len(coords)

    e_ids = [ix[('E', p, q)] for (p, q) in coords]
    LE_arena = [[L[a][b] for b in e_ids] for a in e_ids]
    LIT_arena = [
        [L[ix[('I', q, p)]][ix[('I', q2, p2)]] for (p2, q2) in coords]
        for (p, q) in coords
    ]

    cE, AE, volE = L_E_closed(n)
    cI, AIT, volI = L_IT_closed(n)
    assert cE == coords and cI == coords
    assert all(AE[a][b] == LE_arena[a][b] for a in range(M) for b in range(M)), (
        f"L_E_closed mismatch against arena at n={n}"
    )
    assert all(AIT[a][b] == LIT_arena[a][b] for a in range(M) for b in range(M)), (
        f"L_IT_closed mismatch against arena at n={n}"
    )
    assert volE == [h.vol[('E', p, q)] for (p, q) in coords]
    assert volI == [h.vol[('I', q, p)] for (p, q) in coords]


def closed_form_PO_inv(n):
    def entry(j, k):
        if j == k and k < n - 1:
            return s.Integer(2)
        if j == n - 1 and k < n - 1:
            return s.Integer(-1)
        if j == n - 1 and k == n - 1:
            return s.Integer(1)
        return s.Integer(0)

    return s.Matrix(n, n, entry)


def matrices(n, maker):
    coords, A, vol = maker(n)
    M = len(coords)
    C = s.Matrix(M, M, lambda i, j: s.Rational(A[i][j]))
    P = s.zeros(n, M)
    for j, (p, q) in enumerate(coords):
        P[p, j] += s.Rational(1, 2)
        P[q, j] += s.Rational(1, 2)
    inner = [i for i, (p, q) in enumerate(coords) if p < n - 1]
    outer = [i for i, (p, q) in enumerate(coords) if p == n - 1]
    Po = P[:, outer]
    assert Po.det() == s.Rational(1, 2 ** (n - 1))
    Po_inv = Po.inv()
    assert Po_inv == closed_form_PO_inv(n), f"P_O_inv mismatch at n={n}"
    S = C.extract(inner, inner) - C.extract(inner, outer) * Po_inv * P[:, inner]
    return coords, C, P, S, inner, outer


def check(n, maker):
    coords, C, P, S, inner, outer = matrices(n, maker)
    f = s.Poly(C.charpoly(x).as_expr() / x, x)
    h = s.Poly(S.charpoly(x).as_expr(), x)
    g = s.gcd(f, h)
    return f.degree(), h.degree(), g.degree(), s.factor(g.as_expr())


if __name__ == '__main__':
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument('--min-n', type=int, default=2)
    ap.add_argument('--max-n', type=int, default=18)
    args = ap.parse_args()
    for n in range(args.min_n, args.max_n + 1):
        if n <= 10:
            verify_closed_against_arena(n)
        for name, maker in [('A', L_E_closed), ('B', L_IT_closed)]:
            t = time.time()
            fd, hd, gd, gf = check(n, maker)
            print(
                f'n={n} sheet={name}: deg f={fd}, deg charS={hd}, gcd={gd} ({gf}); seconds={time.time()-t:.2f}',
                flush=True,
            )
            assert gd == 0
    print('ALL EXACT SCHUR/PBH CHECKS PASSED')
