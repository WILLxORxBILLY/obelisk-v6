"""Cone3D(n) observability over ALL rational partner strengths g - exact in Q[g].

Model (verbatim from engine/arena/evaluate.py + engine/arena/hosts.py):
  L(g) = L0 + g*L1,   L0 = generator(h, 0),  L1 = generator(h, 1) - generator(h, 0)
  (generator is affine in g because the only g-term is the partner exchange
   conductance g*(vol[s]+vol[p])/2 added symmetrically.)
  R = fine_pooled(h): n x N reading.  N = n^2 + n sites.
  O_k(g) = [R; R L(g); ...; R L(g)^k],  ((k+1)n) x N.

Claim: rank O_{n+2}(g) = N over Q for EVERY rational g.
Certificate: choose N rows of O_{n+2}(0) that are independent over Q (exact
Fraction echelon).  The corresponding N x N minor M(g) has det in Q[g] of degree
<= sum of block indices of chosen rows.  Evaluate det exactly at deg+1 rational
points (Fraction Bareiss), Lagrange-interpolate to get det M(g) in Q[g], factor,
list rational roots.  rank O(g) = N at rational g iff det M(g) != 0; a nonzero
polynomial in Q[g] vanishes at g only at its rational roots.
"""
import json
import sys
import time
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
import evaluate as EV
import hosts as H


def fine_pooled(h):
    Q = [[F(0)] * len(h.sites) for _ in range(h.n)]
    for a, s in enumerate(h.sites):
        Q[h.y[s]][a] += F(1, 2)
        Q[h.x[s]][a] += F(1, 2)
    return Q


def L0L1(h):
    L0 = EV.generator(h, F(0), transport=bool(h.links))
    L1full = EV.generator(h, F(1), transport=bool(h.links))
    L1 = [[a - b for a, b in zip(r1, r0)] for r1, r0 in zip(L1full, L0)]
    return L0, L1


def rank_q(rows):
    rows = [list(r) for r in rows]
    ncols = len(rows[0]) if rows else 0
    r = 0
    for c in range(ncols):
        p = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        inv = 1 / rows[r][c]
        rows[r] = [x * inv for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                f = rows[i][c]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[r])]
        r += 1
        if r == len(rows):
            break
    return r


def det_q(M):
    """Exact det over Q (Bareiss fraction-free elimination)."""
    M = [list(map(F, row)) for row in M]
    n = len(M)
    sign, prev = 1, F(1)
    for k in range(n - 1):
        if M[k][k] == 0:
            p = next((i for i in range(k + 1, n) if M[i][k]), None)
            if p is None:
                return F(0)
            M[k], M[p] = M[p], M[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) / prev
        prev = M[k][k]
    return sign * M[n - 1][n - 1]


# polynomial in g as coeff list [c0, c1, ...]
def padd_shift(pa, pb):
    """pa + g*pb (both polys)."""
    shifted = [F(0)] + list(pb)
    return padd(pa, shifted)


def pmul_scalar(p, c):
    return [x * c for x in p]


def padd(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else F(0)) + (q[i] if i < len(q) else F(0)) for i in range(n)]


def pmul(p, q):
    if not p or not q:
        return []
    res = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                if b:
                    res[i + j] += a * b
    return res


def peval(p, g):
    acc = F(0)
    for c in reversed(p):
        acc = acc * g + c
    return acc


def build_rows(n, k_sat):
    """Rows of O_{k_sat}(g) as polys in g. Returns (h, rows, N, row_blocks)."""
    h = H.Cone3D(n)
    R = fine_pooled(h)
    L0, L1 = L0L1(h)
    N = len(h.sites)
    L0t = list(zip(*L0))
    L1t = list(zip(*L1))
    # v = R (block 0), as poly rows
    v = [[[x] for x in row] for row in R]
    rows = [row[:] for row in v]
    blocks = [0] * h.n
    for j in range(1, k_sat + 1):
        def matvec(vrows, Lt):
            out = []
            for prow in vrows:
                newrow = []
                for col in Lt:
                    acc = []
                    for a, b in zip(prow, col):
                        if a and b:
                            acc = padd(acc, pmul(a, [b]))
                    newrow.append(acc)
                out.append(newrow)
            return out
        vL0 = matvec(v, L0t)
        vL1 = matvec(v, L1t)
        v = [[padd_shift(a, b) for a, b in zip(r0, r1)] for r0, r1 in zip(vL0, vL1)]
        for row in v:
            rows.append(row)
            blocks.append(j)
    return h, rows, N, blocks


def choose_rows(O0, N):
    chosen, basis = [], []
    for i, row in enumerate(O0):
        if rank_q(basis + [row]) > len(basis):
            basis = basis + [row]
            chosen.append(i)
            if len(chosen) == N:
                break
    return chosen


def lagrange(xs, ys):
    d = len(xs) - 1
    n = d + 1
    M = []
    for i, x in enumerate(xs):
        row, p = [], F(1)
        for _ in range(n):
            row.append(p)
            p *= x
        M.append(row + [ys[i]])
    for c in range(n):
        p = next(i for i in range(c, n) if M[i][c])
        M[c], M[p] = M[p], M[c]
        inv = 1 / M[c][c]
        M[c] = [x * inv for x in M[c]]
        for i in range(n):
            if i != c and M[i][c]:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[c])]
    return [M[i][n] for i in range(n)]


def run(n, cap=300.0, k_sat=None, sympy_check=False):
    t0 = time.time()
    if k_sat is None:
        k_sat = n + 2
    h, rows, N, blocks = build_rows(n, k_sat)
    print(f"[n={n}] N={N} sites; O_{k_sat}(g) is {len(rows)} x {N}")
    O0 = [[peval(p, F(0)) for p in row] for row in rows]
    rk0 = rank_q(O0)
    print(f"[n={n}] rank O_{k_sat}(0) = {rk0}/{N}   ({time.time()-t0:.1f}s)")
    if rk0 < N:
        return {"n": n, "error": "not full at g=0", "rank": rk0}
    ridx = choose_rows(O0, N)
    deg = sum(blocks[i] for i in ridx)
    print(f"[n={n}] N independent rows chosen; det-degree bound {deg}   ({time.time()-t0:.1f}s)")
    npts = deg + 1
    xs = [F(i) for i in range(npts)]
    ys = []
    for x in xs:
        if time.time() - t0 > cap:
            return {"n": n, "error": "time cap", "done": len(ys)}
        M = [[peval(rows[i][c], x) for c in range(N)] for i in ridx]
        ys.append(det_q(M))
    print(f"[n={n}] evaluated det at {npts} points   ({time.time()-t0:.1f}s)")
    coeffs = lagrange(xs, ys)
    while coeffs and coeffs[-1] == 0:
        coeffs.pop()
    d0 = peval(coeffs, F(0))
    # spot check at an extra rational point
    gx = F(2 * npts + 1, 3)
    Mx = [[peval(rows[i][c], gx) for c in range(N)] for i in ridx]
    ok = det_q(Mx) == peval(coeffs, gx)
    print(f"[n={n}] det M(g) degree {len(coeffs)-1}; det M(0)={d0}; check@{gx}: {'OK' if ok else 'MISMATCH'}   ({time.time()-t0:.1f}s)")

    import sympy as sp
    g = sp.symbols('g')
    poly = sp.Poly(sum(sp.Rational(c.numerator, c.denominator) * g**i for i, c in enumerate(coeffs)), g)
    fac = sp.factor_list(poly.as_expr())
    rts = sp.roots(poly.as_expr(), g)
    rat_roots = sorted({sp.nsimplify(r) for r in rts if r.is_Rational}, key=lambda r: sp.Rational(r))
    print(f"[n={n}] factor: {fac}")
    print(f"[n={n}] rational roots: {rat_roots}")

    result = {"n": n, "N": N, "k_sat": k_sat, "rank_at_g0": rk0,
              "det_degree": len(coeffs) - 1, "det_coeffs": [str(c) for c in coeffs],
              "det_factor": str(fac), "rational_roots": [str(r) for r in rat_roots],
              "det_at_0": str(d0), "det_check_ok": bool(ok),
              "rows_used": ridx, "elapsed_s": round(time.time() - t0, 1)}

    if sympy_check:
        # cross-check: rank of O over QQ(g) directly with sympy
        t1 = time.time()
        G = sp.Symbol('g')
        Omat = sp.Matrix([[_sp(rows[i][c], G) for c in range(N)] for i in range(len(rows))])
        rkg = Omat.rank()
        result["rank_over_QQ_g"] = int(rkg)
        print(f"[n={n}] sympy rank over QQ(g) of O_{k_sat}: {rkg}/{N}   ({time.time()-t1:.1f}s)")
        result["sympy_seconds"] = round(time.time() - t1, 1)

    verdict = (rk0 == N) and d0 != 0 and len(rat_roots) == 0
    result["verdict_full_rank_all_rational_g"] = bool(verdict)
    print(f"[n={n}] VERDICT full rank for EVERY rational g: {verdict}   ({time.time()-t0:.1f}s total)")
    return result


def _sp(p, G):
    import sympy as sp
    acc = sp.Integer(0)
    for i, c in enumerate(p):
        acc += sp.Rational(c.numerator, c.denominator) * G**i
    return acc


if __name__ == "__main__":
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, required=True)
    ap.add_argument("--k", type=int, default=None, help="k_sat (default n+2)")
    ap.add_argument("--cap", type=float, default=300.0)
    ap.add_argument("--sympy", action="store_true", help="also compute rank over QQ(g) with sympy")
    a = ap.parse_args()
    res = run(a.n, cap=a.cap, k_sat=a.k, sympy_check=a.sympy)
    out = HERE / f"result_n{a.n}.json"
    out.write_text(json.dumps(res, indent=1))
    print(f"wrote {out}")
