"""Two-sheet condition (S2): a p-adic probe at the primes p in (n, 2n-1], for n = 3..25.

(S2) says: for n >= 3 the two sheet operators `sheetLE n` and `sheetLIT n` of
`core/Obelisk/Readings/ConeReductions.lean` share no nonzero eigenvalue. Write f_E = chi(L_E)/x and
f_I = chi(L_I^T)/x, both of degree n(n+1)/2 - 1 over Q.

THE RULES, FIXED BEFORE THE FIRST RUN (do not edit them after seeing output)

Rule N (the route proposed for a proof for all n). For a prime p, the p-adic valuations of the
roots of a polynomial are read from its Newton polygon. Call p *slope-separating* at n when no
valuation occurs among the roots of both f_E and f_I. Two polynomials with no common root
valuation have no common root.
  KILL: if for some n in 3..25 no prime p in (n, 2n-1] is slope-separating, the route "separate
  the two spectra by Newton-polygon slopes at a Bertrand prime" is dead, with that n as witness.
  Different powers of p in the denominators of f_E and f_I are NOT separation and are not counted.

Rule R (a finer test, run only to say what a kill of Rule N leaves standing). At a valuation s
shared by the two polygons, each polynomial has a residual polynomial over F_p whose roots are
the residues of alpha^b / p^a over its roots alpha of valuation s = a/b. Call p
*residue-separating* at n when, at every shared valuation, the two residual polynomials are
coprime over F_p. That also excludes a common root.
  KILL: if for some n in 3..25 no prime p in (n, 2n-1] is residue-separating, then no argument
  that looks only at one such prime, to first order, can prove (S2), with that n as witness.
  SURVIVAL at every n is not a proof: it is a pattern at sizes.

Ground truth, independent of both rules: gcd(f_E, f_I) = 1 over Q, certified at each n by a prime
l not dividing either leading coefficient with gcd = 1 over F_l.

WHAT IS COMPUTED, AND HOW IT IS EXACT

A sheet operator is A = C V^-1 with V = diag(vol) and C a symmetric matrix of conductances.
After scaling both by 4n they are integer matrices, and chi(A) = det(xV - C) / det(V). The integer
polynomial N(x) = det(xV - C) is found by its residues modulo primes just below 2^31 (Hessenberg
form, then the Hessenberg recurrence) and the Chinese remainder theorem. The number of primes is
set by a proved bound: every coefficient of N is at most prod_a (V_a + ||C_a||_2) in absolute
value (expand by columns, then Hadamard on each minor). Checks on each N: N(0) = 0, the leading
coefficient is det V, the next one is -tr(A) det V, and for n <= 6 the whole polynomial equals
SymPy's exact characteristic polynomial. The operators are transcribed from the Lean definitions
and compared entrywise with `certs/pbh/verify_schur.py` (itself checked against the arena).

No floats. Run:  python3 engine/arena/certs/s2/newton_probe.py [--min-n 3] [--max-n 25]
Needs NumPy (int64 arithmetic modulo a prime) and, for the n <= 10 cross-checks, SymPy.
`replay_small` below needs neither: `engine/arena/check_certs.py` reruns n = 3, 4, 5 with it.
"""
import argparse
import sys
import time
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "pbh"))
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))


# ---------------------------------------------------------------- the two operators (from Lean)

def coords(n):
    return [(p, q) for p in range(n) for q in range(p + 1)]


def lean_sheet(n, which):
    """Matrix of `sheetLE n` (which = "E") or `sheetLIT n` ("I") on T_n, transcribed term by term
    from ConeReductions.lean. Returns (A, vol): A[row][col] over Q, vol the stationary measure."""
    r = lambda k: F(2 * k + 1, 2 * n)            # coneR
    rh = lambda k: F(k + 1, n)                   # coneRH
    if which == "E":
        vol = lambda p, q: r(p) / 2 if p == q else r(p)
        wts = lambda p, q: (rh(p), rh(p - 1), r(p), r(p))
    else:
        vol = lambda p, q: r(q) / 2 if p == q else r(q)
        wts = lambda p, q: (r(q), r(q), rh(q), rh(q - 1))
    cs = coords(n)
    ix = {c: i for i, c in enumerate(cs)}
    M = len(cs)
    A = [[F(0)] * M for _ in range(M)]
    for (p, q) in cs:
        row = ix[(p, q)]
        up, dn, rt, lf = wts(p, q)
        terms = []
        if p + 1 < n: terms.append((up, (p + 1, q)))
        if q < p:     terms.append((dn, (p - 1, q)))
        if q + 1 <= p: terms.append((rt, (p, q + 1)))
        if 0 < q:     terms.append((lf, (p, q - 1)))
        for w, nb in terms:                      # w * (u(nb)/vol(nb) - u(p,q)/vol(p,q))
            A[row][ix[nb]] += w / vol(*nb)
            A[row][row] -= w / vol(p, q)
    return A, [vol(p, q) for (p, q) in cs]


def integer_pencil(n, A, vol):
    """(Vint, Cint) with A = Cint Vint^-1, both integer, Cint symmetric."""
    M = len(A)
    V = [4 * n * v for v in vol]
    C = [[A[i][j] * V[j] for j in range(M)] for i in range(M)]
    assert all(v.denominator == 1 and v > 0 for v in V)
    assert all(C[i][j].denominator == 1 and C[i][j] == C[j][i] for i in range(M) for j in range(M))
    assert all(sum(C[i][j] for i in range(M)) == 0 for j in range(M))      # columns sum to zero
    return [int(v) for v in V], [[int(c) for c in row] for row in C]


# ---------------------------------------------------------------- det(xV - C) over Z, by CRT

def primes_below(start, count, avoid):
    out, c = [], start
    while len(out) < count:
        c -= 1
        if c % 2 and all(c % d for d in range(3, isqrt(c) + 1, 2)) and all(a % c for a in avoid):
            out.append(c)
    return out


def charpoly_mod(Aint, l):
    """Coefficients (low to high) of det(xI - A) mod the prime l; A an int64 array mod l."""
    import numpy as np
    H = Aint.copy() % l
    M = H.shape[0]
    for k in range(M - 2):
        nz = np.nonzero(H[k + 1:, k])[0]
        if len(nz) == 0:
            continue
        i = k + 1 + int(nz[0])
        if i != k + 1:
            H[[k + 1, i], :] = H[[i, k + 1], :]
            H[:, [k + 1, i]] = H[:, [i, k + 1]]
        inv = pow(int(H[k + 1, k]), l - 2, l)
        m = (H[k + 2:, k] * inv) % l
        if not m.any():
            continue
        H[k + 2:, :] = (H[k + 2:, :] - (m[:, None] * H[k + 1, :][None, :]) % l) % l
        H[:, k + 1] = (H[:, k + 1] + ((H[:, k + 2:] * m[None, :]) % l).sum(axis=1)) % l
    P = np.zeros((M + 1, M + 1), dtype=np.int64)      # P[k] = charpoly of the leading k x k block
    P[0, 0] = 1
    for k in range(1, M + 1):
        t = np.zeros(k, dtype=np.int64)               # t[i] multiplies P[i], i = 0..k-1
        t[k - 1] = int(H[k - 1, k - 1])
        prod = 1
        for i in range(k - 1, 0, -1):                 # entry H[i-1, k-1] times subdiagonal product
            prod = (prod * int(H[i, i - 1])) % l
            t[i - 1] = (int(H[i - 1, k - 1]) * prod) % l
        P[k, 1:] = P[k - 1, :-1]
        P[k] = (P[k] - ((t[:, None] * P[:k]) % l).sum(axis=0)) % l
    return [int(c) for c in P[M]]


def pencil_poly(n, A, vol):
    """N(x) = det(xV - C) in Z[x], low to high, with det V; plus the residues of chi(A) used."""
    import numpy as np
    V, C = integer_pencil(n, A, vol)
    M = len(V)
    bound = 1
    for a in range(M):
        bound *= V[a] + isqrt(sum(C[b][a] ** 2 for b in range(M))) + 1
    need, count = 2 * bound + 1, 1
    while (2 ** 30) ** count <= need:
        count += 1
    ls = primes_below(2 ** 31, count + 1, V + [2])
    detV = 1
    for v in V:
        detV *= v
    Cnp = np.array(C, dtype=np.int64)
    residues, mod, N = {}, 1, [0] * (M + 1)
    for l in ls:
        invV = np.array([pow(v, l - 2, l) for v in V], dtype=np.int64)
        Al = (Cnp % l) * invV[None, :] % l
        chi = charpoly_mod(Al, l)
        residues[l] = chi
        d = detV % l
        res = [(c * d) % l for c in chi]
        inv = pow(mod % l, l - 2, l)
        N = [c + mod * (((rc - c) * inv) % l) for c, rc in zip(N, res)]
        mod *= l
    assert mod > need
    N = [c - mod if c > mod // 2 else c for c in N]
    assert all(abs(c) <= bound for c in N), "a coefficient exceeds the proved bound"
    tr = sum(A[i][i] for i in range(M))
    assert N[0] == 0 and N[M] == detV and F(N[M - 1]) == -tr * detV
    return N, detV, residues


# ---------------------------------------------------------------- Newton polygons at p

def vp(c, p):
    v = 0
    while c % p == 0:
        c //= p
        v += 1
    return v


def newton(coeffs, p):
    """Lower hull of (i, v_p(c_i)); returns edges (i0, v0, i1, v1)."""
    pts = [(i, vp(c, p)) for i, c in enumerate(coeffs) if c != 0]
    hull = []
    for pt in pts:
        while len(hull) >= 2:
            (x1, y1), (x2, y2) = hull[-2], hull[-1]
            if (y2 - y1) * (pt[0] - x1) >= (pt[1] - y1) * (x2 - x1):
                hull.pop()
            else:
                break
        hull.append(pt)
    return [(hull[i][0], hull[i][1], hull[i + 1][0], hull[i + 1][1]) for i in range(len(hull) - 1)]


def root_valuations(coeffs, p):
    """{valuation of a root: (how many roots, residual polynomial over F_p, low to high)}."""
    out = {}
    for (i0, v0, i1, v1) in newton(coeffs, p):
        s = F(v0 - v1, i1 - i0)                   # roots on this edge have valuation s = a/b
        a, b = s.numerator, s.denominator
        res = []
        for j in range((i1 - i0) // b + 1):
            c, e = coeffs[i0 + j * b], v0 - j * a
            res.append(0 if c == 0 or vp(c, p) > e else (c // p ** e) % p)
        assert res[0] and res[-1]
        out[s] = (i1 - i0, res)
    return out


def poly_gcd_deg(f, g, p):
    """Degree of gcd(f, g) over F_p (lists low to high)."""
    def trim(h):
        h = [c % p for c in h]
        while h and h[-1] == 0:
            h.pop()
        return h
    f, g = trim(f), trim(g)
    while g:
        inv = pow(g[-1], p - 2, p)
        while len(f) >= len(g):
            c = (f[-1] * inv) % p
            sh = len(f) - len(g)
            f = trim([fc - c * g[i - sh] if i >= sh else fc for i, fc in enumerate(f)])
            if len(f) < len(g):
                break
        f, g = g, f
    return len(f) - 1


def primes_in(lo, hi):
    return [p for p in range(lo + 1, hi + 1) if p > 1 and all(p % d for d in range(2, isqrt(p) + 1))]


def analyse(n, fE, fI):
    """For each prime p in (n, 2n-1]: (p, valuations of f_E, of f_I, shared ones, shared ones
    whose residual polynomials have a common factor over F_p)."""
    out = []
    for p in primes_in(n, 2 * n - 1):
        vE, vI = root_valuations(fE, p), root_valuations(fI, p)
        shared = sorted(set(vE) & set(vI))
        bad = [s for s in shared if poly_gcd_deg(vE[s][1], vI[s][1], p) > 0]
        out.append((p, vE, vI, shared, bad))
    return out


def charpoly_exact(A):
    """det(xI - A) over Q, low to high, by Faddeev-LeVerrier. Standard library; small sizes."""
    M = len(A)
    c = [F(0)] * M + [F(1)]
    B = [[F(int(i == j)) for j in range(M)] for i in range(M)]
    for k in range(1, M + 1):
        AB = [[sum(A[i][t] * B[t][j] for t in range(M)) for j in range(M)] for i in range(M)]
        c[M - k] = -sum(AB[i][i] for i in range(M)) / k
        B = [[AB[i][j] + (c[M - k] if i == j else 0) for j in range(M)] for i in range(M)]
    return c


def replay_small(n):
    """The same analysis from exact characteristic polynomials over Q, standard library only.
    Returns {p: (valuations of f_E as {valuation: count}, of f_I, shared, bad)}."""
    f = {}
    for which in ("E", "I"):
        A, vol = lean_sheet(n, which)
        detV = 1
        for v in vol:
            detV *= 4 * n * v
        N = [c * detV for c in charpoly_exact(A)]
        assert N[0] == 0 and all(c.denominator == 1 for c in N)
        f[which] = [int(c) for c in N[1:]]
    count = lambda v: {s: v[s][0] for s in v}
    return {p: (count(vE), count(vI), shared, bad) for p, vE, vI, shared, bad in analyse(n, f["E"], f["I"])}


# ---------------------------------------------------------------- one size

def probe(n, verbose=True):
    polys, lead = {}, {}
    for which in ("E", "I"):
        A, vol = lean_sheet(n, which)
        if n <= 10:                                # same operator as the arena-checked one
            import verify_schur
            maker = verify_schur.L_E_closed if which == "E" else verify_schur.L_IT_closed
            _, A2, vol2 = maker(n)
            assert A == A2 and vol == vol2, f"Lean transcription differs from verify_schur at n={n}"
        N, detV, residues = pencil_poly(n, A, vol)
        if n <= 6:
            import sympy as s
            x = s.symbols("x")
            chi = s.Matrix(len(A), len(A), lambda i, j: s.Rational(A[i][j])).charpoly(x).all_coeffs()
            assert [s.Rational(c, detV) for c in reversed(N)] == chi, "CRT result differs from SymPy"
        polys[which], lead[which] = N[1:], (detV, residues)      # f = N / x, up to the unit det V
    # ground truth: gcd(f_E, f_I) = 1 over Q, from one prime l
    l = next(iter(lead["E"][1]))
    assert lead["E"][0] % l and lead["I"][0] % l
    g = poly_gcd_deg(lead["E"][1][l][1:], lead["I"][1][l][1:], l)
    coprime = (g == 0)
    rows, slope_ok, residue_ok = [], [], []
    for p, vE, vI, shared, bad in analyse(n, polys["E"], polys["I"]):
        if not shared: slope_ok.append(p)
        if not bad: residue_ok.append(p)
        fmt = lambda v: "{" + ", ".join(f"{s}: {v[s][0]}" for s in sorted(v)) + "}"
        rows.append(f"    p={p}: valuations E {fmt(vE)}  I {fmt(vI)}  shared {[str(s) for s in shared]}"
                    f"  residual gcd > 1 at {[str(s) for s in bad]}")
    if verbose:
        print(f"n={n}  degree {len(polys['E']) - 1}  gcd(f_E, f_I) over Q: "
              f"{'1 (certified mod ' + str(l) + ')' if coprime else 'NOT certified by ' + str(l)}")
        print("\n".join(rows))
        print(f"    Rule N (slopes): {'separating primes ' + str(slope_ok) if slope_ok else 'NO separating prime'}")
        print(f"    Rule R (residues): {'separating primes ' + str(residue_ok) if residue_ok else 'NO separating prime'}",
              flush=True)
    return coprime, slope_ok, residue_ok


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--min-n", type=int, default=3)
    ap.add_argument("--max-n", type=int, default=25)
    args = ap.parse_args()
    t0, dead_N, dead_R, not_coprime = time.time(), [], [], []
    for n in range(args.min_n, args.max_n + 1):
        coprime, slope_ok, residue_ok = probe(n)
        if not coprime: not_coprime.append(n)
        if not slope_ok: dead_N.append(n)
        if not residue_ok: dead_R.append(n)
    rng = f"n = {args.min_n}..{args.max_n}"
    print(f"\n(S2) gcd(f_E, f_I) = 1 over Q: "
          f"{'certified at every ' + rng if not not_coprime else 'NOT certified at ' + str(not_coprime)}")
    print(f"Rule N: {'KILLED, first witness n = ' + str(dead_N[0]) + '; fails at ' + str(dead_N) if dead_N else 'survives at every ' + rng}")
    print(f"Rule R: {'KILLED, first witness n = ' + str(dead_R[0]) + '; fails at ' + str(dead_R) if dead_R else 'survives at every ' + rng}")
    print(f"seconds: {time.time() - t0:.0f}")
