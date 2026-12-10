"""Two-sheet condition (S2): two routes to a proof for every n, tested exactly at sizes.

(S2) says: for n >= 3 the sheet operators `sheetLE n` and `sheetLIT n` of
`core/Obelisk/Readings/ConeReductions.lean` share no nonzero eigenvalue. This script tests two routes
that `OPEN.md` (Track T, obstructions 1 to 6) had not closed. It does not rerun any of those six.

THE OBJECTS

Density form of the two eigen-equations (`sheetLE_eigen_density_eq`, `sheetLIT_eigen_density_eq`
of `ConeSpectralPBH.lean`), on T_n = {(p, q) : q <= p < n}, with m = 1/2 on the diagonal, 1 off it:
  E:  m (2p+1) lam x(p,q) = sum over the neighbours c of (p,q) of w (x(c) - x(p,q)),
      w = 2(p+1) to (p+1,q), 2p to (p-1,q), 2p+1 to (p,q+1) and to (p,q-1);
  I:  m (2q+1) lam y(p,q) = the same with w = 2q+1 to (p+1,q) and (p-1,q), 2(q+1) to (p,q+1),
      2q to (p,q-1).
So each sheet is a pencil  K x = lam M x  with M diagonal positive and K symmetric.

The taper family (the brief's Route B). Replace the ring weight 2p+1 by  n + eps (2p+1-n)  and the
face weight 2(p+1) by  n + eps (2p+2-n)  (the same in q for the I sheet). At eps = 1 this is
Cone3D(n) (times n, which cancels); at eps = 0 every weight is n and the two sheets are the same
operator. Write E_n(eps), I_n(eps), and F_E(lam, eps) = det(lam M - K)/lam.

THE RULES, FIXED BEFORE THE FIRST RUN (do not edit them after seeing output)

Fact B0 (checked, not a route). I_n(eps) is E_n(-eps) after the relabelling
(p, q) -> (n-1-q, n-1-p) of T_n. So (S2) at n says: E_n(1) and E_n(-1) share no nonzero eigenvalue.
  If B0 fails at some n the rest of Route B is not run for that n.

Rule B1 (trace powers). D_k(n) = tr(L_E^k) - tr(L_I^k). A trace power compares the two spectra as
multisets. It can show they are not equal; it cannot show they share no element.
  KILL, by logic, before any run: no trace-power identity proves (S2). The run prints D_1, D_2
  only to record that the two spectra differ.

Rule B2 (the two spectra stay apart along the taper). For real eps in (0, 1] both pencils have
positive mass and real spectrum. The route: the spectra separate when the taper is turned on and
never meet again up to eps = 1, by an argument monotone or continuous in eps.
  KILL: if for some n in the tested range there is a real eps in (0, 1) at which E_n(eps) and
  I_n(eps) share a nonzero eigenvalue, the route is dead with that n as witness: (S2) is then
  false for a cone of intermediate taper, so no argument that works for every taper in (0, 1] can
  prove it.
  How it is decided: rho_n(eps) = Res_lam(F_E(lam, eps), F_E(lam, -eps)), an integer polynomial
  in eps, is computed exactly; with rho_n = eps^a sigma_n, sigma_n(0) != 0, the real roots of
  sigma_n in (0, 1) are counted by Sturm's theorem. A root is a shared nonzero eigenvalue or a
  point where a leading coefficient vanishes; leading coefficients are products of masses and do
  not vanish on (0, 1].
  SURVIVAL (no root in (0, 1) at every tested n) is a pattern at sizes, not a proof.

Rule B3 (a resultant with a sign). If sigma_n, written in t = eps^2, has all coefficients of one
sign, it has no positive root and (S2) holds at every real taper, by a positivity statement.
  KILL: at the first n where the coefficients of sigma_n in t do not have one sign.

Rule A1 (a fixed functional on the sensor). T_E = triP(range L_E), T_I = triP(range L_I^T) are
subspaces of Q^n. If T_E and T_I meet only in 0, then triP(u + v) = 0 forces triP(u) = 0 and
triP(v) = 0, and the proved single-sheet statements give u = v = 0 with no spectral input.
  KILL: at the first n with T_E and T_I meeting in more than 0.

Rule A2 (is the joint statement really weaker than (S2)?). The joint statement is: L_E u = lam u,
L_I^T v = lam v, triP(u + v) = 0, lam != 0 imply u = v = 0. It follows from (S2). Test whether it
needs (S2): at a taper where the two sheets DO share a nonzero eigenvalue, is there a blind pair?
  Decided at the shared eigenvalues found under Rule B2 (real eps), and, if there are none, at
  points (eps, lam) of the family over a finite field F_l that lift to characteristic 0.
  SURVIVAL of Route A as its own target: at some shared eigenvalue the stacked matrix
  [lam M_E - K_E, 0; 0, lam M_I - K_I; triP M_E, triP M_I] has full column rank (no blind pair).
  KILL of the distinction: at every shared eigenvalue tested the rank drops. Then in this family
  the joint statement is (S2) and Route A is not a second route.

The literal proposal "boundary and corner mass equations on the pair (u, v)" is the coupled
row and column balance that obstruction 3 already closes (2n equations, 3n - 1 unknowns). It is
not rerun here.

No floats decide anything. Run:  python3 engine/arena/certs/s2/taper_probe.py [--max-n 5]
Needs SymPy. About a minute at --max-n 4; n = 5 takes longer (see the log).
"""
import argparse
import sys
import time
from fractions import Fraction as Fr

import sympy as sp

lam, eps = sp.symbols("lam eps")


def cells(n):
    return [(p, q) for p in range(n) for q in range(p + 1)]


def pencil(n, which, e):
    """(M, K) of the sheet `which` at taper e (a number or the symbol eps), both multiplied by 2
    so that they are integral for integer e: K x = lam M x, M diagonal (a list), K symmetric with
    zero row sums."""
    ring = lambda k: n + e * (2 * k + 1 - n)        # n * r_k(eps)
    face = lambda k: n + e * (2 * k + 2 - n)        # n * rhat_k(eps), the face between k and k+1
    cs = cells(n)
    ix = {c: i for i, c in enumerate(cs)}
    N = len(cs)
    M = [0] * N
    K = [[0] * N for _ in range(N)]
    for (p, q) in cs:
        i = ix[(p, q)]
        k = p if which == "E" else q
        M[i] = (1 if p == q else 2) * ring(k)
        nb = []
        if which == "E":
            if p + 1 < n: nb.append((face(p), (p + 1, q)))
            if q < p: nb.append((face(p - 1), (p - 1, q)))
            if q + 1 <= p: nb.append((ring(p), (p, q + 1)))
            if 0 < q: nb.append((ring(p), (p, q - 1)))
        else:
            if p + 1 < n: nb.append((ring(q), (p + 1, q)))
            if q < p: nb.append((ring(q), (p - 1, q)))
            if q + 1 <= p: nb.append((face(q), (p, q + 1)))
            if 0 < q: nb.append((face(q - 1), (p, q - 1)))
        for w, c in nb:
            K[i][ix[c]] += 2 * w
            K[i][i] -= 2 * w
    return M, K


def lean_density_check(n):
    """At eps = 1 the pencil is the Lean density equation, entry by entry (times 2)."""
    for which in "EI":
        M, K = pencil(n, which, 1)
        cs = cells(n)
        ix = {c: i for i, c in enumerate(cs)}
        for (p, q) in cs:
            i = ix[(p, q)]
            k = p if which == "E" else q
            assert M[i] == (1 if p == q else 2) * (2 * k + 1)
            if which == "E":
                want = {(p + 1, q): 2 * (p + 1) if p + 1 < n else None,
                        (p - 1, q): 2 * p if q < p else None,
                        (p, q + 1): 2 * p + 1 if q + 1 <= p else None,
                        (p, q - 1): 2 * p + 1 if 0 < q else None}
            else:
                want = {(p + 1, q): 2 * q + 1 if p + 1 < n else None,
                        (p - 1, q): 2 * q + 1 if q < p else None,
                        (p, q + 1): 2 * (q + 1) if q + 1 <= p else None,
                        (p, q - 1): 2 * q if 0 < q else None}
            for c, w in want.items():
                if w is not None:
                    assert K[i][ix[c]] == 2 * w, (n, which, p, q, c)
            assert sum(K[i]) == 0
    return True


def charpoly_int(M, K):
    """Integer coefficients (low to high) of det(lam M - K), for integer M (diagonal, no zero
    entry) and integer K: det(M) times the characteristic polynomial of M^-1 K, which is found by
    the Faddeev-LeVerrier recurrence over Q."""
    N = len(M)
    assert all(m != 0 for m in M)
    A = [[Fr(K[i][j], M[i]) for j in range(N)] for i in range(N)]
    c = [Fr(0)] * (N + 1)
    c[N] = Fr(1)
    Mk = [[Fr(int(i == j)) for j in range(N)] for i in range(N)]
    for k in range(1, N + 1):
        AM = [[sum(A[i][r] * Mk[r][j] for r in range(N)) for j in range(N)] for i in range(N)]
        c[N - k] = -sum(AM[i][i] for i in range(N)) / k
        Mk = [[AM[i][j] + (c[N - k] if i == j else 0) for j in range(N)] for i in range(N)]
    assert all(Mk[i][j] == 0 for i in range(N) for j in range(N))          # Cayley-Hamilton
    dM = 1
    for m in M:
        dM *= m
    out = [x * dM for x in c]
    assert all(x.denominator == 1 for x in out)
    return [int(x) for x in out]


def masses_nonzero(n, e):
    return all(m != 0 for w in "EI" for m in pencil(n, w, e)[0]) and \
        all(m != 0 for m in pencil(n, "E", -e)[0])


def F_poly(n, which, e):
    """det(lam M - K)/lam at integer taper e (no mass zero), as a SymPy Poly in lam over Z."""
    M, K = pencil(n, which, e)
    co = charpoly_int(M, K)
    assert co[0] == 0, "the constants are in the kernel"
    return sp.Poly(list(reversed(co[1:])), lam, domain="ZZ")


# ---------------------------------------------------------------- Fact B0

def reflection_holds(n):
    """M_I(eps), K_I(eps) equal M_E(-eps), K_E(-eps) after (p,q) -> (n-1-q, n-1-p), symbolically."""
    ME, KE = pencil(n, "E", -eps)
    MI, KI = pencil(n, "I", eps)
    cs = cells(n)
    ix = {c: i for i, c in enumerate(cs)}
    s = [ix[(n - 1 - q, n - 1 - p)] for (p, q) in cs]
    ok = all(sp.expand(MI[s[i]] - ME[i]) == 0 for i in range(len(cs)))
    ok = ok and all(sp.expand(KI[s[i]][s[j]] - KE[i][j]) == 0
                    for i in range(len(cs)) for j in range(len(cs)))
    return ok


# ---------------------------------------------------------------- Rule B1

def trace_powers(n):
    out = []
    for which in "EI":
        M, K = pencil(n, which, 1)
        N = len(M)
        A = [[Fr(K[i][j], M[i]) for j in range(N)] for i in range(N)]      # M^-1 K
        t1 = sum(A[i][i] for i in range(N))
        t2 = sum(A[i][j] * A[j][i] for i in range(N) for j in range(N))
        out.append((t1, t2))
    return out[0][0] - out[1][0], out[0][1] - out[1][1]


# ---------------------------------------------------------------- Rules B2, B3

def rho_values(n, ks):
    """rho_n(k) = Res_lam(F_E(lam, k), F_E(lam, -k)) at the integers k, exactly."""
    out = {}
    for k in ks:
        out[k] = int(sp.resultant(F_poly(n, "E", k), F_poly(n, "E", -k)))
    return out


def interpolate(xs, ys):
    """Coefficients (low to high, Fractions) of the polynomial of degree < len(xs) through the
    points, by Newton's divided differences."""
    m = len(xs)
    dd = [Fr(y) for y in ys]
    for j in range(1, m):
        for i in range(m - 1, j - 1, -1):
            dd[i] = (dd[i] - dd[i - 1]) / (xs[i] - xs[i - 1 - (j - 1)])
    poly = [Fr(0)]
    for i in range(m - 1, -1, -1):                 # Horner in the Newton basis
        new = [Fr(0)] * (len(poly) + 1)
        for d, c in enumerate(poly):
            new[d + 1] += c
            new[d] -= c * xs[i]
        new[0] += dd[i]
        poly = new
    while len(poly) > 1 and poly[-1] == 0:
        poly.pop()
    return poly


def sigma_poly(n, log):
    """sigma_n as a Poly in t = eps^2 over Z: rho_n(eps) = eps^s * t^a * sigma_n(t), s in {0, 1},
    sigma_n(0) != 0. Returns (s, a, sigma, deg_bound)."""
    N = n * (n + 1) // 2
    s = ((N - 1) * (N - 1)) % 2                    # rho(-eps) = (-1)^((N-1)^2) rho(eps)
    bound = N * (N - 1)                            # degree of rho in eps is at most 2N(N-1)
    pts = [k for k in range(1, 4 * bound) if masses_nonzero(n, k)][:bound + 3]
    t0 = time.time()
    vals = rho_values(n, pts)
    log(f"    {len(pts)} exact resultants in {time.time() - t0:.1f}s")
    xs = [Fr(k * k) for k in pts]
    ys = [Fr(vals[k], k ** s) for k in pts]
    co = interpolate(xs[:-2], ys[:-2])             # degree at most `bound`, from bound + 1 points
    for x, y in zip(xs[-2:], ys[-2:]):             # two spare points must lie on it
        assert sum(c * x ** d for d, c in enumerate(co)) == y, "interpolation degree bound wrong"
    assert all(c.denominator == 1 for c in co)
    a = 0
    while co[a] == 0:
        a += 1
    t = sp.symbols("t")
    sigma = sp.Poly([int(c) for c in reversed(co[a:])], t, domain="ZZ")
    return s, a, sigma, bound


def real_roots_report(sigma, n):
    """Numbers of real roots of sigma (in t = eps^2) on (0,1), at 1, and on (1, (n/(n-1))^2)."""
    t = sigma.gen
    sq = sp.Poly(sp.sqf_part(sigma.as_expr()), t, domain="ZZ")
    at1 = int(sigma.eval(1) == 0)
    top = sp.Rational(n * n, (n - 1) * (n - 1))
    inside = sq.count_roots(0, 1) - at1 - int(sq.eval(0) == 0)
    beyond = sq.count_roots(1, top) - at1 - int(sq.eval(top) == 0)
    return inside, at1, beyond, sq


def isolate_small(sq, hi):
    """Isolating intervals (in t) of the real roots of sq in (0, hi)."""
    return [iv for iv, _ in sq.intervals() if iv[1] > 0 and iv[0] < hi]


# ---------------------------------------------------------------- Rule A1

def rank_Q(rows):
    """Rank over Q of a list of rows of Fractions, by elimination."""
    rows = [list(r) for r in rows]
    rk, col, ncol = 0, 0, len(rows[0]) if rows else 0
    while rk < len(rows) and col < ncol:
        piv = next((i for i in range(rk, len(rows)) if rows[i][col] != 0), None)
        if piv is None:
            col += 1
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        pv = rows[rk][col]
        for i in range(rk + 1, len(rows)):
            if rows[i][col] != 0:
                f = rows[i][col] / pv
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[rk])]
        rk += 1
        col += 1
    return rk


def sensor_rows(n):
    """triP on raw masses u: bin k is half of (row k mass + column k mass) of the triangle."""
    cs = cells(n)
    return [[Fr((p == k) + (q == k), 2) for (p, q) in cs] for k in range(n)]


def image_spaces(n):
    """Spanning vectors of T_E and T_I in Q^n: triP applied to the columns of L = K M^-1 (the
    operator on raw masses u = M x)."""
    out = []
    P = sensor_rows(n)
    for which in "EI":
        M, K = pencil(n, which, 1)
        N = len(M)
        cols = [[Fr(K[i][j], M[j]) for i in range(N)] for j in range(N)]       # columns of K M^-1
        out.append([[sum(P[k][i] * c[i] for i in range(N)) for k in range(n)] for c in cols])
    return out


def rule_A1(n):
    TE, TI = image_spaces(n)
    dE, dI, dsum = rank_Q(TE), rank_Q(TI), rank_Q(TE + TI)
    return dE, dI, dE + dI - dsum                  # the last is dim(T_E meet T_I)


# ---------------------------------------------------------------- Rule A2

def stacked_rank_mod(n, e, lm, l):
    """Rank over F_l of the stacked matrix at taper e and eigenvalue lm (integers mod l)."""
    ME, KE = pencil(n, "E", e)
    MI, KI = pencil(n, "I", e)
    N = len(ME)
    P = sensor_rows(n)
    rows = []
    for i in range(N):
        rows.append([((lm * ME[i] if i == j else 0) - KE[i][j]) % l for j in range(N)] + [0] * N)
    for i in range(N):
        rows.append([0] * N + [((lm * MI[i] if i == j else 0) - KI[i][j]) % l for j in range(N)])
    for k in range(n):                             # 2 * triP on raw masses u = M x / 2
        rows.append([int(2 * P[k][j]) * ME[j] % l for j in range(N)] +
                    [int(2 * P[k][j]) * MI[j] % l for j in range(N)])
    return rank_mod(rows, l), 2 * N


def rank_mod(rows, l):
    rows = [list(r) for r in rows]
    rk, col, ncol = 0, 0, len(rows[0])
    while rk < len(rows) and col < ncol:
        piv = next((i for i in range(rk, len(rows)) if rows[i][col] % l), None)
        if piv is None:
            col += 1
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][col], l - 2, l)
        for i in range(rk + 1, len(rows)):
            if rows[i][col] % l:
                f = rows[i][col] * inv % l
                rows[i] = [(a - f * b) % l for a, b in zip(rows[i], rows[rk])]
        rk += 1
        col += 1
    return rk


def det_int(rows):
    """Determinant of a square integer matrix, by fraction-free (Bareiss) elimination."""
    A = [list(r) for r in rows]
    m, sign, prev = len(A), 1, 1
    for k in range(m - 1):
        if A[k][k] == 0:
            piv = next((i for i in range(k + 1, m) if A[i][k] != 0), None)
            if piv is None:
                return 0
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        for i in range(k + 1, m):
            for j in range(k + 1, m):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[-1][-1]


def d_eps(n, which, e, lm):
    """d/d eps of det(lm M(eps) - K(eps)) at eps = e, exactly (a rational with denominator
    dividing N!): the determinant is a polynomial of degree at most N in eps."""
    N = n * (n + 1) // 2
    hs = list(range(N + 1))
    vals = []
    for h in hs:
        M, K = pencil(n, which, e + h)
        vals.append(det_int([[(lm * M[i] if i == j else 0) - K[i][j] for j in range(N)]
                             for i in range(N)]))
    co = interpolate([Fr(h) for h in hs], vals)
    return co[1] if len(co) > 1 else Fr(0)


def shared_points_mod(n, l, limit):
    """Points (e, lm) over F_l, e != 0, lm != 0, no mass zero mod l, with F_E(lm, e) = F_I(lm, e)
    = 0 mod l and the Jacobian of (F_E, F_I) in (lam, eps) invertible mod l. By Hensel's lemma such
    a point lifts to a point over the l-adic integers, hence to an algebraic taper in
    characteristic 0 at which the two sheets share that nonzero eigenvalue; and a matrix that has
    full column rank at the point mod l has full column rank at the lift."""
    x = sp.symbols("x")
    out = []
    for e in range(2, l):
        if len(out) >= limit:
            break
        ME, _ = pencil(n, "E", e)
        MI, _ = pencil(n, "I", e)
        if any(m % l == 0 for m in ME + MI):
            continue
        FE, FI = F_poly(n, "E", e), F_poly(n, "I", e)
        fE = sp.Poly(FE.as_expr().subs(lam, x), x, modulus=l)
        fI = sp.Poly(FI.as_expr().subs(lam, x), x, modulus=l)
        g = sp.gcd(fE, fI)
        if g.degree() == 0:
            continue
        for lm in range(1, l):
            if g.eval(lm) % l:
                continue
            a11 = int(FE.diff(lam).eval(lm)) * lm + int(FE.eval(lm))       # d/dlam of lam F_E
            a21 = int(FI.diff(lam).eval(lm)) * lm + int(FI.eval(lm))
            a12, a22 = d_eps(n, "E", e, lm), d_eps(n, "I", e, lm)
            den = a12.denominator * a22.denominator
            jac = (a11 * a22.numerator * a12.denominator - a21 * a12.numerator * a22.denominator)
            if den % l and jac % l:
                out.append((e, lm))
    return out


# ---------------------------------------------------------------- the run

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-n", type=int, default=4)
    ap.add_argument("--log", default=None)
    args = ap.parse_args()
    lines = []

    def log(s=""):
        print(s, flush=True)
        lines.append(s)

    log("Two-sheet condition (S2): routes A and B, exact at sizes")
    log("check 0: at eps = 1 the pencil is the Lean density equation, n = 2..8: "
        + str(all(lean_density_check(n) for n in range(2, 9))))
    log("")
    log("Fact B0: I_n(eps) = E_n(-eps) after (p,q) -> (n-1-q, n-1-p), symbolic in eps")
    for n in range(2, 9):
        log(f"  n = {n}: {reflection_holds(n)}")
    log("")
    log("Rule B1: trace powers D_k = tr(L_E^k) - tr(L_I^k) (they compare multisets only)")
    for n in range(3, 9):
        d1, d2 = trace_powers(n)
        log(f"  n = {n}: D_1 = {d1}, D_2 = {d2}")
    log("")
    log("Rule A1: dimensions of T_E, T_I and of their intersection, in Q^n")
    a1_kill = None
    for n in range(3, 9):
        dE, dI, dm = rule_A1(n)
        log(f"  n = {n}: dim T_E = {dE}, dim T_I = {dI}, dim(T_E meet T_I) = {dm}")
        if dm > 0 and a1_kill is None:
            a1_kill = n
    log(f"  Rule A1: {'KILLED, first witness n = ' + str(a1_kill) if a1_kill else 'survives'}")
    log("")
    log("Rules B2, B3: rho_n(eps) = Res_lam(F_E(lam, eps), F_E(lam, -eps)) = eps^s t^a sigma_n(t),"
        " t = eps^2")
    b2_kill, b3_kill = None, None
    crossings = {}
    for n in range(3, args.max_n + 1):
        t0 = time.time()
        log(f"  n = {n}:")
        s, a, sigma, bound = sigma_poly(n, log)
        co = sigma.all_coeffs()
        signs = {sp.sign(c) for c in co if c != 0}
        inside, at1, beyond, sq = real_roots_report(sigma, n)
        log(f"    order of vanishing at eps = 0: {s + 2 * a}; degree of sigma_n in t: "
            f"{sigma.degree()} (bound {bound - a})")
        log(f"    sigma_n(1) != 0 (this is (S2) at n): {at1 == 0}")
        log(f"    real roots of sigma_n with t in (0, 1): {inside}; at t = 1: {at1}; "
            f"in (1, (n/(n-1))^2): {beyond}")
        log(f"    coefficients of sigma_n in t of one sign: {len(signs) == 1}")
        if inside > 0:
            ivs = [iv for iv in isolate_small(sq, 1) if iv[1] <= 1 or iv[0] < 1]
            crossings[n] = ivs
            show = ", ".join(f"[{sp.N(sp.sqrt(i[0]), 6)}, {sp.N(sp.sqrt(i[1]), 6)}]"
                             for i in ivs[:6])
            log(f"    isolating intervals for eps (first six, decimals for reading only): {show}")
            if b2_kill is None:
                b2_kill = n
        if len(signs) != 1 and b3_kill is None:
            b3_kill = n
        log(f"    ({time.time() - t0:.1f}s)")
    log(f"  Rule B2: {'KILLED, first witness n = ' + str(b2_kill) if b2_kill else 'survives at the sizes run'}")
    log(f"  Rule B3: {'KILLED, first witness n = ' + str(b3_kill) if b3_kill else 'survives at the sizes run'}")
    log("")
    log("Rule A2: at a taper where the two sheets share a nonzero eigenvalue, is there a blind pair?")
    full, drop = 0, 0
    for n in range(3, min(args.max_n, 4) + 1):
        for l in (10007, 10009, 10037):
            pts = shared_points_mod(n, l, limit=6)
            for (e, lm) in pts:
                rk, ncol = stacked_rank_mod(n, e, lm, l)
                ok = rk == ncol
                full += ok
                drop += (not ok)
                log(f"  n = {n}, F_{l}: eps = {e}, lam = {lm}: stacked rank {rk} of {ncol}"
                    f" ({'no blind pair' if ok else 'a blind pair mod l'})")
    log(f"  points with a shared eigenvalue and no blind pair: {full}; with a rank drop: {drop}")
    if full > 0:
        log("  Rule A2: Route A survives as its own target: the joint statement holds at tapers"
            " where (S2) fails.")
    elif drop > 0:
        log("  Rule A2: the distinction is KILLED at the points tested.")
    else:
        log("  Rule A2: no shared point found at the primes tried; undecided.")
    if args.log:
        with open(args.log, "w") as fh:
            fh.write("\n".join(lines) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
