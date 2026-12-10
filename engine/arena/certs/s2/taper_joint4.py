"""At the taper where the two sheets of size 4 share an eigenvalue, the joint statement still holds.

Context: taper_root4.py shows that sigma_4(t), t = eps^2, has exactly one root t* in (0, 1), with
eps* ~ 0.6444970607, and that there the two sheets share a nonzero eigenvalue lam* ~ -4.10646: the
two-sheet condition fails at that taper. This script decides the joint statement there.

THE CLAIM. At (lam*, eps*) the stacked matrix [lam M_E - K_E, 0; 0, lam M_I - K_I; S M_E, S M_I]
has full column rank: no blind pair.

METHOD (exact, integers modulo a prime p only). For a sheet, column c of adj(lam M - K) is an
eigenvector at every simple eigenvalue where it is nonzero, and its reading s(lam, eps) = S M adj_c
is polynomial. Let J(lam, eps) = sE_0 sI_1 - sE_1 sI_0 (bins 0 and 1). Let g(t) be the irreducible
factor of sigma_4 with g(t*) = 0 and G(eps) = g(eps^2). Then:
  (i)   gcd(G, Res_lam(f_E, J)) = 1  gives J(lam, eps*) != 0 at every root lam of f_E(., eps*), so at lam*
        the two readings are linearly independent (and nonzero);
  (ii)  gcd(G, Disc_lam f_E) = gcd(G, Disc_lam f_I) = 1  gives lam* simple for each sheet, so each
        eigenspace is the line of its (nonzero) adjugate column.
Together: a blind pair (x, y) has x = alpha adj_E, y = beta adj_I and alpha sE + beta sI = 0, so
alpha = beta = 0. A gcd equal to 1 modulo p, with the leading coefficient of G nonzero mod p,
implies gcd 1 over Q.

KILL RULE, FIXED BEFORE THE FIRST RUN. If (i) fails at two primes, or R is identically zero modulo
the prime, this route to the claim is not recorded, and the stacked rank at (lam*, eps*) is to be
decided another way. If (ii) fails, the claim is not recorded (an eigenspace may be 2-dimensional).

Run:  python3 engine/arena/certs/s2/taper_joint4.py      (needs SymPy only to build and factor
sigma_4 and to locate the factor of t*; everything else is plain integer arithmetic mod p)
"""
import os
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sympy as sp
import taper_probe as tp

n = 4
N = n * (n + 1) // 2


# ------------------------------------------------------------------ polynomials mod p (low to high)

def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def pmod(a, p):
    return trim([x % p for x in a])


def pdivmod(a, b, p):
    a = a[:]
    inv = pow(b[-1], p - 2, p)
    q = [0] * max(len(a) - len(b) + 1, 1)
    while len(a) >= len(b) and a:
        c = a[-1] * inv % p
        d = len(a) - len(b)
        q[d] = c
        for i, bi in enumerate(b):
            a[d + i] = (a[d + i] - c * bi) % p
        trim(a)
    return trim(q), a


def pgcd(a, b, p):
    a, b = pmod(a, p), pmod(b, p)
    while b:
        a, b = b, pdivmod(a, b, p)[1]
    return a


def interp(xs, ys, p):
    """Lagrange interpolation mod p; coefficients low to high."""
    m = len(xs)
    res = [0] * m
    for i in range(m):
        num = [1]
        den = 1
        for j in range(m):
            if j != i:
                num = [((num[k - 1] if k > 0 else 0) - xs[j] * (num[k] if k < len(num) else 0)) % p
                       for k in range(len(num) + 1)]
                den = den * (xs[i] - xs[j]) % p
        c = ys[i] * pow(den, p - 2, p) % p
        for k in range(m):
            res[k] = (res[k] + c * num[k]) % p
    return trim(res)


def peval(a, x, p):
    r = 0
    for c in reversed(a):
        r = (r * x + c) % p
    return r


def det_mod(A, p):
    A = [row[:] for row in A]
    m = len(A)
    d = 1
    for c in range(m):
        pr = next((i for i in range(c, m) if A[i][c] % p), None)
        if pr is None:
            return 0
        if pr != c:
            A[c], A[pr] = A[pr], A[c]
            d = -d
        d = d * A[c][c] % p
        inv = pow(A[c][c], p - 2, p)
        for i in range(c + 1, m):
            f = A[i][c] * inv % p
            if f:
                A[i] = [(x - f * y) % p for x, y in zip(A[i], A[c])]
    return d % p


def solve_mod(A, rhs, p):
    m = len(A)
    B = [A[i][:] + [rhs[i]] for i in range(m)]
    for c in range(m):
        pr = next(i for i in range(c, m) if B[i][c] % p)
        B[c], B[pr] = B[pr], B[c]
        inv = pow(B[c][c], p - 2, p)
        B[c] = [x * inv % p for x in B[c]]
        for i in range(m):
            if i != c and B[i][c]:
                f = B[i][c]
                B[i] = [(x - f * y) % p for x, y in zip(B[i], B[c])]
    return [B[i][m] for i in range(m)]


def sylvester_res(f, g, df, dg, p):
    """Resultant with formal degrees df, dg (coefficient lists low to high, padded)."""
    f = (f + [0] * (df + 1))[:df + 1]
    g = (g + [0] * (dg + 1))[:dg + 1]
    m = df + dg
    rows = []
    for i in range(dg):
        rows.append([0] * i + list(reversed(f)) + [0] * (m - df - 1 - i))
    for i in range(df):
        rows.append([0] * i + list(reversed(g)) + [0] * (m - dg - 1 - i))
    return det_mod(rows, p)


def deriv(a, p):
    return [(i * a[i]) % p for i in range(1, len(a))]


# ------------------------------------------------------------------ the two sheets at a taper e mod p

cs = tp.cells(n)
SENS = [[Fr(0)] * N for _ in range(n)]
for i, (pp, qq) in enumerate(cs):
    SENS[pp][i] += Fr(1, 2)
    SENS[qq][i] += Fr(1, 2)


def sheet_data(which, e, p, col=0):
    """(f, s0, s1): f = det(lam M - K)/lam (degree N - 1), and bins 0, 1 of the reading of
    2 * adj_col (the factor 2 clears the 1/2 of the sensor), as polynomials in lam mod p."""
    M, K = tp.pencil(n, which, e)
    M = [x % p for x in M]
    K = [[x % p for x in row] for row in K]
    A = lambda lm: [[((lm * M[i] if i == j else 0) - K[i][j]) % p for j in range(N)] for i in range(N)]
    pts = list(range(1, N + 1))
    dvals = [det_mod(A(x), p) for x in pts]
    detp = interp([0] + pts, [0] + dvals, p)           # det(0 M - K) = 0
    f = detp[1:]
    xs, y0, y1 = [], [], []
    x = N + 1
    while len(xs) < N + 1:                              # reading has degree <= N - 1 in lam
        d = det_mod(A(x), p)
        if d:
            z = solve_mod(A(x), [1 if i == col else 0 for i in range(N)], p)
            adj = [d * zi % p for zi in z]
            raw = [M[i] * adj[i] % p for i in range(N)]
            r0 = sum(int(2 * SENS[0][i]) * raw[i] for i in range(N)) % p
            r1 = sum(int(2 * SENS[1][i]) * raw[i] for i in range(N)) % p
            xs.append(x); y0.append(r0); y1.append(r1)
        x += 1
    return f, interp(xs, y0, p), interp(xs, y1, p)


def pmul(a, b, p):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] = (r[i + j] + x * y) % p
    return trim(r)


def psub(a, b, p):
    m = max(len(a), len(b))
    return trim([((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(m)])


def at_taper(e, p):
    fE, e0, e1 = sheet_data("E", e, p)
    fI, i0, i1 = sheet_data("I", e, p)
    J = psub(pmul(e0, i1, p), pmul(e1, i0, p), p)
    dJ = 2 * (N - 1)
    return (sylvester_res(fE, J, N - 1, dJ, p),
            sylvester_res(fE, deriv(fE, p), N - 1, N - 2, p),
            sylvester_res(fI, deriv(fI, p), N - 1, N - 2, p))


# ------------------------------------------------------------------ the factor of sigma_4 at t*

T_LO = Fr(456711249011, 2 ** 40)
T_HI = Fr(913422498023, 2 ** 41)
_, _, sigma, _ = tp.sigma_poly(n, lambda s: None)
t = sigma.gen
factors = [sp.Poly(g, t) for g, _ in sp.factor_list(sigma.as_expr())[1]]


def sgn_at(P, x):
    v = Fr(0)
    for c in P.all_coeffs():
        v = v * x + int(c)
    return (v > 0) - (v < 0)


g = [P for P in factors if sgn_at(P, T_LO) * sgn_at(P, T_HI) < 0]
assert len(g) == 1, "exactly one factor changes sign on the interval of t*"
g = g[0]
print(f"sigma_4: degree {sigma.degree()} in t, {len(factors)} irreducible factor(s); "
      f"the factor at t* has degree {g.degree()}")
G = [0] * (2 * g.degree() + 1)                          # G(eps) = g(eps^2), low to high
for k, c in enumerate(reversed(g.all_coeffs())):
    G[2 * k] = int(c)

# degree bounds in eps: each entry of lam M - K has eps-degree <= 1, so every coefficient of f has
# eps-degree <= N, each entry of adj has eps-degree <= N - 1 and of the reading M adj <= N, and J has
# eps-degree <= 2N. Res_lam(f_E, J) is the determinant of the Sylvester matrix with dJ rows of f
# coefficients and N - 1 rows of J coefficients; Disc has N - 2 rows of f and N - 1 rows of f'.
dJ = 2 * (N - 1)
BOUND_R = dJ * N + (N - 1) * 2 * N
BOUND_D = (N - 2) * N + (N - 1) * N

ok_all = True
for p in (2 ** 61 - 1, 2 ** 89 - 1):
    xs, R, D1, D2 = [], [], [], []
    e = 2
    while len(xs) < BOUND_R + 3:
        if tp.masses_nonzero(n, e) and all(m % p for w in "EI" for m in tp.pencil(n, w, e)[0]):
            r, d1, d2 = at_taper(e, p)
            xs.append(e); R.append(r); D1.append(d1); D2.append(d2)
        e += 1
    Rp = interp(xs[:-2], R[:-2], p)
    assert all(peval(Rp, x, p) == y for x, y in zip(xs[-2:], R[-2:])), "degree bound for R"
    D1p = interp(xs[:BOUND_D + 1], D1[:BOUND_D + 1], p)
    D2p = interp(xs[:BOUND_D + 1], D2[:BOUND_D + 1], p)
    assert all(peval(D1p, x, p) == y for x, y in zip(xs[BOUND_D + 1:BOUND_D + 3], D1[BOUND_D + 1:BOUND_D + 3]))
    assert all(peval(D2p, x, p) == y for x, y in zip(xs[BOUND_D + 1:BOUND_D + 3], D2[BOUND_D + 1:BOUND_D + 3]))
    Gp = pmod(G, p)
    lc_ok = len(Gp) == len(G)
    c1 = len(pgcd(Gp, Rp, p)) == 1
    c2 = len(pgcd(Gp, D1p, p)) == 1 and len(pgcd(Gp, D2p, p)) == 1
    print(f"p = 2^{p.bit_length()} - 1: deg R = {len(Rp) - 1}, R != 0: {bool(Rp)}, "
          f"lc(G) != 0 mod p: {lc_ok}; (i) gcd(G, R) = 1: {c1}; (ii) gcd(G, Disc f_E) = gcd(G, Disc f_I) = 1: {c2}")
    ok_all = ok_all and lc_ok and bool(Rp) and c1 and c2
print("VERDICT:", "at the shared taper of size 4 the joint statement holds (no blind pair)" if ok_all
      else "not recorded")
