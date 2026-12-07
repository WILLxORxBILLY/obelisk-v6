"""Exact checks for level spaces of the permanent at the all-ones matrix J (problem L-gct-086).
A level space is a linear space L of n x n complex matrices with perm(J + t) = n! for every t in L.
Equivalent: sigma_k(t) = 0 on L for k = 1..n, sigma_k = sum of all k x k subpermanents.
Needs: sympy.   Run: python level_spaces_086_check.py
"""
import itertools, random
import sympy as sp

def sigma(t):
    p, q = t.shape; f = {0: sp.Integer(1)}
    for i in range(p):
        g = dict(f)
        for mask, val in f.items():
            for j in range(q):
                if not (mask >> j) & 1 and t[i, j] != 0:
                    g[mask | 1 << j] = g.get(mask | 1 << j, 0) + val * t[i, j]
        f = g
    out = [0] * (min(p, q) + 1)
    for mask, val in f.items(): out[bin(mask).count("1")] += val
    return [sp.expand(v) for v in out]

def is_level(t):  return all(sp.simplify(v) == 0 for v in sigma(t)[1:])
def dim_of(t):
    ps = sorted(t.free_symbols, key=str)
    return sp.Matrix([[sp.diff(e, s) for s in ps] for e in t]).rank()

def rand_sub(rnd, m, r, sum_zero):
    B = []
    while len(B) < r:
        v = [rnd.randint(-3, 3) for _ in range(m)]
        if sum_zero: v[-1] -= sum(v)
        if sp.Matrix(B + [v]).rank() == len(B) + 1: B.append(v)
    return B
def perp(B, m, G=None):
    if not B: return [list(sp.eye(m)[:, i]) for i in range(m)]
    return [list(v) for v in (sp.Matrix(B) * (G if G is not None else sp.eye(m))).nullspace()]
_ctr = itertools.count()
def comb(Bs, m):
    cs = [sp.Symbol(f"x{next(_ctr)}") for _ in Bs]
    return [sum(c * Bs[i][j] for i, c in enumerate(cs)) for j in range(m)]

def hook(n):
    m = n - 1; a = sp.symbols(f"a0:{m}"); c = sp.symbols(f"c0:{m-1}"); t = sp.zeros(n, n)
    for i in range(m): t[i, m] = a[i]
    for j in range(m - 1): t[m, j] = c[j]
    t[m, m - 1] = -sum(c); t[m, m] = -sum(a)
    return t

def U_family(n, dimU, rnd):
    """row 0 (cols>=1) in U, U inside the sum-zero vectors of C^(n-1); row 1 = (-sum k, k), k in U-perp;
       column 0 (rows>=2) free; corner = -(sum of those)."""
    m = n - 1; U = rand_sub(rnd, m, dimU, True); c = comb(U, m); k = comb(perp(U, m), m)
    a = [sp.Symbol(f"x{next(_ctr)}") for _ in range(m - 1)]; t = sp.zeros(n, n)
    for j in range(m): t[0, j + 1] = c[j]; t[1, j + 1] = k[j]
    t[1, 0] = -sum(k)
    for i in range(2, n): t[i, 0] = a[i - 2]
    t[0, 0] = -sum(a)
    return t

def X_family(n, dimU, dimV, rnd):
    """support: rows 0,1 and columns 0,1.  b0 in U, b1 in U-perp (rows 0,1; cols>=2);
       c0 in V, c1 in {y : x^T (I+J) y = 0 for x in V} (cols 0,1; rows>=2);
       t00 = -sum c0, t01 = -sum c1, t10 = g free, t11 = -sum b1 - g."""
    m = n - 2; U = rand_sub(rnd, m, dimU, True); V = rand_sub(rnd, m, dimV, False)
    b0 = comb(U, m); b1 = comb(perp(U, m), m); c0 = comb(V, m); c1 = comb(perp(V, m, sp.eye(m) + sp.ones(m, m)), m)
    g = sp.Symbol(f"x{next(_ctr)}"); t = sp.zeros(n, n)
    for j in range(m): t[0, j + 2] = b0[j]; t[1, j + 2] = b1[j]; t[j + 2, 0] = c0[j]; t[j + 2, 1] = c1[j]
    t[0, 0] = -sum(c0); t[0, 1] = -sum(c1); t[1, 0] = g; t[1, 1] = -sum(b1) - g
    return t

def extension_space(t, seed=0):
    """E(L): sum-zero v orthogonal to every gradient of sigma_k (k>=2) at points of L. Any level space containing L lies in E(L)."""
    n = t.shape[0]; ps = sorted(t.free_symbols, key=str); rnd = random.Random(seed); rows = [[1] * (n * n)]
    for _ in range(6 * len(ps)):
        T = t.subs({s: rnd.randint(-5, 5) for s in ps}); g = [[0] * (n * n) for _ in range(n - 1)]
        for i in range(n):
            for j in range(n):
                s = sigma(T.extract([x for x in range(n) if x != i], [x for x in range(n) if x != j]))
                for k in range(2, n + 1): g[k - 2][i * n + j] = s[k - 1]
        rows += g
    return sp.Matrix(rows).nullspace()

def maximal(t):
    """True if no level space strictly contains L: E(L) = L + C v and sigma_2(v) != 0."""
    n = t.shape[0]; ps = sorted(t.free_symbols, key=str)
    Lb = [sp.Matrix([sp.diff(e, s) for e in t]) for s in ps]; E = extension_space(t)
    extra = [v for v in E if sp.Matrix.hstack(*Lb, v).rank() > len(Lb)]
    if len(E) == len(Lb): return True, None
    if len(E) != len(Lb) + 1: return False, None
    v = sp.Matrix(n, n, list(extra[0])); return sigma(v)[2] != 0, sigma(v)[2]

ok = True
def report(name, cond, extra=""):
    global ok; ok &= bool(cond); print(("PASS  " if cond else "FAIL  ") + name + ("   " + extra if extra else ""))

rnd = random.Random(7)
for n in (3, 4, 5, 6):
    t = hook(n); report(f"hook n={n}: level, dim 2n-3", is_level(t) and dim_of(t) == 2 * n - 3)
    for dU in range(0, n - 1):
        t = U_family(n, dU, rnd); report(f"U-family n={n} dim U={dU}: level, dim 2n-3", is_level(t) and dim_of(t) == 2 * n - 3)
for n in (4, 5, 6, 7):
    for dU, dV in [(0, 1), (min(1, n - 3), 1), (n - 3, n - 3), (min(1, n - 3), n - 2)]:
        t = X_family(n, dU, dV, rnd); report(f"X-family n={n} dim U={dU} dim V={dV}: level, dim 2n-3", is_level(t) and dim_of(t) == 2 * n - 3)
for name, t in [("hook n=4", hook(4)), ("hook n=5", hook(5)), ("U-family n=4", U_family(4, 1, rnd)), ("U-family n=5", U_family(5, 2, rnd)),
                ("X-family n=4", X_family(4, 1, 1, rnd)), ("X-family n=5", X_family(5, 1, 2, rnd))]:
    mx, s2 = maximal(t); report(f"{name}: cannot be enlarged", mx, f"(sigma_2 of the one extra first-order direction = {s2})")

I = sp.I; x, y, s = sp.symbols("x y s")
M1 = sp.Matrix([[0, 1 + I, -1 - I], [1 - I, -1, I], [-1 + I, -I, 1]]); W1 = sp.Matrix([[0, I, -1], [0, 0, 0], [0, 1, -I]])
M2 = sp.Matrix([[1 - I, 1, 1 + I], [-I, 0, I], [-1 - I, -1, -1 + I]]); W2 = sp.Matrix([[I, 0, -1], [0, 0, 0], [1, 0, -I]])
report("n=3: the complex line of M1 lies in a level plane (M1, W1)", is_level(x * M1 + y * W1))
report("n=3: the complex line of M2 lies in a level plane (M2, W2)", is_level(x * M2 + y * W2))
w = sp.Rational(-1, 2) + sp.sqrt(3) * I / 2; u = [w, 1, w ** 2]
A = sp.Matrix(3, 3, lambda i, j: u[i] - u[j])
report("n=3: cube-root profile A_ij = u_i - u_j, u = (w, 1, w^2), is a level line", is_level(s * A))
print("ALL PASS" if ok else "SOME CHECK FAILED")
