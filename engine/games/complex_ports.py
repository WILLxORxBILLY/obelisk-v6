"""Games with complex ports, over the Gaussian rationals, exactly.

Gaussian rationals are pairs of Fractions. Directions are points of the sphere: pairs (u, w) up
to scale; the affine point z is (z, 1).

Checks, on seeded random data:
1. A complex projective change g multiplies every bracket by det g, so the cross-ratio's numerator
   and denominator both scale by det g^2 (projective invariance); exchanging the agents leaves
   them unchanged; reading one agent the other way round exchanges them; tau = (num + den)^2 /
   (num - den)^2 is unchanged by both.
2. Concyclic: four affine points lie on one circle or line exactly when Im(num * conj(den)) = 0,
   tested against the independent 4x4 determinant |z|^2, x, y, 1.
3. On circles parametrised rationally, the two pairs separate each other on the circle exactly when
   num * conj(den) is real and negative (CLinked); reality alone is not enough (counted).
4. For real points num * conj(den) is the real resultant of Obelisk.SharedPorts.
5. The triple number of three agents over Q(i): zero on stars, -8 [a,b][b,c][c,a] on triangles.
"""
from fractions import Fraction as F
import random, json, os, sys


class G:
    __slots__ = ("re", "im")
    def __init__(s, re, im=0): s.re, s.im = F(re), F(im)
    def __add__(s, o): o = g(o); return G(s.re + o.re, s.im + o.im)
    __radd__ = __add__
    def __sub__(s, o): o = g(o); return G(s.re - o.re, s.im - o.im)
    def __rsub__(s, o): return g(o) - s
    def __mul__(s, o): o = g(o); return G(s.re * o.re - s.im * o.im, s.re * o.im + s.im * o.re)
    __rmul__ = __mul__
    def __neg__(s): return G(-s.re, -s.im)
    def __eq__(s, o): o = g(o); return s.re == o.re and s.im == o.im
    def __hash__(s): return hash((s.re, s.im))
    def conj(s): return G(s.re, -s.im)
    def n2(s): return s.re * s.re + s.im * s.im
    def __truediv__(s, o):
        o = g(o); d = o.n2(); c = s * o.conj(); return G(c.re / d, c.im / d)


def g(x): return x if isinstance(x, G) else G(x)
def br(p, q): return p[0] * q[1] - p[1] * q[0]
def num(a, b, c, d): return br(a, c) * br(b, d)
def den(a, b, c, d): return br(a, d) * br(b, c)
def ratio(a, b, c, d): return num(a, b, c, d) * den(a, b, c, d).conj()
def app(M, p): return (M[0] * p[0] + M[1] * p[1], M[2] * p[0] + M[3] * p[1])
def det(M): return M[0] * M[3] - M[1] * M[2]


def det4(m):
    # Laplace expansion, Fractions
    def det3(a):
        return (a[0][0] * (a[1][1] * a[2][2] - a[1][2] * a[2][1]) - a[0][1] * (a[1][0] * a[2][2] - a[1][2] * a[2][0])
                + a[0][2] * (a[1][0] * a[2][1] - a[1][1] * a[2][0]))
    return sum((-1) ** j * m[0][j] * det3([row[:j] + row[j + 1:] for row in m[1:]]) for j in range(4))


def concyclic_det(zs):
    return det4([[z.n2(), z.re, z.im, F(1)] for z in zs]) == 0


def run():
    rng = random.Random(20261210)
    R = lambda: G(F(rng.randint(-5, 5), rng.randint(1, 3)), F(rng.randint(-5, 5), rng.randint(1, 3)))
    st = {"invariance_failures": 0, "swap_flip_failures": 0, "tau_failures": 0, "concyclic_mismatch": 0,
          "concyclic_samples": 0, "on_circle_samples": 0, "separation_mismatch": 0,
          "concyclic_not_linked": 0, "real_resultant_failures": 0, "star_nonzero": 0, "triangle_failures": 0}
    for _ in range(400):
        a, b, c, d = [(R(), G(1)) for _ in range(4)]
        M = (R(), R(), R(), R())
        if det(M) == 0:
            continue
        ga, gb, gc, gd = [app(M, p) for p in (a, b, c, d)]
        D2 = det(M) * det(M)
        if num(ga, gb, gc, gd) != D2 * num(a, b, c, d) or den(ga, gb, gc, gd) != D2 * den(a, b, c, d):
            st["invariance_failures"] += 1
        if not (num(c, d, a, b) == num(a, b, c, d) and den(c, d, a, b) == den(a, b, c, d)
                and num(b, a, c, d) == den(a, b, c, d) and den(b, a, c, d) == num(a, b, c, d)):
            st["swap_flip_failures"] += 1
        def tau(p, q, r, s):
            n, e = num(p, q, r, s), den(p, q, r, s)
            return ((n + e) * (n + e), (n - e) * (n - e))
        t0 = tau(a, b, c, d)
        for t in (tau(b, a, c, d), tau(c, d, a, b), tau(a, b, d, c)):
            if t != t0:
                st["tau_failures"] += 1
        # concyclic against the determinant (generic: almost never)
        zs = [p[0] for p in (a, b, c, d)]
        if (ratio(a, b, c, d).im == 0) != concyclic_det(zs):
            st["concyclic_mismatch"] += 1
        st["concyclic_samples"] += 1
    # points on circles: centre m, radius rho, parameter t: m + rho ((1 - t^2) + 2 t i)/(1 + t^2)
    for _ in range(400):
        m = R(); rho = F(rng.randint(1, 4))
        ts = rng.sample([F(k, 3) for k in range(-12, 13)], 4)
        pts = [m + G(rho * (1 - t * t) / (1 + t * t), rho * 2 * t / (1 + t * t)) for t in ts]
        P = [(z, G(1)) for z in pts]
        r = ratio(*P)
        st["on_circle_samples"] += 1
        if r.im != 0 or not concyclic_det(pts):
            st["concyclic_mismatch"] += 1
        ta, tb, tc, td = ts
        lo, hi = min(ta, tb), max(ta, tb)
        separate = (lo < tc < hi) != (lo < td < hi)
        linked = r.im == 0 and r.re < 0
        if separate != linked:
            st["separation_mismatch"] += 1
        if r.im == 0 and not linked:
            st["concyclic_not_linked"] += 1
    # real points: ratio is the resultant
    for _ in range(300):
        p, q, r_, s = [(F(rng.randint(-6, 6)), F(rng.randint(-6, 6))) for _ in range(4)]
        P = [(G(x[0]), G(x[1])) for x in (p, q, r_, s)]
        def br2(u, v): return u[0] * v[1] - u[1] * v[0]
        res = (br2(r_, p) * br2(s, p)) * (br2(r_, q) * br2(s, q))
        rr = ratio(*P)
        if rr.im != 0 or rr.re != res:
            st["real_resultant_failures"] += 1
    # triple number over Q(i)
    def el(p, q):
        return (-(p[0] * q[1] + q[0] * p[1]), 2 * p[0] * q[0], -(2 * p[1] * q[1]))
    def comm(A, B):
        return (A[1] * B[2] - A[2] * B[1], 2 * (A[0] * B[1] - A[1] * B[0]), 2 * (A[2] * B[0] - A[0] * B[2]))
    def trmul(A, N): return 2 * A[0] * N[0] + A[1] * N[2] + A[2] * N[1]
    def triple(A, B, C): return trmul(A, comm(B, C))
    for _ in range(300):
        a, b, c, d = [(R(), R()) for _ in range(4)]
        if triple(el(a, b), el(a, c), el(a, d)) != 0:
            st["star_nonzero"] += 1
        if triple(el(a, b), el(b, c), el(c, a)) != -8 * (br(a, b) * br(b, c) * br(c, a)):
            st["triangle_failures"] += 1
    return st


if __name__ == "__main__":
    res = run()
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certs", "complex_ports.json")
    if "--write" in sys.argv:
        with open(path, "w") as f:
            json.dump(res, f, indent=1, sort_keys=True)
    for k, v in res.items():
        print(k, v)
