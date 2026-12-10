#!/usr/bin/env python3
"""Exact certificates for the spin factor V_n for every n, and for local tomography.

Lean: ObeliskV6.Bridges.SpinFactor and ObeliskV6.Bridges.LocalTomography.

1. The main theorem for n = 1..6. On a grid of rational x in Q^n and heights h, with r^2 = x.x
   (r rational: x built from Pythagorean tuples), the strata of Obelisk/Primitives.lean equal the
   signs of t(D) = 1 - h and N(D) = (1 - h)^2 - x.x for D = rho - h*omega.
2. The isotropic sphere (n = 2..6). For exterior D = (tau, x) and rational u with x.u = -tau,
   |u - c|^2 = |u|^2 - tau^2/(x.x), c = -(tau/(x.x)) x, so |u| = 1 exactly on the sphere of
   radius^2 -N(D)/(x.x); interior D has none, boundary D exactly c. At n = 2 the sphere is two
   points (solved exactly); at n = 3 and D = Z the rational points of the unit circle are isotropic.
3. The tensor composite, by exact linear algebra (Fractions), not by counting signs. For each cell
   (real: 2x2 with J = K; complex: 2x2, no J; quaternionic: 4x4 with J = (Y x I)K, J^2 = -1):
   dim of the Hermitian d x d matrices commuting with J (the cell: 3, 4, 6), of the Hermitian
   d^2 x d^2 matrices commuting with J x J (the composite: 10, 16, 136), and the rank of the local
   products A x B (9, 16, 36). Missing: 1, 0, 100. The quaternionic cell is V_5: I and five
   pairwise anticommuting Hermitian matrices squaring to I, all fixed by J.
4. The family count famDim(k, N) = N + k N(N-1)/2: famDim(k,4) = famDim(k,2)^2 only at k = 0, 2
   (k = 0..50), i.e. n = 1, 3.
"""
from fractions import Fraction as F
from itertools import product
import sys


# ---------- complex numbers over Q ----------

class C:
    __slots__ = ("re", "im")

    def __init__(s, re, im=0):
        s.re, s.im = F(re), F(im)

    def __add__(s, o): return C(s.re + o.re, s.im + o.im)
    def __sub__(s, o): return C(s.re - o.re, s.im - o.im)
    def __mul__(s, o): return C(s.re * o.re - s.im * o.im, s.re * o.im + s.im * o.re)
    def __neg__(s): return C(-s.re, -s.im)
    def conj(s): return C(s.re, -s.im)
    def __eq__(s, o): return s.re == o.re and s.im == o.im
    def iszero(s): return s.re == 0 and s.im == 0


Z0, Z1, ZI = C(0), C(1), C(0, 1)


def mat(rows): return [[x if isinstance(x, C) else C(x) for x in r] for r in rows]


def mmul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum((A[i][k] * B[k][j] for k in range(m)), C(0)) for j in range(p)] for i in range(n)]


def kron(A, B):
    return [[A[i // len(B)][j // len(B)] * B[i % len(B)][j % len(B)]
             for j in range(len(A) * len(B))] for i in range(len(A) * len(B))]


def mconj(A): return [[x.conj() for x in r] for r in A]
def madd(A, B): return [[a + b for a, b in zip(r, s)] for r, s in zip(A, B)]
def mneg(A): return [[-a for a in r] for r in A]
def meq(A, B): return all(a == b for r, s in zip(A, B) for a, b in zip(r, s))
def eye(d): return [[C(1) if i == j else C(0) for j in range(d)] for i in range(d)]


I2 = mat([[1, 0], [0, 1]])
X2 = mat([[0, 1], [1, 0]])
Y2 = mat([[0, C(0, -1)], [C(0, 1), 0]])
Z2 = mat([[1, 0], [0, -1]])
LET = [I2, X2, Z2, Y2]  # codes 0, 1, 2, 3 as in the Lean module


def rank(vectors):
    """Exact rank of a list of Fraction vectors."""
    rows = [list(v) for v in vectors]
    r, ncol = 0, len(rows[0]) if rows else 0
    for c in range(ncol):
        piv = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        pv = rows[r][c]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c] / pv
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


def realvec(A): return [x.re for r in A for x in r] + [x.im for r in A for x in r]


def herm_basis(d):
    """A real basis of the Hermitian d x d matrices (d^2 elements)."""
    out = []
    for i in range(d):
        E = [[C(0)] * d for _ in range(d)]; E[i][i] = C(1); out.append(E)
    for i in range(d):
        for j in range(i + 1, d):
            E = [[C(0)] * d for _ in range(d)]; E[i][j] = C(1); E[j][i] = C(1); out.append(E)
            E = [[C(0)] * d for _ in range(d)]; E[i][j] = C(0, 1); E[j][i] = C(0, -1); out.append(E)
    return out


def fixed_dim(d, U):
    """dim of {M Hermitian d x d : U conj(M) U^{-1} = M}, U unitary with U conj(U) = +-1, or no J
    when U is None. Computed as d^2 minus the rank of the linear map M -> M - U conj(M) U^dagger."""
    basis = herm_basis(d)
    if U is None:
        return len(basis)
    Ud = [[U[j][i].conj() for j in range(d)] for i in range(d)]
    images = [realvec(madd(M, mneg(mmul(mmul(U, mconj(M)), Ud)))) for M in basis]
    return len(basis) - rank(images)


def fixed_basis(d, U, candidates):
    """The candidates (Hermitian) fixed by M -> U conj(M) U^dagger."""
    if U is None:
        return candidates
    Ud = [[U[j][i].conj() for j in range(d)] for i in range(d)]
    return [M for M in candidates if meq(mmul(mmul(U, mconj(M)), Ud), M)]


def strings(k):
    out = [[[C(1)]]]
    for _ in range(k):
        out = [kron(A, L) for A in out for L in LET]
    return out


def cert_composites():
    cases = {
        "real": (2, eye(2), (3, 10, 9, 1)),
        "complex": (2, None, (4, 16, 16, 0)),
        "quaternionic": (4, kron(Y2, I2), (6, 136, 36, 100)),
    }
    for name, (d, U, want) in cases.items():
        cell = fixed_dim(d, U)
        UU = None if U is None else kron(U, U)
        comp = fixed_dim(d * d, UU)
        cellb = fixed_basis(d, U, strings(1 if d == 2 else 2))
        assert len(cellb) == cell and rank([realvec(M) for M in cellb]) == cell
        loc = rank([realvec(kron(A, B)) for A in cellb for B in cellb])
        got = (cell, comp, loc, comp - loc)
        assert got == want, (name, got)
        if U is not None:
            JJ = mmul(U, mconj(U))
            sign = 1 if meq(JJ, eye(d)) else (-1 if meq(JJ, mneg(eye(d))) else 0)
            assert sign == (1 if name == "real" else -1)
        if name == "quaternionic":
            gam = [M for M in cellb if not meq(M, eye(4))]
            assert len(gam) == 5
            for i, A in enumerate(gam):
                assert meq(mmul(A, A), eye(4))
                for B in gam[i + 1:]:
                    assert meq(madd(mmul(A, B), mmul(B, A)), [[C(0)] * 4 for _ in range(4)])
        print(f"composite {name}: cell {cell}, composite {comp}, local products {loc}, missing {comp - loc}")


def famdim(k, N): return N + k * (N * (N - 1) // 2)


def cert_family():
    good = [k for k in range(51) if famdim(k, 4) == famdim(k, 2) ** 2]
    assert good == [0, 2], good
    assert [famdim(k, 4) - famdim(k, 2) ** 2 for k in (1, 2, 4)] == [1, 0, -8]
    print("family: famDim(k,4) = famDim(k,2)^2 for k in 0..50 exactly at k = 0, 2 (n = 1, 3); "
          "excess 1, 0, -8 at R, C, H")


def pyth_vectors(n, limit=6):
    """Rational vectors x in Q^n with rational |x| (built from Pythagorean steps)."""
    out = []
    for a in range(-limit, limit + 1):
        for b in range(1, limit + 1):
            out.append((F(a, b),))
    vs = [(v, abs(v[0])) for v in out]
    for _ in range(n - 1):
        new = []
        for (v, r) in vs[:12]:
            for (p, q, s) in [(3, 4, 5), (5, 12, 13), (8, 15, 17), (0, 1, 1)]:
                # (r, w) with r^2 + w^2 = rho^2: w = r q/p when p != 0
                if p == 0:
                    new.append((v + (F(0),), r))
                elif r != 0:
                    w = r * q / p
                    new.append((v + (w,), r * s / p))
                    new.append((v + (-w,), r * s / p))
        vs = new
    return vs


def dot(u, v): return sum((a * b for a, b in zip(u, v)), F(0))


def strata(r, h):
    inC = 0 <= h <= 1 and 0 <= r <= 1 - h
    inI = 0 <= h < 1 and 0 <= r < 1 - h
    onB = 0 <= h < 1 and r == 1 - h
    ext = 0 <= h < 1 and 1 - h <= r
    cell = ext and (0 <= 1 - r)  # vertical setpoint in C (radial always is)
    A = r == 0 and h == 1
    return inC, inI, onB, ext, cell, A


def cert_main():
    checked = 0
    hs = [F(k, 8) for k in range(-2, 11)]
    for n in range(1, 7):
        for x, r in pyth_vectors(n):
            assert dot(x, x) == r * r and r >= 0
            for h in hs:
                t, N = 1 - h, (1 - h) ** 2 - dot(x, x)
                isZero = t == 0 and all(a == 0 for a in x)
                psd = t >= 0 and N >= 0
                pd = t > 0 and N > 0
                rho_psd = 1 - dot(x, x) >= 0
                inC, inI, onB, ext, cell, A = strata(r, h)
                assert A == isZero
                assert inI == (h >= 0 and pd)
                assert onB == (0 <= h <= 1 and N == 0 and not isZero)
                assert ext == (0 <= h < 1 and N <= 0)
                assert inC == (0 <= h <= 1 and psd)
                assert cell == (0 <= h < 1 and N <= 0 and rho_psd)
                checked += 1
    print(f"main theorem: {checked} (n, x, h) with n = 1..6: point A, interior, boundary, exterior, C, cells "
          f"are the signs of t(D) and N(D)")


def cert_isotropic():
    checked = 0
    for n in range(2, 7):
        for x, r in pyth_vectors(n, 4)[:40]:
            q = dot(x, x)
            if q == 0:
                continue
            for tau in [F(k, 5) for k in range(-6, 7)]:
                N = tau * tau - q
                c = tuple(-(tau / q) * a for a in x)
                assert dot(x, c) == -tau
                # rational u on the hyperplane x.u = -tau: c plus a multiple of a vector orthogonal to x
                i = next(j for j in range(n) if x[j] != 0)
                for j in range(n):
                    if j == i:
                        continue
                    for s in [F(1, 3), F(-2, 1), F(5, 7)]:
                        w = [F(0)] * n; w[j] = x[i]; w[i] = -x[j]
                        u = tuple(ci + s * wi for ci, wi in zip(c, w))
                        assert dot(x, u) == -tau
                        d = tuple(a - b for a, b in zip(u, c))
                        assert dot(d, d) == dot(u, u) - tau * tau / q
                        if N > 0:
                            assert dot(u, u) != 1  # interior: no isotropic null ray
                        if N == 0:
                            assert (dot(u, u) == 1) == (d == tuple([F(0)] * n))
                        checked += 1
    # n = 2: the hyperplane is a line c + s w; |u| = 1 has exactly two solutions s = +-sqrt(.)
    for (tau, x1, x2) in [(F(0), F(1), F(0)), (F(3, 5), F(1), F(0)), (F(-7, 25), F(3, 5), F(4, 5))]:
        q = x1 * x1 + x2 * x2
        c = (-(tau / q) * x1, -(tau / q) * x2)
        w = (-x2, x1)
        s2 = (1 - dot(c, c)) / dot(w, w)
        assert s2 == -(tau * tau - q) / (q * q) and s2 > 0
        root = next(F(a, b) for b in range(1, 200) for a in range(1, 200) if F(a, b) ** 2 == s2)
        pts = [tuple(ci + sg * root * wi for ci, wi in zip(c, w)) for sg in (1, -1)]
        assert pts[0] != pts[1] and all(dot(u, u) == 1 and tau + x1 * u[0] + x2 * u[1] == 0 for u in pts)
    # n = 3, D = Z: the rational unit circle in the plane u3 = 0
    for (a, b, cc) in [(3, 4, 5), (5, 12, 13), (8, 15, 17), (7, 24, 25)]:
        u = (F(a, cc), F(b, cc), F(0))
        assert dot(u, u) == 1 and 0 + u[2] == 0
    print(f"isotropic: {checked} rational u on x.u = -tau satisfy |u - c|^2 = |u|^2 - tau^2/x.x; "
          f"interior none, boundary only c; Z at n = 3: the unit circle in u3 = 0")


def run():
    cert_main()
    cert_isotropic()
    cert_family()
    cert_composites()


def main():
    try:
        run()
    except AssertionError as e:
        print("tomography: FAILED", e)
        return 1
    print("tomography: ALL PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
