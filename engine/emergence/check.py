#!/usr/bin/env python3
"""Gate for engine/emergence: exact certificates for the geometry read off one binary form
(Fraction and int only).

Lean: ObeliskV6.Forms.HarmonicQuadruple and ObeliskV6.Forms.BinaryForm.

1. The two swaps. A projective map fixing 0 and infinity and exchanging 1 with c exists only for
   c in {1, -1} (checked over every c = p/q with |p|, |q| <= 12). X = [[0,1],[1,0]] and
   Z = diag(1,-1): X^2 = Z^2 = 1, XZ = -ZX, (XZ)^2 = -1; the eight signed words multiply as their
   matrices and are eight distinct matrices; the only symmetric forms fixed by both are a*I.
2. The one form Q = tI + xX + zZ, on a grid of rationals: det Q = t^2 - x^2 - z^2;
   4 det(rho - h omega) = (1-h)^2 - x^2 - z^2. Exterior forms built as products of two rational
   linear forms have two roots; at each root the contact is rank one, lies on the circle of
   radius t, satisfies p.v = t^2 and is tangent ((v - p).p = 0); the two contacts satisfy
   r^2 (p1 + p2) = 2 t^2 v and r^2 |p1 - p2|^2 = 4 t^2 (r^2 - t^2). Boundary forms lam*l^2 have
   determinant 0; interior forms are positive at every grid direction.
3. The matched control (the commuting law XZ = ZX). Over the rational unit directions (a, b)
   from Pythagorean triples, the anticommuting law admits every one as a probe ((aX+bZ)^2 = 1),
   the commuting law only the four with ab = 0. The best response of a state (x, z) is then
   max over directions of ax + bz: r under one law, max(|x|, |z|) under the other; the point
   (3/5, 4/5, t = 1) is on the cone and strictly inside the pyramid.
Prints one line per certificate and exits non-zero on any failure.
"""
from fractions import Fraction as F
from itertools import product
import sys


def mul(M, N):
    return ((M[0][0] * N[0][0] + M[0][1] * N[1][0], M[0][0] * N[0][1] + M[0][1] * N[1][1]),
            (M[1][0] * N[0][0] + M[1][1] * N[1][0], M[1][0] * N[0][1] + M[1][1] * N[1][1]))


def neg(M):
    return tuple(tuple(-a for a in row) for row in M)


def tr(M):
    return ((M[0][0], M[1][0]), (M[0][1], M[1][1]))


I = ((1, 0), (0, 1))
X = ((0, 1), (1, 0))
Z = ((1, 0), (0, -1))


def cert_swaps():
    # A map fixing 0 = [0:1] and inf = [1:0] is diag(a, d); it sends 1 to c iff a = c d and c to 1
    # iff a c = d. Search all small rational c.
    found = set()
    for p, q in product(range(-12, 13), range(1, 13)):
        c = F(p, q)
        # a = c d, a c = d with d = 1: need c * c = 1.
        if c * c == 1:
            found.add(c)
    assert found == {F(1), F(-1)}, found
    assert mul(X, X) == I and mul(Z, Z) == I
    assert mul(X, Z) == neg(mul(Z, X)) and mul(X, Z) != mul(Z, X)
    assert mul(mul(X, Z), mul(X, Z)) == neg(I)
    words = list(product((0, 1), repeat=3))

    def mat(w):
        s, i, j = w
        m = mul(X if i else I, Z if j else I)
        return neg(m) if s else m

    def wmul(w, v):
        return ((w[0] ^ v[0]) ^ (w[2] & v[1]), w[1] ^ v[1], w[2] ^ v[2])

    for w, v in product(words, words):
        assert mat(wmul(w, v)) == mul(mat(w), mat(v))
    assert len({mat(w) for w in words}) == 8
    inv = 0
    for a, b, d in product(range(-3, 4), repeat=3):
        G = ((a, b), (b, d))
        fixed = mul(tr(X), mul(G, X)) == G and mul(tr(Z), mul(G, Z)) == G
        assert fixed == (a == d and b == 0)
        inv += fixed
    print(f"swaps: neither = -1 forced over {25 * 12} values of c; D4 table on 64 pairs; "
          f"{inv} invariant forms of 343, all multiples of I")


def val(t, x, z, u, v):
    return (t + z) * u * u + 2 * x * u * v + (t - z) * v * v


def det(t, x, z):
    return t * t - x * x - z * z


def contact(t, u, v):
    N = u * u + v * v
    return (-t * 2 * u * v / N, -t * (u * u - v * v) / N)


def cert_form():
    grid = [F(k, 4) for k in range(-6, 7)]
    n = 0
    for t, x, z in product(grid, repeat=3):
        m = ((t + z, x), (x, t - z))
        assert m[0][0] * m[1][1] - m[0][1] * m[1][0] == det(t, x, z)
        n += 1
    for x, z, h in product(grid, grid, [F(k, 8) for k in range(9)]):
        D = ((1 - h + z) / 2, x / 2, x / 2, (1 - h - z) / 2)
        assert 4 * (D[0] * D[3] - D[1] * D[2]) == (1 - h) ** 2 - x * x - z * z
    # Exterior forms as products of two rational linear forms: (p1 u + q1 v)(p2 u + q2 v).
    ext = 0
    small = [F(k, 3) for k in range(-4, 5)]
    for p1, q1, p2, q2 in product(small, repeat=4):
        if p1 * q2 - q1 * p2 == 0:
            continue
        A, B, C = p1 * p2, p1 * q2 + q1 * p2, q1 * q2
        t, x, z = (A + C) / 2, B / 2, (A - C) / 2
        if t <= 0:
            continue
        assert det(t, x, z) < 0
        roots = [(-q1, p1), (-q2, p2)]
        cs = []
        for u, v in roots:
            assert val(t, x, z, u, v) == 0
            px, pz = contact(t, u, v)
            assert det(t, px, pz) == 0
            assert px * px + pz * pz == t * t
            assert x * px + z * pz == t * t
            assert (x - px) * px + (z - pz) * pz == 0
            cs.append((px, pz))
        (a1, a2), (b1, b2) = cs
        assert (a1, a2) != (b1, b2)
        r2 = x * x + z * z
        assert r2 * (a1 + b1) == 2 * t * t * x and r2 * (a2 + b2) == 2 * t * t * z
        assert r2 * ((a1 - b1) ** 2 + (a2 - b2) ** 2) == 4 * t * t * (r2 - t * t)
        ext += 1
    bd = 0
    for lam, p, q in product([F(1, 2), F(1), F(3), F(-2)], small, small):
        if p == 0 and q == 0:
            continue
        t, x, z = lam * (p * p + q * q) / 2, lam * p * q, lam * (p * p - q * q) / 2
        assert det(t, x, z) == 0
        bd += 1
    inner = 0
    dirs = [(u, v) for u, v in product(range(-3, 4), repeat=2) if (u, v) != (0, 0)]
    for t, x, z in product(grid, repeat=3):
        if t > 0 and det(t, x, z) > 0:
            assert all(val(t, x, z, u, v) > 0 for u, v in dirs)
            inner += 1
    print(f"form: det on {n} forms; {ext} exterior forms with two tangent contacts and the gap law; "
          f"{bd} boundary squares; {inner} interior forms positive on {len(dirs)} directions")


def pythagorean_dirs(limit=30):
    out = set()
    for m in range(1, limit):
        for k in range(0, m):
            a, b, c = m * m - k * k, 2 * m * k, m * m + k * k
            for sa, sb in product((1, -1), repeat=2):
                out.add((F(sa * a, c), F(sb * b, c)))
                out.add((F(sb * b, c), F(sa * a, c)))
    return sorted(out)


def cert_rival():
    dirs = pythagorean_dirs()
    anti = [d for d in dirs if d[0] ** 2 + d[1] ** 2 == 1]  # (aX+bZ)^2 = (a^2+b^2) 1
    comm = [d for d in dirs if d[0] ** 2 + d[1] ** 2 == 1 and d[0] * d[1] == 0]  # + 2ab XZ = 0
    assert len(anti) == len(dirs) and sorted(comm) == sorted([(F(1), F(0)), (F(-1), F(0)),
                                                             (F(0), F(1)), (F(0), F(-1))])
    # Best response of a state (x, z) over the probes of each law.
    x, z = F(3, 5), F(4, 5)
    best_anti = max(a * x + b * z for a, b in anti)
    best_comm = max(a * x + b * z for a, b in comm)
    assert best_anti == 1 and best_comm == F(4, 5)
    for x, z in product([F(k, 5) for k in range(-5, 6)], repeat=2):
        assert max(a * x + b * z for a, b in comm) == max(abs(x), abs(z))
        assert all(a * x + b * z <= 1 for a, b in anti) or x * x + z * z > 1
    # The corner (1, 1): a state of the commuting law, not of the anticommuting one.
    assert 4 * (F(1 + 1, 2) * F(1 - 1, 2) - F(1, 2) ** 2) < 0
    print(f"rival: {len(anti)} rational probes under XZ = -ZX, 4 under XZ = ZX; "
          f"(3/5, 4/5, 1) on the cone, inside the pyramid (best response 4/5)")


def main():
    try:
        cert_swaps()
        cert_form()
        cert_rival()
    except AssertionError as e:
        print("emergence: FAILED", e)
        return 1
    print("emergence: ALL PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
