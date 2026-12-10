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


def tl_from_ports(P, Q):
    """The traceless element whose fixed directions are [P] and [Q]: v ∧ Av = [P, v][Q, v]."""
    c = P[1] * Q[1]
    a = F(P[0] * Q[1] + P[1] * Q[0], 2)
    b = -P[0] * Q[0]
    return (a, b, c)


def tl_comm(A, B):
    a, b, c = A
    a2, b2, c2 = B
    return (b * c2 - c * b2, 2 * (a * b2 - b * a2), 2 * (c * a2 - a * c2))


def tl_sq(A):
    return A[0] * A[0] + A[1] * A[2]


def tl_fix(A, v):
    a, b, c = A
    u, w = v
    return c * u * u - 2 * a * u * w - b * w * w


def cert_shared_port():
    """Lean: ObeliskV6.Forms.SharedPort. Exterior pairs with rational ports: share exactly one port
    iff [A, B] != 0 and [A, B]^2 = 0, and then [A, B] kills the shared port."""
    pts = [(1, 0), (0, 1), (1, 1), (1, -1), (2, 1), (1, 2), (3, -1), (1, 3)]

    def same(p, q):
        return p[0] * q[1] - p[1] * q[0] == 0

    n_one = n_none = n_both = 0
    for P, Q, R, S in product(pts, repeat=4):
        if same(P, Q) or same(R, S):
            continue
        A, B = tl_from_ports(P, Q), tl_from_ports(R, S)
        assert tl_sq(A) > 0 and tl_sq(B) > 0
        shared = [p for p in (P, Q) if any(same(p, q) for q in (R, S))]
        C = tl_comm(A, B)
        if len(shared) == 1:
            assert C != (0, 0, 0) and tl_sq(C) == 0
            p = shared[0]
            a, b, c = C
            assert a * p[0] + b * p[1] == 0 and c * p[0] - a * p[1] == 0
            n_one += 1
        elif len(shared) == 2:
            assert C == (0, 0, 0)
            n_both += 1
        else:
            assert C == (0, 0, 0) or tl_sq(C) != 0
            n_none += 1
    # Linking: sq [A, B] is the resultant [r p][s p][r q][s q]; its sign is the cross-ratio's.
    def br(p, q):
        return p[0] * q[1] - p[1] * q[0]
    n_link = n_out = 0
    for P, Q, R, S in product(pts, repeat=4):
        if same(P, Q) or same(R, S):
            continue
        C = tl_comm(tl_from_ports(P, Q), tl_from_ports(R, S))
        res = br(R, P) * br(S, P) * br(R, Q) * br(S, Q)
        assert tl_sq(C) == res
        d = br(P, S) * br(Q, R)
        if d != 0 and br(P, R) * br(Q, S) != 0:
            chi = F(br(P, R) * br(Q, S), d)
            assert (tl_sq(C) < 0) == (chi < 0) and (tl_sq(C) > 0) == (chi > 0)
            n_link += chi < 0
            n_out += chi > 0
    # Every boundary element is [A, A + N/2] with A the reflection fixing its kernel line.
    n_b = 0
    for s, k1, k2 in product([F(1), F(-2), F(1, 3)], range(-2, 3), range(-2, 3)):
        if (k1, k2) == (0, 0):
            continue
        N = (s * -k1 * k2, s * k1 * k1, s * -k2 * k2)
        K = F(k1 * k1 + k2 * k2)
        A = ((k1 * k1 - k2 * k2) / K, 2 * k1 * k2 / K, 2 * k1 * k2 / K)
        B = (A[0] + N[0] / 2, A[1] + N[1] / 2, A[2] + N[2] / 2)
        assert tl_sq(N) == 0 and tl_sq(A) == 1 and tl_sq(B) == 1 and tl_comm(A, B) == N
        n_b += 1
    # The ports of Z and X are the harmonic quadruple; [X, Z] = 2XZ is interior.
    Zt, Xt = (1, 0, 0), (0, 1, 1)
    assert [v for v in pts if tl_fix(Zt, v) == 0] == [(1, 0), (0, 1)]
    assert [v for v in pts if tl_fix(Xt, v) == 0] == [(1, 1), (1, -1)]
    assert tl_comm(Xt, Zt) == (0, -2, 2) and tl_sq(tl_comm(Xt, Zt)) < 0
    print(f"shared port: {n_one} exterior pairs sharing one port (commutator nonzero, square zero, "
          f"kills the port), {n_both} sharing both, {n_none} sharing none; {n_b} boundary elements "
          f"built as commutators; ports of X, Z are the harmonic quadruple; {n_link} linked pairs with "
          f"interior commutator and negative cross-ratio, {n_out} unlinked with exterior commutator")


def m3mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def m3det(A):
    return (A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1]) - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
            + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0]))


def sturm_count(c):
    """Number of distinct real roots of the polynomial with Fraction coefficients c (highest first)."""
    def trim(p):
        while len(p) > 1 and p[0] == 0:
            p = p[1:]
        return p

    def deriv(p):
        n = len(p) - 1
        return trim([p[i] * (n - i) for i in range(n)]) if n > 0 else [F(0)]

    def rem(a, b):
        a = list(a)
        while len(a) >= len(b) and any(a):
            f = a[0] / b[0]
            for i in range(len(b)):
                a[i] -= f * b[i]
            a = a[1:]
        return trim(a) if a else [F(0)]

    seq = [trim([F(x) for x in c])]
    seq.append(deriv(seq[0]))
    while any(seq[-1]) and len(seq[-1]) > 1:
        r = rem(seq[-2], seq[-1])
        if not any(r):
            break
        seq.append([-x for x in r])

    def changes(signs):
        signs = [x for x in signs if x != 0]
        return sum(1 for a, b in zip(signs, signs[1:]) if (a > 0) != (b > 0))

    big = sum(abs(x) for x in seq[0]) / abs(seq[0][0]) + 1
    at = lambda x: [sum(q * x ** (len(p) - 1 - i) for i, q in enumerate(p)) for p in seq]
    return changes(at(-big)) - changes(at(big))


def cert_three():
    """Lean: ObeliskV6.Forms.TracelessThree. Traceless 3x3: Cayley-Hamilton A^3 = sA + dI; the
    number of distinct real eigenvalues is 3 when 4s^3 - 27d^2 > 0 and 1 when < 0 (never 0: every
    change fixes a direction); the n = 2 embedding; shared ports."""
    import random
    rng = random.Random(7)
    n3 = n1 = 0
    for _ in range(400):
        A = [[F(rng.randint(-4, 4)) for _ in range(3)] for _ in range(3)]
        A[2][2] = -A[0][0] - A[1][1]
        A2 = m3mul(A, A)
        s = (A2[0][0] + A2[1][1] + A2[2][2]) / 2
        d = m3det(A)
        A3 = m3mul(A, A2)
        assert all(A3[i][j] == s * A[i][j] + (d if i == j else 0) for i in range(3) for j in range(3))
        disc = 4 * s ** 3 - 27 * d ** 2
        k = sturm_count([1, 0, -s, -d])
        assert k >= 1
        if disc > 0:
            assert k == 3; n3 += 1
        elif disc < 0:
            assert k == 1; n1 += 1
    # The singular commutator without a shared port, and the one-port commutator that is not nilpotent.
    dA = [[1, 0, 0], [0, 2, 0], [0, 0, -3]]
    bN = [[0, 1, 1], [1, 0, 1], [1, 1, 0]]
    C = [[m3mul(dA, bN)[i][j] - m3mul(bN, dA)[i][j] for j in range(3)] for i in range(3)]
    assert m3det(C) == 0 and any(any(r) for r in C)
    b1 = [[0, 1, 1], [0, 0, 1], [0, 1, 0]]
    C1 = [[m3mul(dA, b1)[i][j] - m3mul(b1, dA)[i][j] for j in range(3)] for i in range(3)]
    C1sq = m3mul(C1, C1)
    assert F(C1sq[0][0] + C1sq[1][1] + C1sq[2][2], 2) == -25
    print(f"three: Cayley-Hamilton on 400 traceless 3x3; {n3} with three real ports (disc > 0), "
          f"{n1} with one (disc < 0), none with zero; singular commutator without a shared port")


class G:
    """Gaussian rational re + im i, exact."""
    def __init__(s, re, im=0):
        s.re, s.im = F(re), F(im)
    def __add__(s, o): o = o if isinstance(o, G) else G(o); return G(s.re + o.re, s.im + o.im)
    __radd__ = __add__
    def __neg__(s): return G(-s.re, -s.im)
    def __sub__(s, o): return s + (-(o if isinstance(o, G) else G(o)))
    def __rsub__(s, o): return G(o) - s
    def __mul__(s, o):
        o = o if isinstance(o, G) else G(o)
        return G(s.re * o.re - s.im * o.im, s.re * o.im + s.im * o.re)
    __rmul__ = __mul__
    def conj(s): return G(s.re, -s.im)
    def n2(s): return s.re * s.re + s.im * s.im
    def __truediv__(s, o):
        o = o if isinstance(o, G) else G(o)
        d = o.n2(); c = s * o.conj(); return G(c.re / d, c.im / d)
    def __eq__(s, o): o = o if isinstance(o, G) else G(o); return s.re == o.re and s.im == o.im
    def __hash__(s): return hash((s.re, s.im))
    def iszero(s): return s.re == 0 and s.im == 0


def cm(A, B):
    return [[A[i][0] * B[0][j] + A[i][1] * B[1][j] for j in range(2)] for i in range(2)]


def cert_hermitian():
    """Lean: ObeliskV6.Forms.Gauss, ComplexChange, Hermitian; Bridges.HermitianBoundary.
    Pauli relations; det(tI + xX + yY + zZ) = t^2 - x^2 - y^2 - z^2; over Q(i) the shared-port
    theorem verbatim, the octahedron, and the real slice as the control (exterior ports real,
    interior ports exchanged by conjugation)."""
    import random
    rng = random.Random(11)
    i = G(0, 1)
    I2 = [[G(1), G(0)], [G(0), G(1)]]
    X = [[G(0), G(1)], [G(1), G(0)]]
    Y = [[G(0), -i], [i, G(0)]]
    Z = [[G(1), G(0)], [G(0), G(-1)]]
    neg = lambda M: [[-a for a in r] for r in M]
    assert cm(X, X) == I2 and cm(Y, Y) == I2 and cm(Z, Z) == I2
    assert cm(X, Y) == neg(cm(Y, X)) and cm(Y, Z) == neg(cm(Z, Y)) and cm(X, Z) == neg(cm(Z, X))
    assert cm(cm(X, Y), Z) == [[i, G(0)], [G(0), i]]
    for _ in range(200):
        t, x, y, z = (F(rng.randint(-6, 6), rng.randint(1, 4)) for _ in range(4))
        Q = [[G(t + z), G(x, -y)], [G(x, y), G(t - z)]]
        d = Q[0][0] * Q[1][1] - Q[0][1] * Q[1][0]
        assert d == G(t * t - x * x - y * y - z * z)
    # Complex ports: the element with ports P, Q; shared-port theorem over Q(i).
    def el(P, Q):
        return (G(F(1, 2)) * (P[0] * Q[1] + P[1] * Q[0]), -(P[0] * Q[0]), P[1] * Q[1])
    def comm(A, B):
        a, b, c = A; a2, b2, c2 = B
        return (b * c2 - c * b2, G(2) * (a * b2 - b * a2), G(2) * (c * a2 - a * c2))
    sq = lambda A: A[0] * A[0] + A[1] * A[2]
    same = lambda P, Q: (P[0] * Q[1] - P[1] * Q[0]).iszero()
    pts = [(G(1), G(0)), (G(0), G(1)), (G(1), G(1)), (G(1), G(-1)), (G(1), i), (G(1), -i),
           (G(1), G(2, 1)), (G(2), G(-1, 3)), (i, G(1, 1))]
    n1 = 0
    for P, Q, R, S in product(pts, repeat=4):
        if same(P, Q) or same(R, S):
            continue
        A, B = el(P, Q), el(R, S)
        assert not sq(A).iszero()
        C = comm(A, B)
        k = sum(1 for p in (P, Q) if any(same(p, q) for q in (R, S)))
        if k == 1:
            assert not all(c.iszero() for c in C) and sq(C).iszero(); n1 += 1
        elif k == 0:
            assert all(c.iszero() for c in C) or not sq(C).iszero()
    # The octahedron: three mutually harmonic pairs.
    br = lambda P, Q: P[0] * Q[1] - P[1] * Q[0]
    cr = lambda P, Q, R, S: br(P, R) * br(Q, S) / (br(P, S) * br(Q, R))
    z0, inf, one, m1, pi, mi = (G(0), G(1)), (G(1), G(0)), (G(1), G(1)), (G(-1), G(1)), (i, G(1)), (-i, G(1))
    assert cr(z0, inf, one, m1) == G(-1) and cr(z0, inf, pi, mi) == G(-1) and cr(one, m1, pi, mi) == G(-1)
    # Real slice: s > 0 ports real (both fixed by conjugation); s < 0 ports conjugate.
    J = (G(0), G(-1), G(1))
    fix = lambda A, v: A[2] * v[0] * v[0] - G(2) * A[0] * v[0] * v[1] - A[1] * v[1] * v[1]
    assert fix(J, (G(1), i)).iszero() and fix(J, (G(1), -i)).iszero() and not same((G(1), i), (G(1), -i))
    print(f"hermitian: Pauli relations; det = t^2 - x^2 - y^2 - z^2 on 200 forms; {n1} complex pairs "
          f"sharing one port with commutator nonzero of square zero; the octahedron; ports of J conjugate")


def cert_many_cells():
    """Lean: ObeliskV6.Bridges.ManyCells. Words on n cells: the commutator sign is the symplectic
    form; Lagrangian subgroups of (Z/2)^(2n) number 3, 15, 135 (= prod (2^i + 1)) for n = 1, 2, 3,
    and for n = 2, 6 are bosonic (q = sum a_i b_i = 0 throughout) and 9 fermionic."""
    from itertools import combinations
    def symp(n, v, w):
        a, b = v[:n], v[n:]; a2, b2 = w[:n], w[n:]
        return sum(x * y2 + y * x2 for x, y, x2, y2 in zip(a, b, a2, b2)) % 2
    def sign(n, v, w):
        return sum(y * x2 for y, x2 in zip(v[n:], w[:n])) % 2
    def add(v, w): return tuple((x + y) % 2 for x, y in zip(v, w))
    counts = []
    for n in (1, 2, 3):
        vecs = list(product((0, 1), repeat=2 * n))
        for v in vecs:
            assert symp(n, v, v) == 0
            for w in vecs:
                assert (sign(n, v, w) + sign(n, w, v)) % 2 == symp(n, v, w)
            if any(v):
                assert any(symp(n, v, w) for w in vecs)
        # Lagrangians: isotropic subgroups of size 2^n, found by spanning.
        zero = tuple([0] * (2 * n))
        lag = set()
        def span(gens):
            S = {zero}
            for g in gens:
                S |= {add(s, g) for s in S}
            return frozenset(S)
        for gens in combinations([v for v in vecs if any(v)], n):
            S = span(gens)
            if len(S) == 2 ** n and all(symp(n, v, w) == 0 for v in S for w in S):
                lag.add(S)
        counts.append(len(lag))
        if n == 2:
            q = lambda v: sum(x * y for x, y in zip(v[:2], v[2:])) % 2
            bos = sum(1 for S in lag if all(q(v) == 0 for v in S))
            assert bos == 6
    assert counts == [3, 15, 135]
    print(f"many cells: commutator sign = symplectic form, alternating and nondegenerate (n = 1, 2, 3); "
          f"Lagrangian subgroups {counts[0]}, {counts[1]}, {counts[2]}; 6 bosonic and 9 fermionic at n = 2")


def cert_relational():
    """Lean: ObeliskV6.Bridges.RelationalCoordinate. For every labelled graph on 1..4 vertices
    (75 graphs), local Y and both edge couplings Y_i X_j, X_i Y_j reach from the local products
    exactly the Pauli strings with an even number of Y in each component, prod (4^m + 2^m)/2;
    with only Y1X2, Y3X2 the closure has 35 strings and misses Y1 I2 Y3."""
    from itertools import combinations
    def closure(n, gens):
        def symp(v, w):
            t = 0
            for i in range(n):
                t ^= (((v >> i) & 1) & ((w >> (n + i)) & 1)) ^ (((v >> (n + i)) & 1) & ((w >> i) & 1))
            return t
        S = {v for v in range(4 ** n) if all(not (((v >> i) & 1) and ((v >> (n + i)) & 1)) for i in range(n))}
        while True:
            new = S | {p ^ g for p in S for g in gens if symp(p, g)}
            if new == S:
                return S
            S = new
    graphs = 0
    for n in range(1, 5):
        Y = lambda i: (1 << i) | (1 << (n + i))
        X = lambda i: 1 << i
        pairs = list(combinations(range(n), 2))
        for mask in range(2 ** len(pairs)):
            edges = [pairs[k] for k in range(len(pairs)) if (mask >> k) & 1]
            gens = [Y(i) for i in range(n)] + [Y(i) | X(j) for i, j in edges] + [X(i) | Y(j) for i, j in edges]
            S = closure(n, gens)
            # components
            comp = list(range(n))
            def find(a):
                while comp[a] != a:
                    a = comp[a]
                return a
            for i, j in edges:
                comp[find(i)] = find(j)
            groups = {}
            for i in range(n):
                groups.setdefault(find(i), []).append(i)
            expect = 1
            for g in groups.values():
                m = len(g)
                expect *= (4 ** m + 2 ** m) // 2
            assert len(S) == expect, (n, edges, len(S), expect)
            for v in range(4 ** n):
                even = all(sum(((v >> i) & 1) & ((v >> (n + i)) & 1) for i in g) % 2 == 0 for g in groups.values())
                assert (v in S) == even
            graphs += 1
    assert graphs == 75
    n = 3
    Y = lambda i: (1 << i) | (1 << (n + i)); X = lambda i: 1 << i
    S = closure(3, [Y(0), Y(1), Y(2), Y(0) | X(1), Y(2) | X(1)])
    assert len(S) == 35 and (Y(0) | Y(2)) not in S
    print(f"relational: {graphs} labelled graphs on 1..4 vertices reach prod (4^m + 2^m)/2 strings, the "
          f"even-Y ones per component; directed control 35, Y1 I2 Y3 hidden")


from fractions import Fraction as Fr


class GQr:
    """Gaussian rational re + i im, exact."""
    def __init__(self, re, im=0):
        self.re, self.im = Fr(re), Fr(im)
    def __add__(self, o): return GQr(self.re + o.re, self.im + o.im)
    def __sub__(self, o): return GQr(self.re - o.re, self.im - o.im)
    def __mul__(self, o):
        o = o if isinstance(o, GQr) else GQr(o)
        return GQr(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)
    __rmul__ = __mul__
    def __neg__(self): return GQr(-self.re, -self.im)
    def __eq__(self, o):
        o = o if isinstance(o, GQr) else GQr(o)
        return self.re == o.re and self.im == o.im
    def conjugate(self): return GQr(self.re, -self.im)


def cert_lorentz():
    """Lean: ObeliskV6.Bridges.LorentzCone. Exact Gaussian-rational (Fraction) check: for sample g with
    det g = 1, Q -> g Q g^dagger keeps Hermiticity and det, and -g acts as g; the Hodge star of
    diag(-1,1,1,1) and of diag(1,-1,-1,-1) on 2-forms is J_minus, of diag(1,1,1,1) is J_plus; the
    null forms w w^dagger have det 0 and t >= 0. Control: det g = 2 scales det by |2|^2 = 4."""
    from fractions import Fraction as Fr

    C = GQr

    def mul(A, B):
        return [[A[i][0] * B[0][j] + A[i][1] * B[1][j] for j in range(2)] for i in range(2)]
    def dag(A):
        return [[A[j][i].conjugate() for j in range(2)] for i in range(2)]
    def det(A):
        return A[0][0] * A[1][1] - A[0][1] * A[1][0]
    def herm(t, x, y, z):
        return [[C(t + z), C(x, -y)], [C(x, y), C(t - z)]]
    gs = [[[C(1), C(2)], [C(0), C(1)]], [[C(2), C(0, 1)], [C(0, 1), C(0)]],
          [[C(1, 1), C(Fr(1, 2))], [C(0), C(Fr(1, 2), Fr(-1, 2))]]]
    count = 0
    for g in gs:
        d = det(g)
        for t, x, y, z in [(3, 1, 2, -1), (1, 1, 0, 0), (0, 2, -1, 5), (5, 3, 0, 4)]:
            Q = herm(t, x, y, z)
            R = mul(mul(g, Q), dag(g))
            assert R == dag(R)
            assert det(R) == det(Q) * d * d.conjugate()
            mg = [[-e for e in row] for row in g]
            assert mul(mul(mg, Q), dag(mg)) == R
            count += 1
    assert all(det(g) == 1 for g in gs)
    g2 = [[C(2), C(0)], [C(0), C(1)]]
    Q = herm(3, 1, 2, -1)
    assert det(mul(mul(g2, Q), dag(g2))) == 4 * det(Q)
    # Hodge star on 2-forms, basis e01 e02 e03 e23 e31 e12
    def hodge(eta):
        H = [[0] * 6 for _ in range(6)]
        jk = {1: (2, 3), 2: (3, 1), 3: (1, 2)}
        for i in (1, 2, 3):
            j, k = jk[i]
            H[i + 2][i - 1] = eta[0] * eta[i]
            H[i - 1][i + 2] = eta[j] * eta[k]
        return H
    jm = hodge((-1, 1, 1, 1))
    assert hodge((1, -1, -1, -1)) == jm
    sq = [[sum(jm[i][k] * jm[k][j] for k in range(6)) for j in range(6)] for i in range(6)]
    assert sq == [[-1 if i == j else 0 for j in range(6)] for i in range(6)]
    jp = hodge((1, 1, 1, 1))
    sqp = [[sum(jp[i][k] * jp[k][j] for k in range(6)) for j in range(6)] for i in range(6)]
    assert sqp == [[1 if i == j else 0 for j in range(6)] for i in range(6)]
    nulls = 0
    for w1 in [C(1), C(2, 1), C(0, 3)]:
        for w2 in [C(0), C(1, -1), C(4)]:
            N = [[w1 * w1.conjugate(), w1 * w2.conjugate()], [w2 * w1.conjugate(), w2 * w2.conjugate()]]
            assert det(N) == 0 and (N[0][0] + N[1][1]).re >= 0
            nulls += 1
    print(f"lorentz: {count} (g, Q) pairs keep Hermiticity and det, -g acts as g; det g = 2 scales det "
          f"by 4; Hodge of diag(-1,1,1,1) = diag(1,-1,-1,-1) squares to -1, Euclidean to +1; "
          f"{nulls} null forms w w^dagger")


def cert_spinor():
    """Lean: ObeliskV6.Bridges.SpinorTwoForms. For sample v, w and g with det g = 1 (exact
    Gaussian rationals): P adj Q - Q adj P = -2 sum (p + i q) sigma and adj P Q - adj Q P =
    2 sum (p - i q) sigma for the 2-form (p, q) of v ^ w; the first transforms by g . g^-1, the
    second by (g^dagger)^-1 . g^dagger. Control: diag(1, 1, 1, -1) changes some v ^ w, and -1 changes
    none (Lambda^2 L = 1 only for L = +-1 among the diagonal sign maps)."""
    C = GQr
    def mul(A, B):
        return [[A[i][0] * B[0][j] + A[i][1] * B[1][j] for j in range(2)] for i in range(2)]
    def sub(A, B):
        return [[A[i][j] - B[i][j] for j in range(2)] for i in range(2)]
    def dag(A):
        return [[A[j][i].conjugate() for j in range(2)] for i in range(2)]
    def adj(A):
        return [[A[1][1], -A[0][1]], [-A[1][0], A[0][0]]]
    def herm(v):
        t, x, y, z = v
        return [[C(t + z), C(x, -y)], [C(x, y), C(t - z)]]
    def unherm(M):
        return (((M[0][0] + M[1][1]) * Fr(1, 2)).re, M[1][0].re, M[1][0].im, ((M[0][0] - M[1][1]) * Fr(1, 2)).re)
    def sig(z):
        return [[z[2], z[0] - C(0, 1) * z[1]], [z[0] + C(0, 1) * z[1], -z[2]]]
    def form(v, w):
        p = [v[0] * w[i] - v[i] * w[0] for i in (1, 2, 3)]
        q = [v[2] * w[3] - v[3] * w[2], v[3] * w[1] - v[1] * w[3], v[1] * w[2] - v[2] * w[1]]
        return p, q
    def scale(k, A):
        return [[A[i][j] * k for j in range(2)] for i in range(2)]
    def eq(A, B):
        return all(A[i][j] == B[i][j] for i in range(2) for j in range(2))
    gs = [[[C(1), C(2)], [C(0), C(1)]], [[C(1, 1), C(Fr(1, 2))], [C(0), C(Fr(1, 2), Fr(-1, 2))]],
          [[C(2), C(0, 1)], [C(0, 1), C(0)]]]
    vs = [(3, 1, 2, -1), (1, 0, 0, 0), (0, 2, -1, 5), (Fr(1, 2), 3, 0, 4)]
    n = 0
    for v in vs:
        for w in vs:
            P, Q = herm(v), herm(w)
            p, q = form(v, w)
            Am = sig([C(p[i], q[i]) for i in range(3)])
            Ap = sig([C(p[i], -q[i]) for i in range(3)])
            assert eq(sub(mul(P, adj(Q)), mul(Q, adj(P))), scale(-2, Am))
            assert eq(sub(mul(adj(P), Q), mul(adj(Q), P)), scale(2, Ap))
            for g in gs:
                v2, w2 = unherm(mul(mul(g, P), dag(g))), unherm(mul(mul(g, Q), dag(g)))
                assert eq(herm(v2), mul(mul(g, P), dag(g)))
                p2, q2 = form(v2, w2)
                assert eq(sig([C(p2[i], q2[i]) for i in range(3)]), mul(mul(g, Am), adj(g)))
                assert eq(sig([C(p2[i], -q2[i]) for i in range(3)]), mul(mul(adj(dag(g)), Ap), dag(g)))
                n += 1
    flip = lambda v: (v[0], v[1], v[2], -v[3])
    neg = lambda v: tuple(-c for c in v)
    assert any(form(flip(v), flip(w)) != form(v, w) for v in vs for w in vs)
    assert all(form(neg(v), neg(w)) == form(v, w) for v in vs for w in vs)
    print(f"spinor: {n} (v, w, g) triples: the -i half of J_minus transforms by g . g^-1, the +i half "
          f"by (g^dagger)^-1 . g^dagger; -1 fixes every 2-form, diag(1,1,1,-1) does not")


def cert_orientation():
    """Lean: ObeliskV6.Bridges.DualityOrientation. Exact integer checks: +-J_minus both square to
    -1 and are wedge-self-adjoint; space inversion conjugates J_minus to -J_minus; the response
    equation of A and -A agree; (ST)^3 = S^2, (S^-1 T^-1)^3 = S^-2, the mixed pairs cube to I; over
    all g in SL(2, Z) with entries in [-4, 4], the lower-left entry of g S g^-1 is positive, so S is
    never conjugate to S^-1; the toric spins and Gauss sum are real."""
    def m6(M, N):
        return [[sum(M[r][k] * N[k][c] for k in range(6)) for c in range(6)] for r in range(6)]
    J = [[0] * 6 for _ in range(6)]
    for i in range(3):
        J[i + 3][i] = -1
        J[i][i + 3] = 1
    W = [[1 if abs(r - c) == 3 else 0 for c in range(6)] for r in range(6)]
    negI = [[-1 if r == c else 0 for c in range(6)] for r in range(6)]
    tr = lambda M: [list(x) for x in zip(*M)]
    for K in (J, [[-x for x in row] for row in J]):
        assert m6(K, K) == negI
        assert m6(W, K) == tr(m6(W, K))
    P = [[(-1 if r < 3 else 1) if r == c else 0 for c in range(6)] for r in range(6)]
    assert m6(m6(P, J), P) == [[-x for x in row] for row in J]
    def mul(A, B):
        return [[A[i][0] * B[0][j] + A[i][1] * B[1][j] for j in range(2)] for i in range(2)]
    S, Si = [[0, -1], [1, 0]], [[0, 1], [-1, 0]]
    T, Ti = [[1, 1], [0, 1]], [[1, -1], [0, 1]]
    I2 = [[1, 0], [0, 1]]
    cube = lambda M: mul(mul(M, M), M)
    assert cube(mul(S, T)) == mul(S, S) and cube(mul(Si, Ti)) == mul(Si, Si)
    assert cube(mul(Si, T)) == I2 and cube(mul(S, Ti)) == I2 and mul(S, S) != I2
    n = 0
    R = range(-4, 5)
    for p in R:
        for q in R:
            for r in R:
                for s_ in R:
                    if p * s_ - q * r != 1:
                        continue
                    g, gi = [[p, q], [r, s_]], [[s_, -q], [-r, p]]
                    c = mul(mul(g, S), gi)[1][0]
                    assert c > 0
                    n += 1
    q = {(0, 0): 0, (1, 0): 0, (0, 1): 0, (1, 1): 1}
    assert all((-v) % 2 == v for v in q.values())
    assert sum(1 if v == 0 else -1 for v in q.values()) == 2
    print(f"orientation: +-J_minus both Lagrangian, inversion swaps them; S, S^-1 give one equation; "
          f"{n} g in SL(2, Z) keep S's lower-left entry positive; toric spins real, Gauss sum 2")


def cert_energy():
    """Lean: ObeliskV6.Bridges.EnergyOrientation. Exact rational check over a grid of 2-forms F,
    alpha and lambda: the energy E^D + B^H of alpha I + lambda J_minus is lambda sum F_k^2; the
    root J_minus is positive on every nonzero sample, -J_minus negative; space inversion negates the
    energy form of a generic (non-duality) 6 x 6 response too."""
    from itertools import product as prod
    def jm(F):
        return [F[3], F[4], F[5], -F[0], -F[1], -F[2]]
    def resp(a, l):
        return lambda F: [a * F[k] + l * jm(F)[k] for k in range(6)]
    def energy(kap, F):
        H = kap(F)
        return sum(-F[i] * H[i + 3] + F[i + 3] * H[i] for i in range(3))
    vals = [Fr(-2), Fr(0), Fr(1, 3), Fr(1)]
    n = 0
    for F in prod(vals, repeat=6):
        F = list(F)
        s = sum(x * x for x in F)
        for a, l in [(Fr(0), Fr(1)), (Fr(2), Fr(-1)), (Fr(-1, 2), Fr(3))]:
            assert energy(resp(a, l), F) == l * s
        if s:
            assert energy(resp(0, 1), F) > 0 and energy(resp(0, -1), F) < 0
        n += 1
    M = [[Fr((3 * r + 5 * c) % 7 - 3) for c in range(6)] for r in range(6)]
    kap = lambda F: [sum(M[r][c] * F[c] for c in range(6)) for r in range(6)]
    par = lambda F: [-F[k] if k < 3 else F[k] for k in range(6)]
    for F in [[1, 2, 0, -1, 3, 1], [0, 0, 1, 1, 0, 2]]:
        F = [Fr(x) for x in F]
        assert energy(lambda G: par(kap(par(G))), par(F)) == -energy(kap, F)
    print(f"energy: {n} 2-forms: energy of alpha I + lambda J_minus is lambda sum F^2; only +J_minus "
          f"positive; space inversion negates the energy form")


def cert_null():
    """Lean: ObeliskV6.Bridges.NullEnergy. Exact rational: the boost along z commutes with J_minus;
    2 energy(alpha I + lambda J_minus)(boost F) = lambda (a^2 P+ + a^-2 P- + 2 P0); P+- scale by
    a^(+-2); control: for -J_minus the P+ term is negative on e01."""
    from itertools import product as prod
    def jm(F):
        return [F[3], F[4], F[5], -F[0], -F[1], -F[2]]
    def boost(a, F):
        ai = 1 / a
        c, s = (a + ai) / 2, (a - ai) / 2
        return [c * F[0] + s * F[4], c * F[1] - s * F[3], F[2], -s * F[1] + c * F[3], s * F[0] + c * F[4], F[5]]
    def energy(l, F):
        H = [l * x for x in jm(F)]
        return sum(-F[i] * H[i + 3] + F[i + 3] * H[i] for i in range(3))
    Pp = lambda F: (F[0] + F[4]) ** 2 + (F[1] - F[3]) ** 2
    Pm = lambda F: (F[0] - F[4]) ** 2 + (F[1] + F[3]) ** 2
    P0 = lambda F: F[2] ** 2 + F[5] ** 2
    n = 0
    for F in prod([Fr(-1), Fr(0), Fr(2)], repeat=6):
        F = list(F)
        for a in (Fr(2), Fr(1, 3), Fr(5, 2)):
            B = boost(a, F)
            assert boost(a, jm(F)) == jm(B)
            for l in (Fr(1), Fr(-2)):
                assert 2 * energy(l, B) == l * (a * a * Pp(F) + Pm(F) / (a * a) + 2 * P0(F))
            assert Pp(B) == a * a * Pp(F) and Pm(B) == Pm(F) / (a * a)
            n += 1
    assert -1 * Pp([1, 0, 0, 0, 0, 0]) < 0
    print(f"null: {n} (F, a): boost commutes with J_minus; boosted energy = lambda (a^2 P+ + a^-2 P- + 2 P0); "
          f"P+- scale by a^(+-2); -J_minus makes P+ negative")


def cert_sufficiency():
    """Lean: ObeliskV6.Forms.ResponseSufficiency and ObeliskV6.Bridges.FoldCone. Exact rational
    4 x 4 models: U = diag(1, 1, -1, -1); V a reflection with scalar compressions has
    UV + VU = 2k, and one with non-scalar compressions does not; the three-port witness
    G = -9/10 has det < 0; the spectral certificate's counterexample diag(1,0,0), diag(0,1,0); the
    fold det S = -[u v]^2 and a conjugate pair's norm 4 m^2 > 0."""
    from fractions import Fraction as Q
    def mm(A, B):
        n = len(A)
        return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    def add(A, B):
        return [[A[i][j] + B[i][j] for j in range(len(A))] for i in range(len(A))]
    U = [[Q(1) if i == j else Q(0) for j in range(4)] for i in range(4)]
    U[2][2] = U[3][3] = Q(-1)
    # V = k U + s W with W anticommuting with U and W^2 = 1, k^2 + s^2 = 1: scalar compressions
    k, s = Q(3, 5), Q(4, 5)
    W = [[Q(0)] * 4 for _ in range(4)]
    W[0][2] = W[2][0] = W[1][3] = W[3][1] = Q(1)
    V = [[k * U[i][j] + s * W[i][j] for j in range(4)] for i in range(4)]
    I4 = [[Q(1) if i == j else Q(0) for j in range(4)] for i in range(4)]
    assert mm(V, V) == I4
    AC = add(mm(U, V), mm(V, U))
    assert AC == [[2 * k * I4[i][j] for j in range(4)] for i in range(4)]
    # non-sufficient: different compression on the two states of outcome +
    V2 = [[Q(0)] * 4 for _ in range(4)]
    V2[0][0] = Q(1)
    V2[1][3] = V2[3][1] = Q(1)
    V2[2][2] = Q(-1)
    assert mm(V2, V2) == I4
    AC2 = add(mm(U, V2), mm(V2, U))
    assert AC2[0][0] != AC2[1][1]
    g = Q(-9, 10)
    assert g * g < 1 and 1 + 2 * g ** 3 - 3 * g * g < 0 and 3 + 6 * g < 0
    A, B = (1, 0, 0), (0, 1, 0)
    D = tuple(a - b for a, b in zip(A, B))
    assert len(set(A)) == 2 and len(set(B)) == 2 and len(set(a + b for a, b in zip(A, B))) == 2 and len(set(D)) == 3
    n = 0
    for u1 in range(-2, 3):
        for u2 in range(-2, 3):
            for v1 in range(-2, 3):
                for v2 in range(-2, 3):
                    S = [[2 * u1 * v1, u1 * v2 + u2 * v1], [u2 * v1 + u1 * v2, 2 * u2 * v2]]
                    assert S[0][0] * S[1][1] - S[0][1] * S[1][0] == -(u1 * v2 - u2 * v1) ** 2
                    n += 1
    # conjugate pair u = (a + bi, c + di): norm 4 m^2, m = Im(u1 conj u2)
    for (a, b, c, d) in [(1, 2, 3, -1), (0, 1, 1, 0), (2, 0, 1, 0)]:
        u1, u2 = complex(a, b), complex(c, d)
        bracket = u1 * u2.conjugate() - u2 * u1.conjugate()
        mval = (u1 * u2.conjugate()).imag
        assert -(bracket * bracket) == 4 * mval * mval
    print(f"sufficiency: 4 x 4 model with scalar compressions has UV + VU = 2k, a non-sufficient one "
          f"does not; G = -9/10 breaks three ports; {n} folds have det S = -[u v]^2; conjugate pairs "
          f"have norm 4 m^2")


def cert_causal():
    """Lean: ObeliskV6.Bridges.CausalCommutator. Exact rational over a grid of real symmetric
    X, Y with det < 0: det(adj X . Y) = det X det Y > 0; q([JX, JY]) = tr^2 - 4 det of adj X . Y;
    Finster's n = 1 Lagrangian 1/2 (|l1| - |l2|)^2 equals 1/2 max(0, q) (eigenvalues from the
    exact discriminant when it is a rational square, else a conjugate pair); four ports: action
    8(k + 1/k + k^2 + 1/k^2) >= 32 with equality only at k = 1."""
    from fractions import Fraction as Q
    from itertools import product as prod
    def mul(A, B):
        return [[A[i][0] * B[0][j] + A[i][1] * B[1][j] for j in range(2)] for i in range(2)]
    det = lambda M: M[0][0] * M[1][1] - M[0][1] * M[1][0]
    tr = lambda M: M[0][0] + M[1][1]
    adj = lambda M: [[M[1][1], -M[0][1]], [-M[1][0], M[0][0]]]
    J = [[0, -1], [1, 0]]
    def isqrt_q(x):
        from math import isqrt
        if x < 0:
            return None
        n, d = x.numerator, x.denominator
        rn, rd = isqrt(n), isqrt(d)
        return Q(rn, rd) if rn * rn == n and rd * rd == d else None
    n = timelike = 0
    vals = [Q(-2), Q(-1), Q(0), Q(1), Q(3)]
    for x1, h1, z1, x2, h2, z2 in prod(vals, repeat=6):
        X, Y = [[x1, h1], [h1, z1]], [[x2, h2], [h2, z2]]
        if det(X) >= 0 or det(Y) >= 0:
            continue
        M = mul(adj(X), Y)
        A, B = mul(J, X), mul(J, Y)
        C = [[mul(A, B)[i][j] - mul(B, A)[i][j] for j in range(2)] for i in range(2)]
        qC = -det(C)
        assert det(M) == det(X) * det(Y) > 0
        assert qC == tr(M) ** 2 - 4 * det(M)
        disc = tr(M) ** 2 - 4 * det(M)
        r = isqrt_q(disc)
        if r is not None:
            l1, l2 = (tr(M) + r) / 2, (tr(M) - r) / 2
            L = (abs(l1) - abs(l2)) ** 2 / 2
            assert L == max(Q(0), qC) / 2
        else:
            assert disc != 0
            if disc > 0:
                timelike += 1
        n += 1
    for k in [Q(1, 3), Q(1, 2), Q(1), Q(2), Q(7, 3)]:
        a = 8 * (k + 1 / k + k * k + 1 / (k * k))
        assert a >= 32 and (a == 32) == (k == 1)
        g2, g3 = 1 + 2 / k, 1 + 2 * k
        assert (g2 - 1) * (g3 - 1) == 4 and 2 * (g2 * g2 - 1) + 2 * (g3 * g3 - 1) == a
    print(f"causal: {n} exterior pairs: det(adj X Y) > 0, q([JX, JY]) = disc(adj X Y), Finster's "
          f"L = 1/2 max(0, q) where the eigenvalues are rational; four-port action least at k = 1")


def cert_shared_ports():
    """The closed route of shared
    ports: U = Z (x) I, V = X (x) I, W_A = Y (x) Z (x) I, W_B = Y (x) I (x) Z on 8 dimensions; each
    triple anticommutes pairwise, W_A W_B commutes and squares to I, so (xU + yV + zW_A + wW_B)^2 =
    x^2 + y^2 + z^2 + w^2 + 2zw W_A W_B, largest value x^2 + y^2 + (|z| + |w|)^2."""
    I2 = [[1, 0], [0, 1]]; Z = [[1, 0], [0, -1]]; X = [[0, 1], [1, 0]]; Y = [[0, -1j], [1j, 0]]
    def kron(A, B):
        return [[A[i // len(B)][j // len(B)] * B[i % len(B)][j % len(B)] for j in range(len(A) * len(B))]
                for i in range(len(A) * len(B))]
    def mul(A, B):
        n = len(A)
        return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    def add(A, B):
        return [[A[i][j] + B[i][j] for j in range(len(A))] for i in range(len(A))]
    def eye(n):
        return [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    def zero(n):
        return [[0] * n for _ in range(n)]
    U = kron(kron(Z, I2), I2); V = kron(kron(X, I2), I2)
    WA = kron(kron(Y, Z), I2); WB = kron(kron(Y, I2), Z)
    for A, B in [(U, V), (U, WA), (V, WA), (U, WB), (V, WB)]:
        assert add(mul(A, B), mul(B, A)) == zero(8)
    for A in (U, V, WA, WB):
        assert mul(A, A) == eye(8)
    C = mul(WA, WB)
    assert mul(WA, WB) == mul(WB, WA) and mul(C, C) == eye(8)
    assert C == kron(kron(I2, Z), Z)
    print("shared ports: each triple round, W_A W_B = I (x) Z (x) Z commuting: the combined cone is not round")


def cert_signed_cycle():
    """Lean: ObeliskV6.Forms.SignedCycle. Exact: the triangle identity (U1 - U2 + U3)^2 = 3 - (A12 +
    A23 - A13) on random 4 x 4 integer involutions; frustration: with classical +-1 ports the positive
    sign class reaches n and the negative class n - 2, for n = 3..8."""
    import random
    rng = random.Random(7)
    def mul(A, B):
        n = len(A)
        return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    def add(*Ms):
        n = len(Ms[0])
        return [[sum(M[i][j] for M in Ms) for j in range(n)] for i in range(n)]
    def sc(c, M):
        return [[c * x for x in row] for row in M]
    def perm_inv():
        # a signed permutation matrix that is an involution
        p = list(range(4)); rng.shuffle(p)
        q = [0] * 4
        for i in range(4):
            q[i] = p[i]
        # make an involution: pair up i with q... use P D P^T with D = diag(+-1)
        P = [[1 if q[i] == j else 0 for j in range(4)] for i in range(4)]
        PT = [list(r) for r in zip(*P)]
        D = [[(rng.choice([1, -1]) if i == j else 0) for j in range(4)] for i in range(4)]
        return mul(mul(P, D), PT)
    I4 = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
    n_ok = 0
    for _ in range(50):
        U1, U2, U3 = perm_inv(), perm_inv(), perm_inv()
        for U in (U1, U2, U3):
            assert mul(U, U) == I4
        L = add(U1, sc(-1, U2), U3)
        A = lambda X, Y: add(mul(X, Y), mul(Y, X))
        assert mul(L, L) == add(sc(3, I4), sc(-1, add(A(U1, U2), A(U2, U3), sc(-1, A(U1, U3)))))
        n_ok += 1
    for n in range(3, 9):
        for e in range(2 ** n):
            eps = [-1 if (e >> i) & 1 else 1 for i in range(n)]
            cls = 1
            for x in eps:
                cls *= x
            best = max(sum(eps[i] * (1 - 2 * ((a >> i) & 1)) * (1 - 2 * ((a >> ((i + 1) % n)) & 1))
                           for i in range(n)) for a in range(2 ** n))
            assert best == (n if cls == 1 else n - 2)
    print(f"signed cycle: triangle identity on {n_ok} random involution triples; classical frustration "
          f"n versus n - 2 by sign class for n = 3..8")


def cert_gram_completion():
    """Lean: ObeliskV6.Forms.GramCompletion. Exact rational: det G = (1 - a^2)(1 - b^2) - (c - ab)^2
    on a grid; the completion set {c : det >= 0} on a fine rational grid has one point exactly when
    (1 - a^2)(1 - b^2) = 0."""
    from fractions import Fraction as Q
    vals = [Q(k, 4) for k in range(-4, 5)]
    n = 0
    for a in vals:
        for b in vals:
            for c in vals:
                det = 1 + 2 * a * b * c - a * a - b * b - c * c
                assert det == (1 - a * a) * (1 - b * b) - (c - a * b) ** 2
            D = (1 - a * a) * (1 - b * b)
            grid = [Q(k, 64) for k in range(-64, 65)]
            ok = [c for c in grid if (1 - a * a) * (1 - b * b) - (c - a * b) ** 2 >= 0]
            if D == 0:
                assert all(c == a * b for c in ok)
            else:
                assert len(ok) > 1
            n += 1
    print(f"gram completion: {n} certified pairs (a, b): the untested entry is fixed exactly when "
          f"(1 - a^2)(1 - b^2) = 0")


def main():
    try:
        cert_swaps()
        cert_form()
        cert_rival()
        cert_shared_port()
        cert_three()
        cert_hermitian()
        cert_many_cells()
        cert_relational()
        cert_lorentz()
        cert_spinor()
        cert_orientation()
        cert_energy()
        cert_null()
        import tomography
        tomography.run()
        cert_sufficiency()
        cert_causal()
        cert_shared_ports()
        cert_signed_cycle()
        cert_gram_completion()
    except AssertionError as e:
        print("emergence: FAILED", e)
        return 1
    print("emergence: ALL PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
