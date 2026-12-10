#!/usr/bin/env python3
"""Exact witness (Fraction only): BM-012's pencil invariant I(A, B) = tr([A,B]^2) / (2 det(B - A)) and the
causal action L = (1/2) max(q, 0) of two dualities ([A, B]^2 = q I) are not one quantity.

1. Every real 2x2 pair: q = I * det(B - A) (Cayley-Hamilton on the traceless commutator).
2. Two dualities (traceless, A^2 = B^2 = I, g = tr(AB)/2): I = 2(1 + g) = -det(A + B), q = I(I - 4),
   I(A, B) + I(A, -B) = 4, I(A, B) * I(A, -B) = -q; Finster's action on the moduli of spec(AB) is max(q, 0)/2.
3. BM-012 reversible path T_s(z): on the quotient (functions mod constants) I = s^2 and q = s^2 det(B - A) < 0,
   so the action reading vanishes on the whole family. Witness pi uniform, s = 1, z = (1/4, 1/2): I = 1, q = -3/16.
4. Rank-one projectors: I(P, Q) = tr(PQ), q = -I(1 - I).
5. Null controls: commuting gates, a constant-projector pair, and B = -A give I = q = 0.
Exits non-zero on any failure.
"""
from fractions import Fraction as F
import random
import sys


def mul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def sub(A, B):
    return [[a - b for a, b in zip(r, s)] for r, s in zip(A, B)]


def add(A, B):
    return [[a + b for a, b in zip(r, s)] for r, s in zip(A, B)]


def neg(A):
    return [[-a for a in r] for r in A]


def tr(A):
    return sum(A[i][i] for i in range(len(A)))


def det2(A):
    return A[0][0] * A[1][1] - A[0][1] * A[1][0]


def comm(A, B):
    return sub(mul(A, B), mul(B, A))


def inv(A, B):
    C = comm(A, B)
    return tr(mul(C, C)) / (2 * det2(sub(B, A)))


def q(A, B):
    C2 = mul(comm(A, B), comm(A, B))
    assert C2[0][1] == 0 and C2[1][0] == 0 and C2[0][0] == C2[1][1]
    return C2[0][0]


def action_AB(A, B):
    """Finster's action on the moduli of the eigenvalues of AB, (|l1| - |l2|)^2 / 2."""
    M = mul(A, B)
    t, d = tr(M), det2(M)
    disc = t * t - 4 * d
    if disc <= 0:
        return F(0)
    return (disc if d > 0 else t * t) / 2


def duality(a, b):
    return [[a, b], [(1 - a * a) / b, -a]]


def quot(M):
    def act(f):
        g = [sum(M[i][k] * f[k] for k in range(3)) for i in range(3)]
        return [g[0] - g[2], g[1] - g[2]]
    c1, c2 = act([1, 0, 0]), act([0, 1, 0])
    return [[c1[0], c2[0]], [c1[1], c2[1]]]


def T(p, qv, rho, s, z):
    return [[1 - rho * z / p, 0, rho * z / p], [0, 1 - rho * (s - z) / qv, rho * (s - z) / qv], [z, s - z, 1 - s]]


def proj(x, y):
    n = x * x + y * y
    return [[x * x / n, x * y / n], [x * y / n, y * y / n]]


def main():
    ok = True

    def cert(name, cond):
        nonlocal ok
        ok &= bool(cond)
        print(("ok  " if cond else "FAIL"), name)

    rng = random.Random(1)
    good = True
    for _ in range(300):
        A = [[F(rng.randint(-9, 9), rng.randint(1, 5)) for _ in range(2)] for _ in range(2)]
        B = [[F(rng.randint(-9, 9), rng.randint(1, 5)) for _ in range(2)] for _ in range(2)]
        if det2(sub(B, A)) != 0:
            good &= q(A, B) == inv(A, B) * det2(sub(B, A))
    cert("q = I det(B - A) on 300 rational pairs", good)

    good = True
    for A, B in [(duality(F(1), F(1)), duality(F(0), F(1))), (duality(F(1), F(1)), duality(F(2), F(-1))),
                 (duality(F(1, 2), F(1)), duality(F(-1, 3), F(2))), (duality(F(1), F(1)), duality(F(3), F(1, 5)))]:
        g, i, qq = tr(mul(A, B)) / 2, inv(A, B), q(A, B)
        good &= (i == 2 * (1 + g) == -det2(add(A, B)) and qq == i * (i - 4)
                 and i + inv(A, neg(B)) == 4 and i * inv(A, neg(B)) == -qq and action_AB(A, B) == max(qq, 0) / 2)
    cert("dualities: I = 2(1+g) = -det(A+B), q = I(I-4), L = max(q,0)/2", good)

    good = True
    for p, qv, rho, s, za, zb in [(F(1, 3), F(1, 3), F(1, 3), F(1), F(1, 4), F(1, 2)),
                                   (F(1, 2), F(1, 4), F(1, 4), F(1, 2), F(1, 10), F(1, 5)),
                                   (F(2, 5), F(1, 5), F(2, 5), F(3, 4), F(1, 8), F(1, 2))]:
        A, B = quot(T(p, qv, rho, s, za)), quot(T(p, qv, rho, s, zb))
        good &= inv(A, B) == s * s and q(A, B) == s * s * det2(sub(B, A)) < 0
    u = (F(1, 3), F(1, 3), F(1, 3), F(1))
    A, B = quot(T(*u, F(1, 4))), quot(T(*u, F(1, 2)))
    good &= inv(A, B) == 1 and q(A, B) == F(-3, 16)
    cert("BM-012 path: I = s^2, q < 0 (witness I = 1, q = -3/16, L = 0)", good)

    P, Q = proj(F(1), F(0)), proj(F(1), F(2))
    c = tr(mul(P, Q))
    cert("projectors: I = tr(PQ) = 1/5, q = -I(1-I)", inv(P, Q) == c == F(1, 5) and q(P, Q) == -c * (1 - c))

    A = [[F(2), F(1)], [F(0), F(3)]]
    B = add(mul(A, A), [[F(1), 0], [0, F(1)]])
    Pp = proj(F(1), F(3))
    A2 = add([[F(1), 0], [0, F(1)]], Pp)
    B2 = add([[F(2), 0], [0, F(2)]], [[5 * x for x in r] for r in Pp])
    Z = duality(F(1), F(1))
    cert("null controls: commuting, constant projector, B = -A give I = q = 0",
         inv(A, B) == q(A, B) == 0 and inv(A2, B2) == q(A2, B2) == 0 and inv(Z, neg(Z)) == q(Z, neg(Z)) == 0)
    cert("action on spec(AB) is not a function of q off dualities (commuting pair: q = 0, L = 200)",
         action_AB(A, B) == 200)
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
