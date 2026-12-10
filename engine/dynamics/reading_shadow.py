#!/usr/bin/env python3
"""Exact certificate: which readings see a flow's shadow as divisible.

Lean: `ObeliskV6.Bridges.ReadingShadow`. A reading is a basis (u, v); the generator A is written in
it as A' = B^{-1} A B, B = [u v]. With F the fixed-direction quadratic of A', perm(p I + q A') =
1 - 2 q^2 F(e0) F(e1) on the conic, and the shadow collapses exactly where perm = 0.

For each part (exterior X = [[0,1],[1,0]], ports [1:1], [-1:1]; boundary N = [[0,1],[0,0]], port
[1:0]; interior J = [[0,-1],[1,0]], no port) and each rational reading u = (1, a), v = (b, 1) on a
grid, the script takes rational flow points in flow order (p, q from the stereographic parameter m;
for N, p = 1, q = m), computes every shadow and every candidate divider exactly, and records:
F(e0) F(e1), the cross-ratio chi(u, v; ports) for X, whether the shadow divides on every pair, and
the first pair that fails. The claims checked by `check.py`:
  * F(e0) F(e1) <= 0  =>  divisible on every tested pair;
  * F(e0) F(e1) > 0   =>  some pair fails, and the first failing later point lies past the collapse
    q^2 = 1/(2 F(e0) F(e1));
  * for X, sign F(e0) F(e1) = sign chi.
"""
from fractions import Fraction as F
import itertools

GENS = {"exterior": (F(0), F(1), F(1)), "boundary": (F(0), F(1), F(0)), "interior": (F(0), F(-1), F(1))}
GRID = [F(-3), F(-1), F(-1, 3), F(0), F(1, 2), F(2)]


def mm(X, Y):
    return [[sum(X[i][k] * Y[k][j] for k in range(2)) for j in range(2)] for i in range(2)]


def inv(X):
    d = X[0][0] * X[1][1] - X[0][1] * X[1][0]
    return [[X[1][1] / d, -X[0][1] / d], [-X[1][0] / d, X[0][0] / d]]


def in_reading(A, B):
    a, b, c = A
    M = mm(mm(inv(B), [[a, b], [c, -a]]), B)
    return (M[0][0], M[0][1], M[1][0])


def points(A, count=40):
    a, b, c = A
    s = a * a + b * c
    out = []
    step = F(1, 48) if s > 0 else F(1, 6)
    for k in range(count if s <= 0 else 48):
        m = k * step
        if s == 0:
            out.append((F(1), m))
            continue
        den = 1 - s * m * m
        if den <= 0:
            break
        out.append(((1 + s * m * m) / den, 2 * m / den))
    return out


def shadow(M):
    n = [M[0][j] ** 2 + M[1][j] ** 2 for j in range(2)]
    return [[M[i][j] ** 2 / n[j] for j in range(2)] for i in range(2)]


def min_divider(G1, G2):
    d = G1[0][0] * G1[1][1] - G1[0][1] * G1[1][0]
    if d == 0:
        return None
    X = mm(G2, inv(G1))
    return min(min(r) for r in X)


def bracket(P, Q):
    return P[0] * Q[1] - P[1] * Q[0]


def run():
    rows = []
    for name, A in GENS.items():
        for a, b in itertools.product(GRID, GRID):
            B = [[F(1), b], [a, F(1)]]
            if B[0][0] * B[1][1] - B[0][1] * B[1][0] == 0:
                continue
            Ar = in_reading(A, B)
            ar, br, cr = Ar
            FF = cr * (-br)                        # F(e0) F(e1)
            pts = points(Ar)
            Ms = [[[p + q * ar, q * br], [q * cr, p - q * ar]] for p, q in pts]
            sh = [shadow(M) for M in Ms]
            fail = None
            for j in range(len(sh)):
                for i in range(j):
                    md = min_divider(sh[i], sh[j])
                    if md is not None and md < 0:
                        fail = (i, j)
                        break
                if fail:
                    break
            row = {"part": name, "u": ["1", str(a)], "v": [str(b), "1"], "FF": str(FF),
                   "divisible": fail is None}
            if fail:
                qj = pts[fail[1]][1]
                row["first_fail_q2"] = str(qj * qj)
                row["collapse_q2"] = str(1 / (2 * FF)) if FF > 0 else None
            if name == "exterior":
                P, Q, U, V = (F(1), F(1)), (F(-1), F(1)), (F(1), a), (b, F(1))
                den = bracket(U, Q) * bracket(V, P)
                row["chi"] = None if den == 0 else str(bracket(U, P) * bracket(V, Q) / den)
            rows.append(row)
    return rows


def certificate():
    return run()


if __name__ == "__main__":
    rows = run()
    for part in GENS:
        r = [x for x in rows if x["part"] == part]
        sep = [x for x in r if F(x["FF"]) <= 0]
        one = [x for x in r if F(x["FF"]) > 0]
        print(f"{part:9s}: {len(r)} readings; F(e0)F(e1) <= 0: {len(sep)}, all divisible: "
              f"{all(x['divisible'] for x in sep)};  F(e0)F(e1) > 0: {len(one)}, all fail: "
              f"{all(not x['divisible'] for x in one)}")
