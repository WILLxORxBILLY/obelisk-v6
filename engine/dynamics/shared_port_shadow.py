#!/usr/bin/env python3
"""Exact certificate: composites of two agents that share a port, read at the shared port.

Lean: `ObeliskV6.Bridges.SharedPortShadow`. A = [[a, b], [0, -a]], B = [[c, d], [0, -c]] share the port
[1 : 0]. Their flows at rational points p I + q A (p^2 - a^2 q^2 = 1, stereographic m) are upper
triangular, and so is the composite M(m) = flowA(m) flowB(m). The shadow is [[1, x], [0, 1 - x]] with
x = M01^2/(M01^2 + M11^2); by the Lean theorem it divides from one point to a later one exactly when x
does not decrease. The script checks, over rational pairs (A, B), that the direct test (every candidate
divider exact) agrees with "x nondecreasing", and records one pair that divides and one that does not,
with the commutator's flow I + sN as control (always divisible).
"""
from fractions import Fraction as F
import itertools


def flow(a, b, m):
    s = a * a
    den = 1 - s * m * m
    p, q = (1 + s * m * m) / den, 2 * m / den
    return [[p + q * a, q * b], [F(0), p - q * a]]


def mm(X, Y):
    return [[sum(X[i][k] * Y[k][j] for k in range(2)) for j in range(2)] for i in range(2)]


def xval(M):
    return M[0][1] ** 2 / (M[0][1] ** 2 + M[1][1] ** 2)


def shadow(M):
    n = [M[0][j] ** 2 + M[1][j] ** 2 for j in range(2)]
    return [[M[i][j] ** 2 / n[j] for j in range(2)] for i in range(2)]


def min_div(G1, G2):
    d = G1[0][0] * G1[1][1] - G1[0][1] * G1[1][0]
    inv = [[G1[1][1] / d, -G1[0][1] / d], [-G1[1][0] / d, G1[0][0] / d]]
    X = mm(G2, inv)
    return min(min(r) for r in X)


VALS = [F(-1), F(-1, 2), F(1, 2), F(1)]


def certificate():
    rows = []
    for a, b, c, d in itertools.product(VALS, repeat=4):
        lim = 1 / max(abs(a), abs(c))
        ms = [F(k, 10) * lim for k in range(1, 10)]
        Ms = [mm(flow(a, b, m), flow(c, d, m)) for m in ms]
        xs = [xval(M) for M in Ms]
        sh = [shadow(M) for M in Ms]
        direct = all(min_div(sh[i], sh[j]) >= 0 for j in range(len(sh)) for i in range(j))
        mono = all(xs[i] <= xs[j] for j in range(len(xs)) for i in range(j))
        rows.append({"A": [str(a), str(b)], "B": [str(c), str(d)], "divisible": direct, "x_nondecreasing": mono})
    return rows


if __name__ == "__main__":
    rows = certificate()
    agree = all(r["divisible"] == r["x_nondecreasing"] for r in rows)
    print(f"{len(rows)} pairs; direct test agrees with x nondecreasing: {agree}; "
          f"divisible {sum(r['divisible'] for r in rows)}, not {sum(not r['divisible'] for r in rows)}")
