#!/usr/bin/env python3
"""Exact certificate: the shadow of the flow of each part of the boundary.

A traceless A with A^2 = s I flows by M = p I + q A on the conic p^2 - s q^2 = 1 (a group; Lean:
`ObeliskV6.Bridges.FlowShadow`). Rational points of the conic, in flow order, by the stereographic
parameter m >= 0:  p = (1 + s m^2)/(1 - s m^2),  q = 2m/(1 - s m^2)  (for s > 0 only while s m^2 < 1).
The shadow of M squares each entry and normalises each column. For each pair of points m1 < m2 the
shadow process is divisible there when some stochastic table X has G2 = X G1; G1 is invertible
here, so X = G2 G1^{-1} and one negative entry certifies indivisibility. All in Fraction.

Cases:
  * the line A_c = [[0, 1], [c, 0]] (A_c^2 = c I) for rational c from -2 to 5: divisible for every
    pair when c >= 0 (exterior and boundary), indivisible when c < 0 (interior);
  * null control: A = 0 (the zero element), whose flow is I and whose shadow is constant;
  * other bases: the same generators conjugated by g = [[2, 1], [1, 1]]: the interior stays
    indivisible, while the exterior and boundary can fail to divide (recorded, not a contradiction:
    divisibility outside is a statement in the basis of the line A_c).
"""
from fractions import Fraction as F

CS = [F(-2), F(-1), F(-1, 2), F(-1, 10), F(0), F(1, 10), F(1, 2), F(1), F(2), F(5)]


def points(s, count=24):
    """Rational conic points in flow order."""
    out = []
    for k in range(count):
        m = F(k, 8)
        den = 1 - s * m * m
        if den <= 0:
            break
        out.append(((1 + s * m * m) / den, 2 * m / den))
    return out


def flow(A, p, q):
    a, b, c = A
    return [[p + q * a, q * b], [q * c, p - q * a]]


def conj(g, M):
    (a, b), (c, d) = g
    det = a * d - b * c
    gi = [[d / det, -b / det], [-c / det, a / det]]
    mm = lambda X, Y: [[sum(X[i][k] * Y[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    return mm(mm(g, M), gi)


def shadow(M):
    n = [M[0][j] ** 2 + M[1][j] ** 2 for j in range(2)]
    return [[M[i][j] ** 2 / n[j] for j in range(2)] for i in range(2)]


def min_divider(G1, G2):
    det = G1[0][0] * G1[1][1] - G1[0][1] * G1[1][0]
    if det == 0:
        return None
    inv = [[G1[1][1] / det, -G1[0][1] / det], [-G1[1][0] / det, G1[0][0] / det]]
    X = [[sum(G2[i][k] * inv[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    return min(min(r) for r in X)


def sweep(A, s, g=None):
    pts = points(s)
    sh = [shadow(conj(g, flow(A, p, q)) if g else flow(A, p, q)) for p, q in pts]
    worst, pairs, neg = None, 0, 0
    for i in range(len(sh)):
        for j in range(i + 1, len(sh)):
            m = min_divider(sh[i], sh[j])
            if m is None:
                continue
            pairs += 1
            neg += m < 0
            if worst is None or m < worst[0]:
                worst = (m, i, j)
    return {"pairs": pairs, "indivisible_pairs": neg,
            "min_entry": None if worst is None else str(worst[0]),
            "at": None if worst is None else [str(F(worst[1], 8)), str(F(worst[2], 8))]}


def certificate():
    line = {str(c): sweep((F(0), F(1), c), c) for c in CS}
    null = sweep((F(0), F(0), F(0)), F(0))
    g = [[F(2), F(1)], [F(1), F(1)]]
    other = {str(c): sweep((F(0), F(1), c), c, g) for c in (F(-1), F(0), F(1))}
    return {"line": line, "null": null, "conjugated": other}


if __name__ == "__main__":
    cert = certificate()
    for c, r in cert["line"].items():
        v = "divisible on every pair" if r["indivisible_pairs"] == 0 else \
            f"indivisible on {r['indivisible_pairs']} of {r['pairs']} pairs (min {float(F(r['min_entry'])):+.4g} at m = {r['at']})"
        print(f"A_c, c = {c:6s}: {v}")
    print(f"null A = 0: {cert['null']['indivisible_pairs']} indivisible of {cert['null']['pairs']} pairs")
    for c, r in cert["conjugated"].items():
        print(f"conjugated by [[2,1],[1,1]], c = {c:3s}: {r['indivisible_pairs']} indivisible of {r['pairs']} pairs")
