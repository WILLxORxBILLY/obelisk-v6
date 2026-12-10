#!/usr/bin/env python3
"""Exact certificate: the unitary (interior) flow read in a complex orthonormal basis.

Lean: `ObeliskV6.Bridges.UnitaryShadow`. H = [[w, z], [conj z, -w]] with w^2 + |z|^2 = 1, flow
U = c I - i s H on rational points (c, s) of the circle, in flow order (stereographic m >= 0, up to
the half turn). The shadow |U_jk|^2 is sym2(mu), mu = c^2 - s^2 + 2 s^2 w^2. For each rational
reading (w, z) the script checks every pair of flow points exactly: divisible on every pair exactly
when w^2 = 1 (the reading is the ports); the cross-ratio of the reading with the ports is
-(1 - w)/(1 + w).
"""
from fractions import Fraction as F

READINGS = [(F(1), (F(0), F(0))), (F(-1), (F(0), F(0))), (F(3, 5), (F(4, 5), F(0))),
            (F(0), (F(3, 5), F(4, 5))), (F(1, 3), (F(2, 3), F(2, 3))), (F(-7, 9), (F(4, 9), F(4, 9))),
            (F(0), (F(1), F(0)))]


def circle(count=40):
    pts = []
    for k in range(count):
        m = F(k, 8)
        pts.append(((1 - m * m) / (1 + m * m), 2 * m / (1 + m * m)))
    return pts


def mu(c, s, w):
    return c * c - s * s + 2 * s * s * w * w


def divides(m1, m2):
    """sym2 m1 -> sym2 m2 divisible iff m2 = k m1 with |k| <= 1."""
    if m1 == 0:
        return m2 == 0
    return abs(m2 / m1) <= 1


def certificate():
    rows = []
    pts = circle()
    for w, (zr, zi) in READINGS:
        assert w * w + zr * zr + zi * zi == 1
        mus = [mu(c, s, w) for c, s in pts]
        fail = next(((i, j) for j in range(len(mus)) for i in range(j) if not divides(mus[i], mus[j])), None)
        chi = None if w == -1 else -(1 - w) / (1 + w)
        rows.append({"w": str(w), "z": [str(zr), str(zi)], "chi": None if chi is None else str(chi),
                     "divisible": fail is None,
                     "first_fail": None if fail is None else [str(pts[fail[0]][1]), str(pts[fail[1]][1])]})
    return rows


if __name__ == "__main__":
    for r in certificate():
        print(r)
