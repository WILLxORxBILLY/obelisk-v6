#!/usr/bin/env python3
"""Exact certificate: holonomy of the transport between cells that share a port.

Companion to `core/ObeliskV6/Bridges/PortTransport.lean`. A port is a vector in Q^2 (or Q(i)^2);
[p, q] = p_u q_v - p_v q_u. The transport from cell {x, s} to cell {y, s} keeps s and is
  v -> ([v, s]/[y, s]) y + ([x, v]/[x, s]) s.
Checked exactly, over Q and over Q(i), on fixed families of ports in general position:
  * each transport has determinant 1 (keeps the bracket);
  * a star of k cells sharing one port (k = 3..6) has holonomy I (flat);
  * a triangle of cells {a,b} -> {b,c} -> {c,a} -> {a,b} has holonomy H with H^2 = -I and
    trace 0 (a quarter turn: the conjugacy class of e^{-i pi Z/4} up to the scalar e^{-i pi/4},
    as in `port_loops.py`), and H sends the line of a to the line of b;
  * matched rival: a square of cells {a,b} -> {b,c} -> {c,d} -> {d,a} -> {a,b} is not flat either,
    and its holonomy is not a quarter turn in general (trace recorded), so the fixed quarter turn is
    specific to the triangle;
  * the square's trace is -(x + 1/x) with x = [a,b][c,d]/([a,d][b,c]) (exactly, both families);
  * the harmonic square (opposite ports separating harmonically, x = 1: ports 1:0, 1:1, 0:1, 1:-1)
    has holonomy -I (flat);
  * null control: the constant loop {x, s} -> {x, s} -> {x, s} has holonomy I (curvature 0).
"""
import json
from fractions import Fraction as F
from pathlib import Path

CERT = Path(__file__).resolve().parent / "certs" / "cell_holonomy.json"


class C:
    """Exact Q(i)."""

    def __init__(self, re, im=0):
        self.re, self.im = F(re), F(im)

    def __add__(self, o):
        return C(self.re + o.re, self.im + o.im)

    def __sub__(self, o):
        return C(self.re - o.re, self.im - o.im)

    def __mul__(self, o):
        return C(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def __truediv__(self, o):
        n = o.re * o.re + o.im * o.im
        return self * C(o.re / n, -o.im / n)

    def __neg__(self):
        return C(-self.re, -self.im)

    def __eq__(self, o):
        return self.re == o.re and self.im == o.im

    def iszero(self):
        return self.re == 0 and self.im == 0

    def js(self):
        return [str(self.re), str(self.im)]


def br(p, q):
    return p[0] * q[1] - p[1] * q[0]


def transport_matrix(x, s, y):
    """Columns: images of e1 = (1,0), e2 = (0,1)."""
    def img(v):
        k1 = br(v, s) / br(y, s)
        k2 = br(x, v) / br(x, s)
        return (k1 * y[0] + k2 * s[0], k1 * y[1] + k2 * s[1])
    c1, c2 = img((C(1), C(0))), img((C(0), C(1)))
    return [[c1[0], c2[0]], [c1[1], c2[1]]]


def mm(A, B):
    return [[A[i][0] * B[0][j] + A[i][1] * B[1][j] for j in range(2)] for i in range(2)]


def det(A):
    return A[0][0] * A[1][1] - A[0][1] * A[1][0]


def tr(A):
    return A[0][0] + A[1][1]


def is_scalar(A, k):
    return A[0][0] == k and A[1][1] == k and A[0][1].iszero() and A[1][0].iszero()


def apply(A, v):
    return (A[0][0] * v[0] + A[0][1] * v[1], A[1][0] * v[0] + A[1][1] * v[1])


def hol(steps):
    """steps: list of (x, s, y), applied in order."""
    H = [[C(1), C(0)], [C(0), C(1)]]
    for x, s, y in steps:
        H = mm(transport_matrix(x, s, y), H)
    return H


def P(u, v, ui=0, vi=0):
    return (C(u, ui), C(v, vi))


FAMILIES = {
    "real": [P(1, 0), P(0, 1), P(1, 1), P(2, -3), P(5, 7), P(-4, 9)],
    "complex": [P(1, 0), P(0, 1), P(1, 1, 1, 0), P(2, -3, 0, 1), P(5, 7, -2, 3), P(-4, 9, 1, -1)],
}


def certificate():
    out = {}
    for name, ps in FAMILIES.items():
        a, b, c, d = ps[2], ps[3], ps[4], ps[5]
        s = ps[0]
        dets = all(det(transport_matrix(x, s, y)) == C(1) for x in ps[1:] for y in ps[1:])
        stars = {}
        for k in range(3, 7):
            spokes = (ps[1:] + ps[1:])[:k]
            steps = [(spokes[i], s, spokes[(i + 1) % k]) for i in range(k)]
            stars[str(k)] = is_scalar(hol(steps), C(1))
        H = hol([(a, b, c), (b, c, a), (c, a, b)])
        H2 = mm(H, H)
        Ha = apply(H, a)
        sq = hol([(a, b, c), (b, c, d), (c, d, a), (d, a, b)])
        null = hol([(a, s, a), (a, s, a), (a, s, a)])
        x = br(a, b) * br(c, d) / (br(a, d) * br(b, c))
        trace_formula = tr(sq) == -(x + C(1) / x)
        ha, hb, hc, hd = P(1, 0), P(1, 1), P(0, 1), P(1, -1)
        harm = hol([(ha, hb, hc), (hb, hc, hd), (hc, hd, ha), (hd, ha, hb)])
        out[name] = {
            "transports_det_one": dets,
            "star_flat": stars,
            "triangle_H_sq_minus_I": is_scalar(H2, C(-1)),
            "triangle_trace_zero": tr(H).iszero(),
            "triangle_sends_a_to_line_b": br(Ha, b).iszero(),
            "square_not_flat": not is_scalar(sq, C(1)) and not is_scalar(sq, C(-1)),
            "square_trace": tr(sq).js(),
            "square_is_quarter_turn": tr(sq).iszero(),
            "square_trace_is_minus_x_plus_inverse": trace_formula,
            "harmonic_square_minus_I": is_scalar(harm, C(-1)),
            "null_constant_loop_identity": is_scalar(null, C(1)),
        }
    return out


if __name__ == "__main__":
    cert = certificate()
    CERT.write_text(json.dumps(cert, indent=1) + "\n")
    print(json.dumps(cert, indent=1))
