"""Exact all-weight algebraic proof of Z_11 constancy for d = 2 (GTVW, Enriques)
and all seven d = 4 supersymmetric odd Z_4 spin-code orbits (including Orbit 475).

Run:  python3 research/code-boundaries/witten_index_exact.py

Removes the (q^3, qbar^3) series-truncation caveat of `witten_index.py` by proving
two exact identities:

1. Single-block D_3* coset decomposition into 1D Jacobi half-period theta constants:
   With A = theta_3(2*tau), B = theta_2(2*tau), C = theta_4(2*tau),
   u_1 = (1/2) theta_2(tau/2), w_1 = sum_{r in Z} (-1)^r q^((4r+1)^2 / 16),
   imposing the two D_3 parity projectors (1 + (-1)^sum x_i)/2 * (1 + (-1)^sum y_i)/2
   factors every 3D block sum T_{a,b}(tau, taubar) = (1/4) sum_{s1,s2 in {+-1}} f_{a,b}^{(s1,s2)}^3
   into six exact cubic polynomials over Q[A, B, C, u_1, w_1, Ab, Bb, Cb, u_1b, w_1b]:
     T_{0,0} = (A^3 Ab^3 + 3 A Ab B^2 Bb^2 + C^3 Cb^3) / 2
     T_{2,2} = (A^3 Ab^3 + 3 A Ab B^2 Bb^2 - C^3 Cb^3) / 2
     T_{0,2} = T_{2,0} = B Bb (3 A^2 Ab^2 + B^2 Bb^2) / 2
     T_{1,1} = T_{3,3} = Ab B (3 A^2 Bb^2 + Ab^2 B^2) / 2
     T_{1,3} = T_{3,1} = A Bb (A^2 Bb^2 + 3 Ab^2 B^2) / 2
     T_{0,1} = T_{0,3} = T_{1,0} = T_{3,0} = 2 (u_1^3 u_1b^3 + w_1^3 w_1b^3)
     T_{1,2} = T_{2,1} = T_{2,3} = T_{3,2} = 2 (u_1^3 u_1b^3 - w_1^3 w_1b^3)

2. Exact polynomial collapse modulo classical Jacobi half-period relations:
     2 u_1^4 = A^3 B + A B^3,   2 w_1^4 = A^3 B - A B^3,
     2 u_1^2 w_1^2 = A B C^2,   C^4 = A^4 - B^4,   eta(tau)^3 = u_1 w_1 C
     (so 2 eta(tau)^6 = A B (A^4 - B^4) and eta(tau)^12 = A^2 B^2 (A^4 - B^4)^2 / 4).
   For non-product Orbit 475 (size 6, c = 12, small N = (4,4)), all u_1, w_1 and C^3 Cb^3
   terms cancel identically across the 256 Ramond-shifted codewords, leaving a perfect square
   over Z[A, B, Ab, Bb]:
     Num_475 = 8 ((T_{0,0} + T_{2,2}) T_{0,2} - 2 T_{1,1} T_{1,3})^2
             = 18 A^2 B^2 (A^4 - B^4)^2 * Ab^2 Bb^2 (Ab^4 - Bb^4)^2
             = 288 eta(tau)^12 etabar(taubar)^12.
   Hence Z_11(tau, taubar) = 288 identically at ALL weights in (q, qbar).
"""
import csv
import itertools
from pathlib import Path

import sympy as sp

ROOT = Path(__file__).resolve().parent

A, B, C, u1, w1 = sp.symbols("A B C u1 w1")
Ab, Bb, Cb, u1b, w1b = sp.symbols("Ab Bb Cb u1b w1b")


def g_sym(val, sgn, bar=False):
    vA, vB, vC, vu, vw = (Ab, Bb, Cb, u1b, w1b) if bar else (A, B, C, u1, w1)
    r = val % 4
    k = (val - r) // 4
    if r == 0:
        return vA if sgn == 1 else (sgn ** abs(k)) * vC
    if r == 2:
        return vB if sgn == 1 else sp.Integer(0)
    if r == 1:
        return vu if sgn == 1 else (sgn ** abs(k)) * vw
    return vu if sgn == 1 else (sgn ** abs(k + 1)) * vw


def f1d_sym(a, b, s1, s2):
    sgn = s1 * s2
    return (g_sym(a + b, sgn, False) * g_sym(a - b, sgn, True)
            + s1 * g_sym(a + b + 2, sgn, False) * g_sym(a - b + 2, sgn, True))


def build_symbolic_blocks():
    T = [[sp.expand(sp.Rational(1, 4) * sum(f1d_sym(a, b, s1, s2) ** 3
                                            for s1 in (1, -1) for s2 in (1, -1)))
          for b in range(4)] for a in range(4)]
    assert T[0][0] == sp.expand(sp.Rational(1, 2) * (A**3 * Ab**3 + 3 * A * Ab * B**2 * Bb**2 + C**3 * Cb**3))
    assert T[2][2] == sp.expand(sp.Rational(1, 2) * (A**3 * Ab**3 + 3 * A * Ab * B**2 * Bb**2 - C**3 * Cb**3))
    assert T[0][2] == sp.expand(sp.Rational(1, 2) * B * Bb * (3 * A**2 * Ab**2 + B**2 * Bb**2))
    assert T[1][1] == sp.expand(sp.Rational(1, 2) * Ab * B * (3 * A**2 * Bb**2 + Ab**2 * B**2))
    assert T[1][3] == sp.expand(sp.Rational(1, 2) * A * Bb * (A**2 * Bb**2 + 3 * Ab**2 * B**2))
    assert T[0][1] == sp.expand(2 * (u1**3 * u1b**3 + w1**3 * w1b**3))
    assert T[1][2] == sp.expand(2 * (u1**3 * u1b**3 - w1**3 * w1b**3))
    return T


JACOBI_RELS = [
    2 * u1**4 - (A**3 * B + A * B**3),
    2 * w1**4 - (A**3 * B - A * B**3),
    2 * u1**2 * w1**2 - A * B * C**2,
    C**4 - (A**4 - B**4),
    2 * u1b**4 - (Ab**3 * Bb + Ab * Bb**3),
    2 * w1b**4 - (Ab**3 * Bb - Ab * Bb**3),
    2 * u1b**2 * w1b**2 - Ab * Bb * Cb**2,
    Cb**4 - (Ab**4 - Bb**4),
]


def span(gens, n):
    words = {(0,) * n}
    for g in gens:
        words = {tuple((x + k * y) % 4 for x, y in zip(w, g)) for w in words for k in range(4)}
    assert len(words) == 4 ** (n // 2)
    return words


def parse(s):
    return [tuple(int(c) for c in w) for w in s.split()]


def ramond_shift(code, d):
    q = lambda w: sum(w[i] * w[d + i] for i in range(d)) % 4
    beta = lambda u, v: sum(u[i] * v[d + i] + u[d + i] * v[i] for i in range(d)) % 4
    for bits in itertools.product((0, 2), repeat=2 * d):
        if all(beta(bits, c) == q(c) for c in code):
            return bits
    raise ValueError("no shift")


def exact_numerator(code, d, T):
    q = lambda w: sum(w[i] * w[d + i] for i in range(d)) % 4
    nu = ramond_shift(code, d)
    cache = {}
    num = sp.Integer(0)
    for c in code:
        lab = tuple(sorted(((c[i] + nu[i]) % 4, (c[d + i] + nu[d + i]) % 4) for i in range(d)))
        if lab not in cache:
            P = sp.Integer(1)
            for a, b in lab:
                P *= T[a][b]
            cache[lab] = sp.expand(P)
        num += (1 if q(c) == 0 else -1) * cache[lab]
    return sp.expand(num)


def main():
    T = build_symbolic_blocks()
    G = sp.groebner(JACOBI_RELS, u1, w1, C, u1b, w1b, Cb, A, B, Ab, Bb, domain="QQ")
    eta6 = G.reduce((u1 * w1 * C) ** 2 * (u1b * w1b * Cb) ** 2)[1]
    eta12 = G.reduce((u1 * w1 * C) ** 4 * (u1b * w1b * Cb) ** 4)[1]

    print("d = 2 exact all-weight algebraic gate (GTVW = 24, Enriques = 12):")
    for name, gens, expected in [("GTVW = M2|T", "1111 0022 0202", 24),
                                 ("Enriques = F1|M1", "0011 1302", 12)]:
        num = exact_numerator(span(parse(gens), 4), 2, T)
        red = G.reduce(num)[1]
        assert sp.simplify(red - expected * eta6) == 0
        print(f"  {name:20s} Num == {expected} * eta^6 * etabar^6  (all weights: EXACT)")
    print("gate passed\n")

    print("d = 4 exact all-weight algebraic proof for the seven supersymmetric orbits:")
    expected_map = {"92": 576, "402": 288, "468": 288, "475": 288, "824": 144, "864": 144, "931": 144}
    with (ROOT / "four_block_orbits.tsv").open() as f:
        rows = [r for r in csv.DictReader(f, delimiter="\t")
                if len(r["left_supports"].split()) == 2 == len(r["right_supports"].split())]
    assert len(rows) == 7
    for r in rows:
        code = span(parse(r["Z4_generators_of_representative"]), 8)
        num = exact_numerator(code, 4, T)
        if r["orbit"] == "475":
            # Orbit 475 collapses directly in Z[A, B, Ab, Bb] without even needing Groebner reduction!
            sq = sp.expand(8 * ((T[0][0] + T[2][2]) * T[0][2] - 2 * T[1][1] * T[1][3]) ** 2)
            assert num == sq, "Orbit 475 perfect-square identity failed"
            assert num == sp.expand(288 * eta12), "Orbit 475 direct polynomial identity failed"
        red = G.reduce(num)[1]
        K = expected_map[r["orbit"]]
        assert sp.simplify(red - K * eta12) == 0
        tag = "  [perfect square over Z[A,B,Ab,Bb], non-product N=(4,4)]" if r["orbit"] == "475" else ""
        print(f"  orbit {r['orbit']:>4s} (size {r['orbit_size']:>3s})  Num == {K} * eta^12 * etabar^12  (all weights: EXACT){tag}")


if __name__ == "__main__":
    main()
