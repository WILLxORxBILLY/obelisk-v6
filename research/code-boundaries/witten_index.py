"""Ramond-Ramond partition function Z_11 of odd code theories, as an exact q-series.

Run:  python3 research/code-boundaries/witten_index.py

Source: Sammani and Sebbar, arXiv:2612.06187v1.
  R = D3, W = R* = Z^3 u (Z+1/2)^3, W_a = a g/2 + R, g = (1,1,1)          (sec. 2.1)
  Theta_ab = sum_{x in W_a, y in W_b} q^{|x+y|^2/4} qbar^{|x-y|^2/4}        (sec. 2.3)
  Z_rs = |eta|^{-6d} sum_{c in C} (-1)^{s f(c)} prod_i Theta_{(c + r nu)_i} (2.10), (3.3)
  f(c) = q(c)/2, nu = 2w with beta(nu, c) = 2 f(c) on C                     (2.4), (2.6)
Z_11 is the Witten index when it is constant (Table 4 lists 24 for GTVW, 12 for Enriques).

Method. Work in doubled coordinates X = 2x in Z^3, so exponents are integers in units of 1/16.
Each Theta_ab is a two-variable integer series, truncated to exponents <= CUT in each variable
(exact inside that box, since all exponents are >= 0). The numerator for a code is compared
with K * E(q) E(qbar), E = q^{d/8} prod (1 - q^n)^{3d} = eta^{3d}. Z_11 is constant inside the
box exactly when the difference vanishes there.
"""
import csv
import itertools
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent
CUT = 48                      # exponent cutoff in units of 1/16, that is weight 3 on each side


def block_theta():
    """T[a][b]: (CUT+1) x (CUT+1) integer array, coefficient of q^(m/16) qbar^(n/16)."""
    T = [[np.zeros((CUT + 1, CUT + 1), dtype=np.int64) for _ in range(4)] for _ in range(4)]
    rng = range(-8, 9)
    pts = {a: [] for a in range(4)}
    for X in itertools.product(rng, repeat=3):
        # X = 2x. X in a(1,1,1) + 2 D3: X_i = a mod 2 all i, and (X - a g)/2 in D3.
        for a in range(4):
            Y = [X[i] - a for i in range(3)]
            if all(v % 2 == 0 for v in Y) and sum(v // 2 for v in Y) % 2 == 0:
                pts[a].append(X)
    for a, b in itertools.product(range(4), repeat=2):
        for X in pts[a]:
            for Y in pts[b]:
                m = sum((X[i] + Y[i]) ** 2 for i in range(3))
                n = sum((X[i] - Y[i]) ** 2 for i in range(3))
                if m <= CUT and n <= CUT:
                    T[a][b][m, n] += 1
    return T


def mul(A, B):
    """Product of two truncated two-variable series."""
    out = np.zeros_like(A)
    for i, j in zip(*np.nonzero(A)):
        out[i:, j:] += A[i, j] * B[:CUT + 1 - i, :CUT + 1 - j]
    return out


def eta_power(d):
    """eta^{3d} as a series in q^(1/16): q^{d/8} prod (1 - q^n)^{3d}."""
    s = np.zeros(CUT + 1, dtype=np.int64)
    s[0] = 1
    for n in range(1, CUT // 16 + 1):
        for _ in range(3 * d):
            t = s.copy()
            t[16 * n:] -= s[:CUT + 1 - 16 * n]
            s = t
    out = np.zeros(CUT + 1, dtype=np.int64)
    out[2 * d:] = s[:CUT + 1 - 2 * d]
    return out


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
    raise ValueError('no shift')


def z11(code, d, T, cache):
    q = lambda w: sum(w[i] * w[d + i] for i in range(d)) % 4
    nu = ramond_shift(code, d)
    num = np.zeros((CUT + 1, CUT + 1), dtype=np.int64)
    for c in code:
        lab = tuple(sorted(((c[i] + nu[i]) % 4, (c[d + i] + nu[d + i]) % 4) for i in range(d)))
        if lab not in cache:
            P = T[lab[0][0]][lab[0][1]]
            for a, b in lab[1:]:
                P = mul(P, T[a][b])
            cache[lab] = P
        num += (1 if q(c) == 0 else -1) * cache[lab]
    E = eta_power(d)
    EE = np.outer(E, E)
    lead = 2 * d                     # eta^{3d} starts at q^{d/8} = q^{2d/16}
    K = num[lead, lead] // EE[lead, lead]
    constant = np.array_equal(num, K * EE)
    return int(K), constant, num


T = block_theta()
cache = {}
print('d = 2 gate (Table 4: GTVW 24, Enriques 12):')
results = {}
for name, gens in [('GTVW = M2|T', '1111 0022 0202'), ('Enriques = F1|M1', '0011 1302')]:
    K, const, _ = z11(span(parse(gens), 4), 2, T, cache)
    results[name] = (K, const)
    print('  %-20s Z_11 constant: %s   value: %d' % (name, const, K))
assert results['GTVW = M2|T'] == (24, True) and results['Enriques = F1|M1'] == (12, True), 'gate failed'
print('gate passed\n')

print('d = 4, the seven supersymmetric orbits (cutoff: weight %d on each side):' % (CUT // 16))
with (ROOT / 'four_block_orbits.tsv').open() as f:
    rows = [r for r in csv.DictReader(f, delimiter='\t')
            if len(r['left_supports'].split()) == 2 == len(r['right_supports'].split())]
assert len(rows) == 7
for r in rows:
    code = span(parse(r['Z4_generators_of_representative']), 8)
    K, const, num = z11(code, 4, T, cache)
    if const:
        print('  orbit %4s (size %3s)  Z_11 constant: True   Witten index: %d'
              % (r['orbit'], r['orbit_size'], K))
    else:
        lead = 8
        first = [(int(i), int(j), int(num[i, j])) for i, j in zip(*np.nonzero(num)) if num[i, j]][:4]
        print('  orbit %4s (size %3s)  Z_11 constant: False  first terms (m/16, n/16, coeff): %s'
              % (r['orbit'], r['orbit_size'], first))
