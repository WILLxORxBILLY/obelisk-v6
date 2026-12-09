"""Explicit small N=4 closure check, built from lattice vertex operators.

Run:  python3 research/code-boundaries/n4_closure.py

Source: Sammani and Sebbar, arXiv:2612.06187v1, section 4.
* Holomorphic momenta come from code words (a; a); right-moving ones from (a; -a).
  For such a word, n = 2x with x in W_a, and p = n / sqrt2.
  Weight 3/2 with support on two odd blocks gives n in {+-1}^6; weight one gives n = +-2e_i
  (only from the word (2e_j; 2e_j)).
* Cocycle (4.3): eps(n, m) = (-1)^(m_6 sum_{k<=5} (n_k - n_6)/2), on the six coordinates of
  one matched pair. Its commutator must be (-1)^(p.q + |p|^2 |q|^2), as eq. (2.12) requires.
* Supercurrent (4.4): G = 1/(2 sqrt2) sum_{n in P-} (-1)^Q(x) V_n, x = (1 - n)/2,
  Q = pentagon 1-2-4-3-5-1, P- = {prod n = -1}.

Method. A floating-point OPE engine for lattice vertex operators (double precision with
`R2 = math.sqrt(2)` and residual tolerance `TOL = 1e-9`), truncated to pole order 3:
  V_p(z) V_q(w) = eps(p,q) (z-w)^{p.q} [1 + (z-w) p.a + (z-w)^2/2 ((p.a)^2 + p.da) + ...] V_{p+q}(w),
with a_i = i dX_i and T = 1/2 sum :a_i a_i:.
For each matched pair and each coordinate k that carries su(2)_1
(J3 = a_k / sqrt2, J+- = V_{+-2e_k}):
  G+ = terms of (4.4) with n_k = +1, G- = terms with n_k = -1,
  G^- hat = J-_0 G+,  G^+ hat = J+_0 G-.
Small N=4 at c = 6 needs every OPE among these four fields to close:
  pole 3 is a constant; pole 2 lies in span{J3, J+, J-};
  pole 1 = (1/2) d(pole 2) + (pole 3 / 2) T, with no other weight-two field (c = 6).
Two different pairs have p.q = 0, so their fields have no singular OPE. Their fermions
anticommute (the commutator sign is (-1)^(0 + 9) = -1). The diagonal of two small N=4 algebras
at c = 6 is then a small N=4 algebra at c = 12 (su(2)_2).

Gate: at d = 2, (4.4) must give N=1 at c = 6 for GTVW and for Enriques, and GTVW must pass
the N=4 closure (it is a K3 model with small N=(4,4)). Negative control: a sign flip in (4.4)
must break N=1.
"""
import csv
import itertools
import math
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent
R2 = math.sqrt(2)
TOL = 1e-9


def span(gens, n):
    words = {(0,) * n}
    for g in gens:
        words = {tuple((x + k * y) % 4 for x, y in zip(w, g)) for w in words for k in range(4)}
    assert len(words) == 4 ** (n // 2)
    return words


def parse(s):
    return [tuple(int(c) for c in w) for w in s.split()]


# ---------- lattice data of one matched pair ----------

def block_label(n3):
    """Z4 label a of a block with n = 2x in {+-1}^3: a = 1 if prod = +1, a = 3 if prod = -1."""
    return 1 if n3[0] * n3[1] * n3[2] == 1 else 3


def pair_momenta(code, d, j, k, side):
    """Weight-3/2 chiral momenta n in {+-1}^6 on blocks (j, k); side +1 left (a; a), -1 right (a; -a)."""
    out = []
    for n in itertools.product((1, -1), repeat=6):
        a = [0] * d
        a[j], a[k] = block_label(n[:3]), block_label(n[3:])
        if tuple(a + [side * x % 4 for x in a]) in code:
            out.append(n)
    return out


def root_coords(code, d, j, k, side):
    """Pair coordinates i (0..5) with n = +-2e_i present: blocks with the word (2e_b; 2e_b)."""
    out = []
    for slot, b in ((0, j), (1, k)):
        w = [0] * (2 * d)
        w[b] = 2
        w[d + b] = side * 2 % 4
        if tuple(w) in code:
            out += [3 * slot + i for i in range(3)]
    return out


# ---------- cocycle (4.3) and OPE engine ----------

def eps(n, m):
    e = m[5] * sum((n[i] - n[5]) // 2 for i in range(5))
    return -1 if e % 2 else 1


def dot2(n, m):
    """p.q with p = n / sqrt2, q = m / sqrt2 (an integer here)."""
    s = sum(x * y for x, y in zip(n, m))
    assert s % 2 == 0
    return s // 2


def add(st, key, c):
    st[key] += c


def ope(A, B):
    """Singular OPE of A = {n: c}, B = {m: c}. Returns {pole order: state}."""
    poles = {o: defaultdict(float) for o in (1, 2, 3)}
    for n, c in A.items():
        p = [x / R2 for x in n]
        for m, e in B.items():
            h = dot2(n, m)
            if h >= 0:
                continue
            assert h >= -3
            coef = eps(n, m) * c * e
            s = tuple(x + y for x, y in zip(n, m))
            zero = not any(s)
            add(poles[-h], ('1',) if zero else ('V', s), coef)            # (z-w)^h V_s
            if -h - 1 >= 1:                                                 # (z-w)^(h+1) :p.a V_s:
                for i in range(6):
                    if p[i]:
                        add(poles[-h - 1], ('a', i) if zero else ('aV', i, s), coef * p[i])
            if -h - 2 >= 1:                                                 # (z-w)^(h+2) 1/2((p.a)^2 + p.da)
                assert zero
                for i in range(6):
                    for jj in range(i, 6):
                        w = p[i] * p[jj] * (1 if i == jj else 2)
                        if w:
                            add(poles[-h - 2], ('aa', i, jj), coef * w / 2)
                    if p[i]:
                        add(poles[-h - 2], ('da', i), coef * p[i] / 2)
    return {o: {key: v for key, v in st.items() if abs(v) > TOL} for o, st in poles.items()}


def zero_mode(r, B):
    """(J_r)_0 B for J_r = V_r (weight one): the simple pole of V_r(z) B(w)."""
    out = defaultdict(float)
    for m, c in B.items():
        if dot2(r, m) == -1:
            out[tuple(x + y for x, y in zip(r, m))] += eps(r, m) * c
    return {key: v for key, v in out.items() if abs(v) > TOL}


def deriv(state):
    """d/dz of a weight-one state (a_i or V_r)."""
    out = defaultdict(float)
    for key, c in state.items():
        if key[0] == 'a':
            out[('da', key[1])] += c
        elif key[0] == 'V':
            r = key[1]
            for i in range(6):
                if r[i]:
                    out[('aV', i, r)] += c * r[i] / R2
        else:
            raise ValueError(key)
    return out


def T_state():
    return {('aa', i, i): 0.5 for i in range(6)}


def residual(state, allowed):
    """Least-squares residual of state against span(allowed); returns (residual norm, coefficients)."""
    keys = sorted(set(state) | {k for v in allowed for k in v}, key=str)
    if not allowed:
        return math.sqrt(sum(v * v for v in state.values())), []
    import numpy as np
    M = np.array([[v.get(k, 0.0) for v in allowed] for k in keys])
    y = np.array([state.get(k, 0.0) for k in keys])
    x, *_ = np.linalg.lstsq(M, y, rcond=None)
    return float(np.linalg.norm(M @ x - y)), x


def sub(a, b, s=1.0):
    out = defaultdict(float, a)
    for k, v in b.items():
        out[k] -= s * v
    return {k: v for k, v in out.items() if abs(v) > TOL}


# ---------- supercurrent (4.4) ----------

def Q(x):
    return x[0] * x[1] + x[1] * x[3] + x[3] * x[2] + x[2] * x[4] + x[4] * x[0]


def paper_G(momenta, flip=None):
    G = {}
    for n in momenta:
        if n[0] * n[1] * n[2] * n[3] * n[4] * n[5] != -1:
            continue
        x = [(1 - v) // 2 for v in n]
        G[n] = (-1) ** Q(x) / (2 * R2)
    if flip is not None:
        G[flip] = -G[flip]
    return G


def is_N1(G, c=6.0):
    """G G ~ (2c/3)/(z-w)^3 + 2T/(z-w), nothing else."""
    P = ope(G, G)
    ok = abs(P[3].get(('1',), 0) - 2 * c / 3) < TOL and len(P[3]) == 1
    ok &= not P[2]
    ok &= residual(sub(P[1], T_state(), 2.0), [])[0] < TOL
    return ok


def n4_closure(G, k, tamper=False):
    """Small N=4 (c = 6) closure with R-symmetry su(2)_1 on coordinate k. Returns (ok, detail)."""
    rp = tuple(2 if i == k else 0 for i in range(6))
    rm = tuple(-x for x in rp)
    # J- normalised so that J+ J- ~ 1/(z-w)^2 + 2 J3/(z-w)
    sm = eps(rp, rm)
    Gp = {n: c for n, c in G.items() if n[k] == 1}
    Gm = {n: c for n, c in G.items() if n[k] == -1}
    Ghm = {n: sm * c for n, c in zero_mode(rm, Gp).items()}
    Ghp = zero_mode(rp, Gm)
    if tamper:                                   # negative control: one wrong sign in G^- hat
        n0 = next(iter(Ghm))
        Ghm[n0] = -Ghm[n0]
    fields = {'G+': Gp, 'G-': Gm, 'Gh-': Ghm, 'Gh+': Ghp}
    # su(2) action closes: J+_0 Gh- = G+, J-_0 Gh+ = G-, J+_0 G+ = 0, J-_0 G- = 0
    chk = [residual(sub(zero_mode(rp, Ghm), Gp), [])[0] < TOL,
           residual(sub({n: sm * c for n, c in zero_mode(rm, Ghp).items()}, Gm), [])[0] < TOL,
           not zero_mode(rp, Gp), not zero_mode(rm, Gm)]
    J = [{('a', k): 1 / R2}, {('V', rp): 1.0}, {('V', rm): float(sm)}]
    gram, bad = {}, []
    for (na, A), (nb, B) in itertools.product(fields.items(), repeat=2):
        P = ope(A, B)
        p3 = P[3].get(('1',), 0.0)
        gram[na, nb] = p3
        r2, x = residual(P[2], J)
        expect1 = defaultdict(float)
        for coef, Jf in zip(x, J):
            for key, v in deriv(Jf).items():
                expect1[key] += 0.5 * coef * v
        for key, v in T_state().items():
            expect1[key] += 0.5 * p3 * 2 / 2 * v      # T coefficient = (3/c) * pole3 = pole3 / 2
        r1 = residual(sub(P[1], expect1), [])[0]
        if len(P[3]) > (1 if p3 else 0) or r2 > TOL or r1 > TOL:
            bad.append((na, nb, round(r2, 6), round(r1, 6)))
    return all(chk) and not bad, {'su2_action': chk, 'gram': gram, 'bad': bad,
                                  'sizes': {k_: len(v) for k_, v in fields.items()}}


def check_cocycle(vectors):
    for n in vectors:
        for m in vectors:
            h = dot2(n, m)
            w = (sum(x * x for x in n) // 2) * (sum(x * x for x in m) // 2)
            if eps(n, m) * eps(m, n) != (-1) ** ((h + w) % 2):
                return False
    return True


def analyse_pair(code, d, j, k, side, label):
    mom = pair_momenta(code, d, j, k, side)
    roots = root_coords(code, d, j, k, side)
    Pm = [n for n in mom if math.prod(n) == -1]
    Pp = [n for n in mom if math.prod(n) == 1]
    vecs = mom + [tuple(s * 2 if i == c else 0 for i in range(6)) for c in roots for s in (1, -1)]
    coc = check_cocycle(vecs)
    line = '  %-34s |P-| = %2d  |P+| = %2d  su(2)_1 coords %-14s cocycle (2.12): %s' % (
        label, len(Pm), len(Pp), roots or '-', coc)
    assert coc
    if len(Pm) != 32:
        print(line + '   (4.4) needs all of P-: not applicable')
        return None
    G = paper_G(mom)
    n1 = is_N1(G)
    good = [c for c in roots if n4_closure(G, c)[0]]
    print(line + '\n      (4.4) gives N=1, c=6: %s   small N=4 closes for k in %s of %s' % (n1, good, roots))
    return n1, good, roots, G


print('d = 2 gate:')
GT = span(parse('1111 0022 0202'), 4)
EN = span(parse('0011 1302'), 4)
res = {}
for name, code in (('GTVW', GT), ('Enriques', EN)):
    for side, sn in ((1, 'left'), (-1, 'right')):
        res[name, sn] = analyse_pair(code, 2, 0, 1, side, '%s %s pair 1-2' % (name, sn))
assert all(r[0] for r in res.values()), 'gate failed: (4.4) is not N=1'
assert all(res['GTVW', s][1] == res['GTVW', s][2] and len(res['GTVW', s][2]) == 6
           for s in ('left', 'right')), 'gate failed: GTVW does not close'
assert all(not res['Enriques', s][2] for s in ('left', 'right'))
G = res['GTVW', 'left'][3]
flip = next(iter(G))
assert not is_N1(paper_G(list(G), flip=flip)), 'negative control failed'
ok, det = n4_closure(G, 0)
print('  GTVW left, k = 1: field sizes %s, su(2) action %s' % (det['sizes'], det['su2_action']))
print('  pole-3 Gram matrix:', {k_: round(v, 3) for k_, v in det['gram'].items() if abs(v) > TOL})
print('  negative control (one sign of (4.4) flipped): N=1 fails, as required')
assert not n4_closure(G, 0, tamper=True)[0], 'negative control failed'
print('  negative control (one sign of G^- hat flipped): N=4 closure fails, as required')
print('gate passed\n')

print('d = 4, the seven orbits with a perfect matching on both sides:')
with (ROOT / 'four_block_orbits.tsv').open() as f:
    rows = [r for r in csv.DictReader(f, delimiter='\t')
            if len(r['left_supports'].split()) == 2 == len(r['right_supports'].split())]
assert len(rows) == 7
summary = []
for r in rows:
    code = span(parse(r['Z4_generators_of_representative']), 8)
    print('orbit %s:' % r['orbit'])
    verdict = []
    for side, col in ((1, 'left_supports'), (-1, 'right_supports')):
        side_ok = True
        for pr in r[col].split():
            j, k = (int(t) - 1 for t in pr.split('-'))
            out = analyse_pair(code, 4, j, k, side, '%s pair %s' % ('left' if side == 1 else 'right', pr))
            side_ok &= bool(out and out[0] and out[1])
        verdict.append(side_ok)
    summary.append((r['orbit'], verdict))
print('\nsmall N=4 closes on every matched pair (left, right):')
for o, v in summary:
    print('  orbit %4s: left %-5s right %-5s -> %s' % (o, v[0], v[1], 'N=(4,4), c=12' if all(v) else 'no'))
