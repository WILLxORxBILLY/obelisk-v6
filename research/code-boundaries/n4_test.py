"""Small N=4 test for the supersymmetric odd codes (two and four blocks).

Run:  python3 research/code-boundaries/n4_test.py

Source: Sammani and Sebbar, arXiv:2612.06187v1.
* Weight-one chiral momenta exist only from a word (2e_j; 2e_j) in the code
  (proof of Proposition 6.5). Such a word puts su(2)_1 on each of the three
  coordinates of block j (Proposition 4.3, "Currents"). Else block j has only u(1)^3.
* Theorem 4.2's N=2 structure on a side: J = sum over its matched pairs of
  i sqrt2 d(phi_k), one coordinate k chosen in each pair (section 4.5, proof of 4.2).

Test. J/2 is the Cartan of an su(2)_{d/2} R-symmetry (diagonal of one su(2)_1 per
pair) for some choice of k exactly when every matched pair contains a block with
(2e_j; 2e_j). Gate: at d = 2 the test must accept GTVW (M2|T) and reject Enriques
(F1|M1), as the paper states (Prop. 4.3; section 5, item (i)).
"""
import csv
import itertools
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def span(gens, n):
    words = {(0,) * n}
    for g in gens:
        words = {tuple((x + k * y) % 4 for x, y in zip(w, g)) for w in words for k in range(4)}
    assert len(words) == 4 ** (n // 2)
    return words


def parse(gens):
    return [tuple(int(c) for c in s) for s in gens.split()]


def current_blocks(code, d):
    """Blocks j with the word (2e_j; 2e_j)."""
    out = []
    for j in range(d):
        w = [0] * (2 * d)
        w[j] = w[d + j] = 2
        if tuple(w) in code:
            out.append(j + 1)
    return out


def supports(code, d):
    res = []
    for sign in (1, -1):
        edges = set()
        for i, j in itertools.combinations(range(d), 2):
            for v in (1, 3):
                a = [0] * d
                a[i], a[j] = 1, v
                if tuple(a + [sign * x % 4 for x in a]) in code:
                    edges.add((i + 1, j + 1))
        res.append(sorted(edges))
    return res


def verdict(pairs, blocks):
    return all(p[0] in blocks or p[1] in blocks for p in pairs)


def report(name, code, d):
    left, right = supports(code, d)
    assert 2 * len(left) == d and 2 * len(right) == d
    b = current_blocks(code, d)
    vl, vr = verdict(left, b), verdict(right, b)
    print('%-28s su(2)_1^3 on blocks %-10s left %-14s %s   right %-14s %s'
          % (name, b or '-', left, 'N=4' if vl else 'no', right, 'N=4' if vr else 'no'))
    return b, vl, vr


print('d = 2 gate (Table 3 representatives):')
_, gl, gr = report('GTVW = M2|T', span(parse('1111 0022 0202'), 4), 2)
_, el, er = report('Enriques = F1|M1', span(parse('0011 1302'), 4), 2)
assert gl and gr and not el and not er, 'gate failed: test disagrees with the paper at d = 2'
print('gate passed\n')

print('d = 4, the seven orbits with a perfect matching on both sides:')
with (ROOT / 'four_block_orbits.tsv').open() as f:
    rows = list(csv.DictReader(f, delimiter='\t'))
full = [r for r in rows if len(r['left_supports'].split()) == 2 == len(r['right_supports'].split())]
assert len(full) == 7 and sum(int(r['orbit_size']) for r in full) == 729
both = 0
for r in full:
    code = span(parse(r['Z4_generators_of_representative']), 8)
    name = 'orbit %s (rank %s, size %s)' % (r['orbit'], r['residue_rank'], r['orbit_size'])
    _, vl, vr = report(name, code, 4)
    both += int(vl and vr)
print('\norbits whose N=(2,2) extends to small N=(4,4):', both, 'of 7')

# B4 of Proposition 6.5: the paper says its weight-one algebra is abelian on both sides.
B = [[0, 1, 1, -1], [-1, 2, -1, 1], [-1, 1, 0, 1], [1, -1, -1, 2]]
b4 = span([tuple([int(i == j) for i in range(4)] + [B[i][j] % 4 for i in range(4)])
           for j in range(4)], 8)
assert current_blocks(b4, 4) == [], 'Proposition 6.5 check failed'
print('Proposition 6.5 check: B4 has no (2e_j; 2e_j), weight-one algebra abelian, as stated.')

# Which of the seven are products of two-block theories? (Products have equal
# left and right matchings, so orbits 475 and 931 cannot be products.)
G2, E2 = span(parse('1111 0022 0202'), 4), span(parse('0011 1302'), 4)
ACTS = [(p, sw, sg) for p in itertools.permutations(range(4))
        for sw in itertools.product((0, 1), repeat=4) for sg in itertools.product((1, 3), repeat=4)]


def act(w, a):
    perm, sw, sg = a
    out = [0] * 8
    for i in range(4):
        x, y = (w[4 + i], w[i]) if sw[i] else (w[i], w[4 + i])
        out[perm[i]], out[4 + perm[i]] = x * sg[i] % 4, y * sg[i] % 4
    return tuple(out)


reps = {r['orbit']: frozenset(span(parse(r['Z4_generators_of_representative']), 8)) for r in full}
print()
for name, X, Y in [('GTVW x GTVW', G2, G2), ('GTVW x Enriques', G2, E2), ('Enriques x Enriques', E2, E2)]:
    prod = {x[:2] + y[:2] + x[2:] + y[2:] for x in X for y in Y}
    orb = {frozenset(act(w, a) for w in prod) for a in ACTS}
    print('%-20s orbit size %3d  is catalogue orbit %s'
          % (name, len(orb), [o for o, R in reps.items() if R in orb]))
