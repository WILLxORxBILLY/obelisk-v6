"""Lemma 8 replay: odd self-dual codes in (Z/4)^(2d), d = 2 and d = 4.

Not kernel-checked. Exact integer arithmetic, no sampling. Needs numpy.
Run:  python3 lemmas/lemma8_replay.py 2      (seconds)
      python3 lemmas/lemma8_replay.py 4      (minutes, about 2 GB of memory)

A word is (a_1..a_d, b_1..b_d) with digits in Z/4, q(a,b) = a.b mod 4,
beta(x,y) = q(x+y) - q(x) - q(y). A code is a subgroup C = C^perp for beta.
It is odd when q is not zero on it. Source of the setting and of the targets:
Sammani and Sebbar, arXiv:2612.06187v1 (Theorems 3.2, 4.1, 4.2, Prop. 6.5, eq. (A.1)).

The enumeration is complete by construction (reduction modulo two):
  U = C mod 2 is a totally singular subspace of F_2^(2d) for Q(a,b) = a.b mod 2,
  {v : 2v in C} = U^perp, and C is fixed by lifts x_i = u_i + 2 v_i of a basis of U
  with v_i in F_2^(2d) / U^perp and beta(x_i, x_j) = 0 mod 4.
The count per rank is checked against n_r * 2^(r(r+1)/2) (all) and
n_r * 2^(r(r-1)/2) (even), n_r = number of totally singular r-spaces.
"""
import itertools
import sys
from collections import Counter

import numpy as np

d = int(sys.argv[1]) if len(sys.argv) > 1 else 2
assert d in (2, 4)
n = 2 * d
SIZE = 4 ** n            # ambient module
ORDER = 2 ** n           # order of a self-dual code
LOW = sum(1 << (2 * j) for j in range(n))   # low bit of every digit


def digits(w):
    return [(w >> (2 * j)) & 3 for j in range(n)]


def encode(ds):
    return sum((x % 4) << (2 * j) for j, x in enumerate(ds))


def word(s):
    return encode([int(c) for c in s])


def show(w):
    return ''.join(map(str, digits(w)))


ALL = np.arange(SIZE, dtype=np.int64)
DIG = np.stack([(ALL >> (2 * j)) & 3 for j in range(n)], axis=1)        # SIZE x n
QF = (DIG[:, :d] * DIG[:, d:]).sum(axis=1) % 4                           # q of every word


def add(x, y):
    """Digit-wise sum modulo 4 (numpy arrays or ints)."""
    lo = (x & LOW) + (y & LOW)                 # 0..2 per digit, no carry across digits
    hi = (x ^ y) & (LOW << 1)
    return (lo ^ hi) & (SIZE - 1)


def q(w):
    ds = digits(w)
    return sum(ds[i] * ds[d + i] for i in range(d)) % 4


def beta(x, y):
    return (q(int(add(x, y))) - q(x) - q(y)) % 4


# ---- binary layer: vectors of F_2^n as integers 0..2^n-1 (bit j = coordinate j) ----
def bq(u):                       # Q(u) = a.b mod 2
    return bin(u & (u >> d) & (2 ** d - 1)).count('1') % 2


def bb(u, v):                    # b(u,v) = a.b' + a'.b mod 2
    m = 2 ** d - 1
    return (bin(u & m & (v >> d)).count('1') + bin((u >> d) & v & m).count('1')) % 2


def lift(u, k=1):                # binary vector -> word with digits k*u_j
    return sum(((u >> j) & 1) * k << (2 * j) for j in range(n))


def singular_spaces():
    """All totally singular subspaces, as (frozenset of vectors, basis)."""
    sing = [u for u in range(1, 2 ** n) if bq(u) == 0]
    level = {frozenset([0]): ()}
    out = [dict(level)]
    for _ in range(d):
        nxt = {}
        for S, basis in level.items():
            for u in sing:
                if u in S or any(bb(u, s) for s in basis):
                    continue
                T = frozenset(S | {s ^ u for s in S})
                if T not in nxt:
                    nxt[T] = basis + (u,)
        level = nxt
        out.append(dict(level))
    return out


def all_codes():
    """Every self-dual code once: list of (rank, sorted element array)."""
    codes = []
    spaces = singular_spaces()
    for r, level in enumerate(spaces):
        for S, basis in level.items():
            perp = [v for v in range(2 ** n) if all(bb(v, u) == 0 for u in basis)]
            assert len(perp) == 2 ** (n - r)
            section = {}
            for v in range(2 ** n):
                section.setdefault(tuple(bb(v, u) for u in basis), v)
            assert len(section) == 2 ** r
            torsion = np.array(sorted(lift(v, 2) for v in perp), dtype=np.int64)
            reps = list(section.values())
            xs = []

            def rec(i):
                if i == r:
                    arr = torsion
                    for x in xs:
                        arr = np.concatenate([arr, add(arr, x)])
                    codes.append((r, np.sort(arr).astype(np.uint16)))
                    return
                for v in reps:
                    x = int(add(lift(basis[i]), lift(v, 2)))
                    if all(beta(x, y) == 0 for y in xs):
                        xs.append(x)
                        rec(i + 1)
                        xs.pop()
            rec(0)
    return codes, [len(level) for level in spaces]


codes, nr = all_codes()
ranks_all = np.array([r for r, _ in codes])
E = np.stack([c for _, c in codes])                            # N_all x ORDER, rows sorted
del codes
assert E.shape[1] == ORDER and len({row.tobytes() for row in E}) == len(E)
odd_all = (QF[E] != 0).any(axis=1)
for r in range(d + 1):
    tot = int((ranks_all == r).sum())
    ev = int(((ranks_all == r) & ~odd_all).sum())
    assert tot == nr[r] * 2 ** (r * (r + 1) // 2) and ev == nr[r] * 2 ** (r * (r - 1) // 2)
print('singular r-spaces n_r:', nr)
print('self-dual, even, odd:', len(E), int((~odd_all).sum()), int(odd_all.sum()))

if d == 2:                                   # direct check: every code is self-orthogonal
    for row in E:
        assert all(beta(int(x), int(y)) == 0 for x in row for y in row)

# ---- odd codes, orbits under the block-monomial group G_d ----
C = E[odd_all]
rank = ranks_all[odd_all]
N = len(C)
index = {row.tobytes(): i for i, row in enumerate(C)}


def perm_table(f):
    return np.array([encode(f(ds)) for ds in DIG.tolist()], dtype=np.uint16)


def neg1(ds):
    t = list(ds); t[0] = -ds[0]; t[d] = -ds[d]; return t


def swap1(ds):
    t = list(ds); t[0], t[d] = ds[d], ds[0]; return t


def transpose(k):
    def f(ds):
        t = list(ds)
        t[k], t[k + 1] = ds[k + 1], ds[k]
        t[d + k], t[d + k + 1] = ds[d + k + 1], ds[d + k]
        return t
    return f


GENS = [perm_table(neg1), perm_table(swap1)] + [perm_table(transpose(k)) for k in range(d - 1)]
for g in GENS:                                  # each generator preserves q
    assert (QF[g.astype(np.int64)] == QF).all()

parent = np.arange(N)


def find(i):
    while parent[i] != i:
        parent[i] = parent[parent[i]]
        i = parent[i]
    return i


images = []
for g in GENS:
    img = np.sort(g[C], axis=1)
    to = np.array([index[row.tobytes()] for row in img])
    images.append(to)
    for i in range(N):
        a, b = find(i), find(int(to[i]))
        if a != b:
            parent[max(a, b)] = min(a, b)
root = np.array([find(i) for i in range(N)])
roots = sorted(set(root.tolist()))
orbit_of = np.searchsorted(np.array(roots), root)              # 0-based orbit id per code
orbit_size = np.bincount(orbit_of)
rep = np.array(roots)                                          # representative = first code
norb = len(roots)
group_order = 2 ** d * 2 ** d * [1, 1, 2, 6, 24][d]
assert all(group_order % s == 0 for s in orbit_size)
print('odd codes:', N, 'orbits:', norb, 'group order:', group_order)
for r in range(1, d + 1):
    sel = rank[rep] == r
    print('  rank', r, 'orbits', int(sel.sum()), 'codes', int(orbit_size[sel].sum()))


# ---- chiral supports (Theorem 4.1): left (a,a), right (a,-a), a = e_i + v e_j, v odd ----
def supports(row):
    members = set(row.tolist())
    out = []
    for sign in (1, -1):
        edges = []
        for i in range(d):
            for j in range(i + 1, d):
                hit = False
                for v in (1, 3):
                    a = [0] * d
                    a[i], a[j] = 1, v
                    hit |= encode(a + [sign * x for x in a]) in members
                if hit:
                    edges.append((i + 1, j + 1))
        used = [x for e in edges for x in e]
        assert len(used) == len(set(used))                     # supports are disjoint
        out.append(tuple(edges))
    return out


sup = [supports(C[i]) for i in rep]
full = np.array([2 * len(l) == d and 2 * len(r_) == d for l, r_ in sup])
print('edge counts (left,right) over orbits:',
      sorted(Counter((len(l), len(r_)) for l, r_ in sup).items()))
print('orbits with a perfect matching on both sides:', int(full.sum()),
      'codes:', int(orbit_size[full].sum()))
for o in np.flatnonzero(full):
    print('  orbit', o + 1, 'rank', int(rank[rep[o]]), 'size', int(orbit_size[o]),
          'left', sup[o][0], 'right', sup[o][1])
one_side = sum((2 * len(l) == d) != (2 * len(r_) == d) for l, r_ in sup)
print('orbits with a perfect matching on one side only:', one_side)

# ---- Ramond shadows: nu = 2w, beta(nu, c) = q(c) on C; state C + nu, sign (-1)^(q(c)/2) ----
BB = np.array([[bb(u, v) for v in range(2 ** n)] for u in range(2 ** n)], dtype=np.uint8)
RES = np.zeros(SIZE, dtype=np.int64)
for j in range(n):
    RES |= (DIG[:, j] & 1) << j
SH = np.empty_like(C)
SG = np.empty(C.shape, dtype=np.int8)
for i in range(N):
    row = C[i].astype(np.int64)
    res, first = np.unique(RES[row], return_index=True)
    ok = (BB[:, res] == (QF[row[first]] // 2)).all(axis=1)     # w with b(w, c mod 2) = q(c)/2
    w = int(np.argmax(ok))
    assert ok[w]
    SH[i] = add(row, lift(w, 2))
    SG[i] = 1 - QF[row]                                        # +1 if q = 0, -1 if q = 2


def against(i):
    """NS overlap and signed R overlap of code i with every odd code."""
    t = np.zeros(SIZE, dtype=np.int8)
    t[C[i]] = 1
    ns = np.zeros(N, dtype=np.int32)
    rr = np.zeros(N, dtype=np.int32)
    s = np.zeros(SIZE, dtype=np.int8)
    s[SH[i]] = SG[i]
    step = 1 << 15
    for k in range(0, N, step):
        ns[k:k + step] = t[C[k:k + step]].sum(axis=1, dtype=np.int32)
        rr[k:k + step] = (np.take(s, SH[k:k + step]) * SG[k:k + step]).sum(axis=1, dtype=np.int32)
    return ns, rr


LOG = {2 ** k: k for k in range(n + 1)}
total = np.zeros(n + 1, dtype=object)
negative = np.zeros(n + 1, dtype=object)
susy = np.zeros(n + 1, dtype=object)
profile = {}                                   # (i, j) -> histogram of log2 |I| over orbit j
def scan(o):
    ns, rr = against(int(rep[o]))
    return o, ns, rr


if d == 4:
    import multiprocessing as mp
    pool = mp.get_context('fork').Pool(4)
    results = pool.imap(scan, range(norb), chunksize=4)
else:
    results = map(scan, range(norb))
for o, ns, rr in results:
    assert (np.abs(rr) == ns).all()            # R dimension = NS dimension, R trace = +-dim
    ex = np.array([LOG[int(m)] for m in ns])
    assert ((rr < 0) == ((rank[rep[o]] + rank + ex) % 2 == 1)).all()     # the sign rule
    assert ns[rep[o]] == ORDER and (ns == ORDER).sum() == 1
    for k in range(n + 1):
        sel = ex == k
        total[k] += int(orbit_size[o]) * int(sel.sum())
        negative[k] += int(orbit_size[o]) * int((sel & (rr < 0)).sum())
        if full[o]:
            susy[k] += int(orbit_size[o]) * int((sel & full[orbit_of]).sum())
    if full[o] or d == 2:
        h = np.zeros((norb, n + 1), dtype=np.int64)
        np.add.at(h, (orbit_of, ex), 1)
        hn = np.zeros((norb, n + 1), dtype=np.int64)
        np.add.at(hn, (orbit_of[rr < 0], ex[rr < 0]), 1)
        profile[o] = (h, hn)
assert sum(total) == N * N and total[n] == N
print('ordered pairs by |C n D| = 1,2,4,...:', [int(x) for x in total])
print('  of which R supertrace negative:    ', [int(x) for x in negative], 'sum', int(sum(negative)))
print('  both codes supersymmetric:         ', [int(x) for x in susy], 'sum', int(sum(susy)))

if d == 2:
    def span(words):
        arr = np.array([0], dtype=np.int64)
        for s in words:
            g = word(s)
            arr = np.unique(np.concatenate([arr] + [add(arr, k) for k in
                                                     (g, int(add(g, g)), int(add(g, add(g, g))))]))
        return arr

    table3 = ['0001 2010', '0011 2201', '0011 1302', '0211 1302', '0210 2011', '0201 2010',
              '2010 0002 0200', '0211 0002 2200', '1111 0022 0202']
    names = ['F0|M0', 'F0|M1', 'F1|M1', 'F1|M2', 'F2|M0', 'F2|M1', 'M0|T', 'M1|T', 'M2|T']
    sizes = [8, 4, 8, 4, 8, 4, 4, 4, 1]
    seen = set()
    where = {}
    for name, gens, size in zip(names, table3, sizes):
        i = index[span(gens.split()).astype(np.uint16).tobytes()]
        o = int(orbit_of[i])
        assert orbit_size[o] == size and o not in seen
        seen.add(o)
        where[name] = (i, o)
    assert len(seen) == 9 == norb
    print('Theorem 3.2, Table 3: nine published representatives, nine distinct orbits, sizes match.')
    gi, go = where['M2|T']
    ei, eo = where['F1|M1']
    assert full[go] and full[eo] and full.sum() == 2
    print('GTVW = M2|T: orbit size', int(orbit_size[go]), ' Enriques = F1|M1: orbit size',
          int(orbit_size[eo]))
    for a, b, label in [(go, go, 'GTVW -> GTVW'), (go, eo, 'GTVW -> Enriques'),
                        (eo, go, 'Enriques -> GTVW'), (eo, eo, 'Enriques -> Enriques')]:
        h, hn = profile[a]
        print('  %-22s' % label, {2 ** k: (int(h[b, k]), 'negative R: %d' % int(hn[b, k]))
                                  for k in range(n + 1) if h[b, k]})
    inter = sorted(set(C[gi].tolist()) & set(C[ei].tolist()))
    assert inter == sorted(span(['1313', '0022']).tolist())
    print('  I = <1313, 0022>:', [show(w) for w in inter],
          'q values', Counter(int(QF[w]) for w in inter))
    x, z = word('0011'), word('0202')
    assert x in C[ei] and x not in C[gi] and z in C[gi] and z not in C[ei]
    assert beta(x, z) == 2
    assert sorted(w for w in C[gi].tolist() if beta(x, w) == 0) == inter
    assert sorted(w for w in C[ei].tolist() if beta(z, w) == 0) == inter
    print('  x = 0011 in Enriques, z = 0202 in GTVW, beta(x,z) = 2: the two labels anticommute.')

if d == 4:
    # Proposition 6.5: B4 columns; rows are (e_j, B e_j)
    B = [[0, 1, 1, -1], [-1, 2, -1, 1], [-1, 1, 0, 1], [1, -1, -1, 2]]
    arr = np.array([0], dtype=np.int64)
    for j in range(4):
        g = encode([int(i == j) for i in range(4)] + [B[i][j] for i in range(4)])
        arr = np.unique(np.concatenate([arr] + [add(arr, k) for k in
                                                 (g, int(add(g, g)), int(add(g, add(g, g))))]))
    b4 = index[arr.astype(np.uint16).tobytes()]
    print('Proposition 6.5: B4 code supports', supports(C[b4]), 'orbit', int(orbit_of[b4]) + 1,
          'size', int(orbit_size[orbit_of[b4]]))
    assert supports(C[b4]) == [((1, 2), (3, 4)), ((1, 4), (2, 3))]
    fo = np.flatnonzero(full)
    pb = int(orbit_of[b4])
    hb = {int(o): tuple(profile[int(o)][0][pb].tolist()) for o in fo}
    print('B4 probe: distinct histograms among the supersymmetric orbits:', len(set(hb.values())))
    tied = [(a + 1, b + 1) for a, b in itertools.combinations(hb, 2) if hb[a] == hb[b]]
    print('  tied pairs:', tied)
    # which single probe orbits separate all supersymmetric orbits?
    good = [j for j in range(norb)
            if len({tuple(profile[int(o)][0][j].tolist()) for o in fo}) == len(fo)]
    print('probe orbits that separate all supersymmetric orbits:', len(good),
          'first:', [j + 1 for j in good[:8]])
    # the fixed witness from the earlier run: generators 00000100 00100000 00010000 20001000
    arr = np.array([0], dtype=np.int64)
    for s in ['00000100', '00100000', '00010000', '20001000']:
        g = word(s)
        arr = np.unique(np.concatenate([arr] + [add(arr, k) for k in
                                                 (g, int(add(g, g)), int(add(g, add(g, g))))]))
    wi = index[arr.astype(np.uint16).tobytes()]
    wo = int(orbit_of[wi])
    print('witness code: orbit', wo + 1, 'rank', int(rank[wi]), 'size', int(orbit_size[wo]),
          'separates all:', wo in good)
    for o in fo:
        print('  supersymmetric orbit', int(o) + 1, 'vs witness orbit:',
              {2 ** k: int(c) for k, c in enumerate(profile[int(o)][0][wo]) if c})
    with open(__file__.replace('lemma8_replay.py', 'lemma8_four_block_orbits.tsv'), 'w') as f:
        f.write('orbit\tresidue_rank\torbit_size\tZ4_generators_of_representative\t'
                'left_supports\tright_supports\n')
        for o in range(norb):
            row = C[rep[o]].astype(np.int64)
            gens = []                                   # greedy generating set
            have = np.array([0], dtype=np.int64)
            for w in sorted(row.tolist(), key=lambda w: (0 if any(x & 1 for x in digits(w)) else 1, w)):
                if w not in set(have.tolist()):
                    gens.append(w)
                    have = np.unique(np.concatenate(
                        [have] + [add(have, k) for k in
                                  (w, int(add(w, w)), int(add(w, add(w, w))))]))
            assert len(have) == ORDER
            fmt = lambda e: ' '.join('%d-%d' % p for p in e)
            f.write('%d\t%d\t%d\t%s\t%s\t%s\n' % (o + 1, rank[rep[o]], orbit_size[o],
                    ' '.join(show(w) for w in gens), fmt(sup[o][0]), fmt(sup[o][1])))
    print('wrote lemma8_four_block_orbits.tsv')
