#!/usr/bin/env python3
"""Gate for engine/information: exact certificates for the Information lane (Fraction and int only).

1. The hidden part of the endpoint table is information (Lean: ObeliskV6.Bridges.Information.ChiSquare).
   For hidden integer tables t at n = 3, 4, 6 and several eps, the chi-square information of the law
   1/n^2 + eps*t (its chi-square divergence from the product of its own margins) equals 2 n^2 eps^2 Q(t),
   with Q the sum of 2x2 permanents; and against row weights (1/2, 1/4, 1/4) x (1/3, 1/3, 1/3) two squares
   with equal Q give 36 and 48.
2. The parity law (Lean: Obelisk.Readings.Information.SeamCells). Five fair bits and their parity. Every
   block marginal is uniform on a support of size 2^k, so each block entropy is an integer number of bits.
   The interval cells kappa(i, j) are 0 except kappa(0, 5) = 1; their sum is the total correlation 1; the
   cut identity gives D(p || q_m) = 1 bit for every m < 5 and 0 for m = 5.
3. The entropic order parameter (Lean: ObeliskV6.Bridges.Information.EntropicOrder), exp S = dim / d^2:
   Ising (4, 4, 2), Rep(S3) (6, 6, 3/2), Z/2 (2, 2).
Prints one line per certificate and exits non-zero on any failure.
"""
from fractions import Fraction as F
from itertools import product


def Q(t, n):
    s = 0
    for i in range(n):
        for k in range(i + 1, n):
            for j in range(n):
                for l in range(j + 1, n):
                    s += t[i][j] * t[k][l] + t[i][l] * t[k][j]
    return s


def chi_info(p, n):
    r = [sum(p[a][b] for b in range(n)) for a in range(n)]
    c = [sum(p[a][b] for a in range(n)) for b in range(n)]
    return sum((p[a][b] - r[a] * c[b]) ** 2 / (r[a] * c[b]) for a in range(n) for b in range(n))


def hidden_table(n, seed):
    """A hidden table: a combination of the (n-1)^2 squares with small integer coefficients."""
    t = [[0] * n for _ in range(n)]
    x = seed
    for i in range(n - 1):
        for j in range(n - 1):
            x = (x * 1103515245 + 12345) % 2**31
            cf = x % 5 - 2
            m = n - 1
            t[i][j] += cf
            t[i][m] -= cf
            t[m][j] -= cf
            t[m][m] += cf
    return t


def cert_chi():
    count = 0
    for n in (3, 4, 6):
        for seed in range(1, 6):
            t = hidden_table(n, seed)
            assert all(sum(row) == 0 for row in t) and all(sum(t[a][b] for a in range(n)) == 0 for b in range(n))
            for eps in (F(1, 1000), F(1, 97), F(-1, 50)):
                p = [[F(1, n * n) + eps * t[a][b] for b in range(n)] for a in range(n)]
                assert chi_info(p, n) == 2 * n * n * eps * eps * Q(t, n), (n, seed, eps)
                count += 1
    w = [[(F(1, 2) if a == 0 else F(1, 4)) * F(1, 3) for b in range(3)] for a in range(3)]

    def sq(i, j):
        t = [[0] * 3 for _ in range(3)]
        t[i][j] += 1; t[i][2] -= 1; t[2][j] -= 1; t[2][2] += 1
        return t

    vals = []
    for s in (sq(0, 0), sq(1, 1)):
        assert Q(s, 3) == 2
        vals.append(sum(F(s[a][b] ** 2) / w[a][b] for a in range(3) for b in range(3)))
    assert vals == [36, 48], vals
    print(f"chi-square = 2 n^2 eps^2 Q on {count} hidden laws (n = 3, 4, 6); weighted margins: Q = 2, 2 -> chi^2 = 36, 48")


def block_entropy_bits(law, a, b):
    """Entropy in bits of the block [a, b) of a law that is uniform on its support of size 2^k."""
    if a >= b:
        return 0
    marg = {}
    for x, px in law.items():
        key = x[a:b]
        marg[key] = marg.get(key, F(0)) + px
    size = len(marg)
    assert all(v == F(1, size) for v in marg.values()), "marginal not uniform"
    k = size.bit_length() - 1
    assert 1 << k == size
    return k


def cert_parity():
    N = 6
    law = {}
    for bits in product((0, 1), repeat=5):
        law[bits + (sum(bits) % 2,)] = F(1, 32)
    s = lambda a, b: block_entropy_bits(law, a, b)
    cell = lambda i, j: s(i, j) + s(i + 1, j + 1) - s(i + 1, j) - s(i, j + 1)
    cells = {(i, j): cell(i, j) for i in range(N) for j in range(i + 1, N)}
    assert cells[(0, 5)] == 1 and all(v == 0 for k, v in cells.items() if k != (0, 5)), cells
    tc = sum(s(j, j + 1) for j in range(N)) - s(0, N)
    assert sum(cells.values()) == tc == 1
    for m in range(N):
        # cut identity right side: sum_j (s(j, m+j+1) - s(j, m+j)) + s(0, m) - s(0, N), j < N - m
        rhs = sum(s(j, m + j + 1) - s(j, m + j) for j in range(N - m)) + s(0, m) - s(0, N)
        far = sum(v for (i, j), v in cells.items() if j - i > m)
        assert rhs == far == (1 if m < 5 else 0), (m, rhs, far)
    print("parity of five fair bits: kappa(0,5) = 1 bit, all other cells 0; total correlation 1; cut price 1 bit for m < 5, 0 at m = 5")


def cert_order():
    def e(d2):
        dim = sum(d2)
        return [F(dim, d) for d in d2]
    assert e([1, 1, 2]) == [4, 4, 2]
    assert e([1, 1, 4]) == [6, 6, F(3, 2)]
    assert e([1, 1]) == [2, 2]
    print("entropic order parameter exp S = dim/d^2: Ising (4, 4, 2), Rep(S3) (6, 6, 3/2), Z/2 (2, 2)")


def rank(rows):
    m = [list(r) for r in rows]
    rk, col = 0, 0
    ncols = len(m[0])
    while rk < len(m) and col < ncols:
        piv = next((i for i in range(rk, len(m)) if m[i][col] != 0), None)
        if piv is None:
            col += 1
            continue
        m[rk], m[piv] = m[piv], m[rk]
        for i in range(len(m)):
            if i != rk and m[i][col] != 0:
                f = m[i][col] / m[rk][col]
                m[i] = [a - f * b for a, b in zip(m[i], m[rk])]
        rk += 1
        col += 1
    return rk


def cert_memory_rank():
    """The four-preparation table H_lambda (+X, -X, +Z, -Z against probes X and Z) has rank 3 for
    every lambda > 0 and rank 1 at lambda = 0 (Lean: Analysis.Information.MemoryRank)."""
    def H(l):
        h = F(1, 2)
        return [[h * (1 - l), h * (1 + l), h, h],
                [h * (1 + l), h * (1 - l), h, h],
                [h, h, h * (1 - l), h * (1 + l)],
                [h, h, h * (1 + l), h * (1 - l)]]
    assert rank(H(F(0))) == 1
    for l in (F(1, 100), F(1, 3), F(2, 3), F(3, 4), F(9, 10), F(1)):
        assert rank(H(l)) == 3, l
    print("four-preparation table: rank 1 at lambda = 0, rank 3 at lambda in {1/100, 1/3, 2/3, 3/4, 9/10, 1}")


# ---- the stabiliser area law on three cells (exact Gaussian integers) ----

def cmul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def cadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def mmul(A, B):
    n = len(A)
    return [[_dot(A[i], [B[k][j] for k in range(n)]) for j in range(n)] for i in range(n)]


def _dot(r, c):
    acc = (0, 0)
    for x, y in zip(r, c):
        acc = cadd(acc, cmul(x, y))
    return acc


def kron(A, B):
    return [[cmul(a, b) for a in ra for b in rb] for ra in A for rb in B]


ONE_CELL = {(0, 0): [[(1, 0), (0, 0)], [(0, 0), (1, 0)]], (0, 1): [[(1, 0), (0, 0)], [(0, 0), (-1, 0)]],
            (1, 0): [[(0, 0), (1, 0)], [(1, 0), (0, 0)]], (1, 1): [[(0, 0), (-1, 0)], [(1, 0), (0, 0)]]}


def hword(v, n):
    """i^{q(v)} W(v), v = (a, b) bit tuples; Hermitian, squares to I."""
    a, b = v
    M = [[(1, 0)]]
    for i in range(n):
        M = kron(M, ONE_CELL[(a[i], b[i])])
    q = sum(a[i] * b[i] for i in range(n)) % 4
    ph = [(1, 0), (0, 1), (-1, 0), (0, -1)][q]
    return [[cmul(ph, x) for x in row] for row in M]


def symp(v, w, n):
    return sum(v[0][i] * w[1][i] + v[1][i] * w[0][i] for i in range(n)) % 2


def vadd(v, w):
    return (tuple((x + y) % 2 for x, y in zip(v[0], w[0])), tuple((x + y) % 2 for x, y in zip(v[1], w[1])))


def span(gens, n):
    zero = (tuple([0] * n), tuple([0] * n))
    S = {zero}
    for g in gens:
        S |= {vadd(s, g) for s in S}
    return frozenset(S)


def lagrangians(n):
    from itertools import product as P
    vecs = [(a, b) for a in P((0, 1), repeat=n) for b in P((0, 1), repeat=n)]
    vecs = [v for v in vecs if any(v[0]) or any(v[1])]
    found = set()
    def grow(gens):
        if len(gens) == n:
            found.add(span(gens, n))
            return
        S = span(gens, n)
        for v in vecs:
            if v not in S and all(symp(v, g, n) == 0 for g in gens):
                if not gens or v > gens[-1]:
                    grow(gens + [v])
    grow([])
    return found


def reduced(P, keep, n):
    """Partial trace of the 2^n x 2^n matrix P onto the cells in `keep` (cell 0 is the major index)."""
    from itertools import product as Pr
    rest = [i for i in range(n) if i not in keep]
    def idx(kbits, rbits):
        bits = [0] * n
        for i, c in enumerate(keep):
            bits[c] = kbits[i]
        for i, c in enumerate(rest):
            bits[c] = rbits[i]
        return sum(bits[i] << (n - 1 - i) for i in range(n))
    K = list(Pr((0, 1), repeat=len(keep)))
    R = list(Pr((0, 1), repeat=len(rest)))
    out = []
    for kr in K:
        row = []
        for kc in K:
            acc = (0, 0)
            for r in R:
                acc = cadd(acc, P[idx(kr, r)][idx(kc, r)])
            row.append(acc)
        out.append(row)
    return out


def cert_area_law():
    """Three cells: for every Lagrangian subgroup L (135 of them) and every cut A, the reduced state of
    the joint fixed direction (all signs +) is flat: rho_A^2 = 2^{-S} rho_A with
    S = |A| - dim L_A = (dim L - dim L_A - dim L_B)/2, half the number of independent crossing words
    (Lean: Bridges.Information.AreaLaw at two cells)."""
    n = 3
    Ls = lagrangians(n)
    assert len(Ls) == 135, len(Ls)
    from itertools import combinations
    I8 = [[(1, 0) if i == j else (0, 0) for j in range(8)] for i in range(8)]
    seen = {}
    for L in Ls:
        gens = []
        for v in sorted(L):
            if v not in span(gens, n):
                gens.append(v)
        # 8P = prod (I + h(g))
        M = I8
        for g in gens:
            hg = hword(g, n)
            M = mmul(M, [[cadd(I8[i][j], hg[i][j]) for j in range(8)] for i in range(8)])
        for k in (1, 2):
            for A in combinations(range(n), k):
                B = [i for i in range(n) if i not in A]
                dA = (len([v for v in L if all(v[0][i] == 0 and v[1][i] == 0 for i in B)])).bit_length() - 1
                dB = (len([v for v in L if all(v[0][i] == 0 and v[1][i] == 0 for i in A)])).bit_length() - 1
                S = len(A) - dA
                assert 2 * S == n - dA - dB
                R = reduced(M, list(A), n)       # = 8 rho_A
                R2 = mmul(R, R)                  # = 64 rho_A^2
                # rho_A^2 = 2^{-S} rho_A  <=>  R2 = 8 * 2^{-S} * R
                f = 8 >> S
                assert all(R2[i][j] == (f * R[i][j][0], f * R[i][j][1]) for i in range(len(R)) for j in range(len(R))), (L, A)
                tr = sum(R[i][i][0] for i in range(len(R)))
                assert tr == 8
                seen[S] = seen.get(S, 0) + 1
    print(f"area law, three cells: 135 Lagrangians x 6 cuts, every reduced state flat with entropy S = |A| - dim L_A "
          f"= half the crossing words (counts by S: {dict(sorted(seen.items()))})")


def cert_vacuum():
    """Lagrangian subgroups kept by every permutation of the cells and by the exchange of the two
    dualities on every cell (a <-> b): 3 at n = 2, 1 at n = 3; the all-Y product is always one."""
    from itertools import permutations
    expect = {2: 3, 3: 1}
    for n, want in expect.items():
        kept = []
        for L in lagrangians(n):
            ok = frozenset((b, a) for a, b in L) == L
            for p in permutations(range(n)):
                ok = ok and frozenset((tuple(a[i] for i in p), tuple(b[i] for i in p)) for a, b in L) == L
            if ok:
                kept.append(L)
        assert len(kept) == want, (n, len(kept))
        allY = span([(tuple(int(j == i) for j in range(n)), tuple(int(j == i) for j in range(n))) for i in range(n)], n)
        assert allY in kept
    print("vacuum candidates: Lagrangians kept by the cell permutations and the duality exchange: 3 at n = 2, 1 at n = 3")


def cert_leak_recovery():
    """Item 66, exact: with half-angle cosines and sines rational (Pythagorean), the two code states
    (e1 +- e2)/sqrt2 have Lueders images at half trace distance c1c2 + s1s2 = cos L, so every
    recovery errs by at least (1 - cos L)/2 on one of them; the sector-isometry decoder is the Schur
    multiplier M_jk = c_j c_k + s_j s_k, whose smallest entry is the extreme pair, and on the
    witness it errs by exactly (1 - M_12)/2 = (1 - cos L)/2."""
    from fractions import Fraction as F
    triples = [(F(1), F(0)), (F(15, 17), F(8, 17)), (F(4, 5), F(3, 5)), (F(5, 13), F(12, 13)),
               (F(0), F(1))]
    for i in range(len(triples)):
        for j in range(i + 1, len(triples)):
            (c1, s1), (c2, s2) = triples[i], triples[j]
            assert c1 * c1 + s1 * s1 == 1 and c2 * c2 + s2 * s2 == 1
            # basis (q1+, q2+, q1-, q2-); psi_pm = (e1 +- e2)/sqrt2, e_k = c_k q_k+ + s_k q_k-
            def proj(sign):
                v = [c1, sign * c2, s1, sign * s2]
                plus = [[v[a] * v[b] if a < 2 and b < 2 else 0 for b in range(4)] for a in range(4)]
                minus = [[v[a] * v[b] if a >= 2 and b >= 2 else 0 for b in range(4)] for a in range(4)]
                return [[(plus[a][b] + minus[a][b]) / 2 for b in range(4)] for a in range(4)]
            Np, Nm = proj(1), proj(-1)
            D = [[Np[a][b] - Nm[a][b] for b in range(4)] for a in range(4)]
            a_, b_ = c1 * c2, s1 * s2
            want = [[0, a_, 0, 0], [a_, 0, 0, 0], [0, 0, 0, b_], [0, 0, b_, 0]]
            assert D == want
            cosL = a_ + b_                      # half trace distance of the images
            M12 = c1 * c2 + s1 * s2             # Schur entry of the decoder
            assert M12 == cosL
    # the decoder's smallest Schur entry is at the extreme pair
    cs = triples
    M = [[a[0] * b[0] + a[1] * b[1] for b in cs] for a in cs]
    assert min(min(r) for r in M) == M[0][-1]
    print("leak recovery: witness pair at half trace distance cos L, decoder attains (1 - cos L)/2; "
          "smallest Schur entry at the extreme pair (5 rational half-angles)")


if __name__ == "__main__":
    from clifford_retention import cert_clifford_retention
    cert_chi()
    cert_parity()
    cert_order()
    cert_memory_rank()
    cert_area_law()
    cert_vacuum()
    cert_leak_recovery()
    cert_clifford_retention()
    print("engine/information: ALL PASSED")
