"""Four-block code boundaries: the number of orbits under the block-monomial group G_4, by Burnside.

Exact, pure Python, light. Same setting as four_block.py: self-dual codes C of (Z/4)^8 for
q = a.b mod 4, residues U = C mod 2 totally singular in F_2^8, lifts x_i = u_i + 2 v_i.

The group G_4 (as in research/code-boundaries/replay.py): in each of the 4 blocks (a_i, b_i),
the maps (a, b) -> (-a, -b) and (a, b) -> (b, a) (which commute: K = Z/2 x Z/2 per block), and the
permutations of the blocks. |G_4| = 4^4 * 24 = 6144.

Burnside: #orbits = (1/|G|) sum_g #{odd codes C : gC = C}. The count depends only on the
conjugacy class of g; for the wreath product K wr S_4 with K abelian, the class is determined by
the cycle type of the block permutation together with, for each cycle, the product of the K-labels
along it. So one representative per class is checked, against every residue it fixes, and every
lift over such a residue. Expected (research/code-boundaries/README.md, an independent run with
union-find over all codes): 935 orbits, by residue rank 8, 91, 378, 458.

Run:  python3 engine/sandwich/four_block_orbits.py
"""
import json
import os
import sys
from itertools import permutations, product
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from four_block import (D, N, bq, bb, span2, singular_subspaces, rank, basis, q4, add4, beta4,
                        lift)

K = [(0, 0), (1, 0), (0, 1), (1, 1)]          # (negate?, swap?)


def kmul(x, y):
    return (x[0] ^ y[0], x[1] ^ y[1])


def act_word(g, w):
    """g = (perm, ks): block i goes to block perm[i], transformed by ks[i]."""
    perm, ks = g
    out = [0] * N
    for i in range(D):
        a, b = w[i], w[D + i]
        neg, sw = ks[i]
        if neg:
            a, b = (-a) % 4, (-b) % 4
        if sw:
            a, b = b, a
        out[perm[i]], out[D + perm[i]] = a, b
    return tuple(out)


def act_bits(g, u):
    """The reduction mod 2: negation is trivial, swap and permutation act on the bits."""
    perm, ks = g
    out = 0
    for i in range(D):
        a, b = (u >> i) & 1, (u >> (D + i)) & 1
        if ks[i][1]:
            a, b = b, a
        out |= (a << perm[i]) | (b << (D + perm[i]))
    return out


def class_key(g):
    """Cycle type of the block permutation, with the K-product along each cycle."""
    perm, ks = g
    seen, key = set(), []
    for i in range(D):
        if i in seen:
            continue
        j, length, prod = i, 0, (0, 0)
        while j not in seen:
            seen.add(j)
            prod = kmul(prod, ks[j])
            j = perm[j]
            length += 1
        key.append((length, prod))
    return tuple(sorted(key))


def group():
    for perm in permutations(range(D)):
        for ks in product(K, repeat=D):
            yield (perm, ks)


def to_word(u, v):
    return lift(u, v)


def in_code(y, B, xs, Uperp):
    """Is the word y in C = <x_i> + 2 U^perp (B a basis of U, xs the lifts)?"""
    ybits = sum(((y[j] & 1) << j) for j in range(N))
    # write ybits in the basis B (B is reduced so that a greedy elimination works)
    rest, coeffs = ybits, []
    span = {0: ()}
    for k, u in enumerate(B):
        span.update({s ^ u: c + (k,) for s, c in list(span.items())})
    if ybits not in span:
        return False
    z = y
    for k in span[ybits]:
        z = tuple((p - x) % 4 for p, x in zip(z, xs[k]))
    # z is now 0 mod 2; it lies in 2 U^perp iff z/2 mod 2 is in U^perp
    w = sum((((z[j] // 2) & 1) << j) for j in range(N))
    return w in Uperp


def fixed_odd_codes(g, subs_by_rank):
    total, by_rank = 0, Counter()
    for r, subs in subs_by_rank.items():
        for U in subs:
            if {act_bits(g, u) for u in U} != U:
                continue
            B = basis(U)
            Uperp = frozenset(w for w in range(1 << N) if all(bb(w, u) == 0 for u in U))
            reps, covered = [], set()
            for v in range(1 << N):
                if v in covered:
                    continue
                reps.append(v)
                covered |= {v ^ w for w in Uperp}
            for vs in product(reps, repeat=len(B)):
                xs = [to_word(u, v) for u, v in zip(B, vs)]
                if any(beta4(xs[i], xs[j]) for i in range(len(xs)) for j in range(i, len(xs))):
                    continue
                if all(q4(x) == 0 for x in xs):
                    continue                            # even code
                if all(in_code(act_word(g, x), B, xs, Uperp) for x in xs):
                    total += 1
                    by_rank[r] += 1
    return total, by_rank


def run():
    subs = singular_subspaces()
    subs_by_rank = {}
    for S in subs:
        subs_by_rank.setdefault(rank(S), []).append(S)
    classes = {}
    order = 0
    for g in group():
        order += 1
        k = class_key(g)
        if k not in classes:
            classes[k] = [g, 0]
        classes[k][1] += 1
    total = 0
    by_rank = Counter()
    for k, (g, size) in classes.items():
        f, fr = fixed_odd_codes(g, subs_by_rank)
        total += size * f
        for r, c in fr.items():
            by_rank[r] += size * c
    assert total % order == 0
    return {
        "group_order": order,
        "conjugacy_classes": len(classes),
        "orbits": total // order,
        "orbits_by_rank": {str(r): by_rank[r] // order for r in sorted(by_rank)},
    }


if __name__ == "__main__":
    print(json.dumps(run(), sort_keys=True, indent=1))
