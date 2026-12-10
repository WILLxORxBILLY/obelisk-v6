"""Four-block code boundaries: the counts of self-dual codes of (Z/4)^8, exactly and lightly.

Setting as in code_boundaries.py, with d = 4 blocks: words (a1..a4, b1..b4) in (Z/4)^8,
q = a.b mod 4, beta(x, y) = q(x+y) - q(x) - q(y) mod 4. A code is C = C^perp for beta.

The full classification (418,951 codes, 935 orbits) is in research/code-boundaries/ and needs
about 2 GB with numpy. This certificate checks its counts with little memory, in pure Python:

  1. the residues: U = C mod 2 is a totally singular subspace of F_2^8 for Q(u) = a.b mod 2; the
     totally singular subspaces number 1, 135, 1575, 2025, 270 by rank 0..4 (enumerated);
  2. the lifts: for one residue of each rank, the self-dual codes with that residue are counted
     directly from lifts x_i = u_i + 2 v_i of a basis, with C = <x_i> + 2 U^perp: there are
     2^(r(r+1)/2) of them, 2^(r(r-1)/2) even (q = 0 on C), so 2^(r(r-1)/2) (2^r - 1) odd
     (eq. (A.1) of Sammani-Sebbar, arXiv:2612.06187v1);
  3. the totals: odd codes per rank n_r 2^(r(r-1)/2) (2^r - 1) = 135, 9450, 113400, 259200, total
     382185; even codes n_r 2^(r(r-1)/2), total 36766; all 418951. The catalogue
     research/code-boundaries/four_block_orbits.tsv has 935 orbits whose sizes add to the odd
     counts by rank.

Run:  python3 engine/sandwich/four_block.py
"""
import json
import os
from itertools import product

D = 4
N = 2 * D
MASK = (1 << N) - 1
LOWD = (1 << D) - 1


def bq(u):
    """Q(u) = a.b mod 2 for u in F_2^8 (bit j = coordinate j; a = bits 0..3, b = bits 4..7)."""
    return bin(u & (u >> D) & LOWD).count("1") % 2


def bb(u, v):
    return (bin(u & LOWD & (v >> D)).count("1") + bin((u >> D) & v & LOWD).count("1")) % 2


def span2(gens):
    S = {0}
    for g in gens:
        S |= {s ^ g for s in S}
    return frozenset(S)


def singular_subspaces():
    """All totally singular subspaces of F_2^8, by depth-first extension with deduplication."""
    sing = [u for u in range(1, 1 << N) if bq(u) == 0]
    seen = {frozenset({0})}
    stack = [frozenset({0})]
    while stack:
        S = stack.pop()
        for u in sing:
            if u in S or any(bb(u, s) for s in S):
                continue
            T = span2(list(S) + [u])
            if T not in seen:
                seen.add(T)
                stack.append(T)
    return seen


def rank(S):
    return len(S).bit_length() - 1


def basis(S):
    B, span = [], {0}
    for u in sorted(S):
        if u not in span:
            B.append(u)
            span |= {s ^ u for s in span}
    return B


# ---- words of (Z/4)^8 as digit tuples ----
def q4(w):
    return sum(w[i] * w[D + i] for i in range(D)) % 4


def add4(x, y):
    return tuple((a + b) % 4 for a, b in zip(x, y))


def beta4(x, y):
    return (q4(add4(x, y)) - q4(x) - q4(y)) % 4


def lift(u, v):
    """u + 2v as a word, for binary u, v."""
    return tuple(((u >> j) & 1) + 2 * ((v >> j) & 1) for j in range(N))


def lifts_of(U):
    """Count the self-dual codes with residue U, and the even ones among them."""
    B = basis(U)
    r = len(B)
    Uperp = [w for w in range(1 << N) if all(bb(w, u) == 0 for u in U)]
    # representatives of F_2^8 / U^perp
    reps, covered = [], set()
    for v in range(1 << N):
        if v in covered:
            continue
        reps.append(v)
        covered |= {v ^ w for w in Uperp}
    assert len(reps) == 2 ** r
    total = even = 0
    for vs in product(reps, repeat=r):
        xs = [lift(u, v) for u, v in zip(B, vs)]
        if any(beta4(xs[i], xs[j]) for i in range(r) for j in range(i, r)):
            continue
        total += 1
        if all(q4(x) == 0 for x in xs):
            even += 1
    return r, total, even


def run():
    subs = singular_subspaces()
    n_r = [0] * (D + 1)
    for S in subs:
        n_r[rank(S)] += 1
    first = {}
    for S in sorted(subs, key=lambda s: sorted(s)):
        first.setdefault(rank(S), S)
    lift_counts = {}
    for r in range(D + 1):
        rr, total, even = lifts_of(first[r])
        lift_counts[str(r)] = {"all": total, "even": even, "odd": total - even}
    odd_by_rank = [n_r[r] * lift_counts[str(r)]["odd"] for r in range(D + 1)]
    even_by_rank = [n_r[r] * lift_counts[str(r)]["even"] for r in range(D + 1)]
    here = os.path.dirname(os.path.abspath(__file__))
    tsv = os.path.join(here, "..", "..", "research", "code-boundaries", "four_block_orbits.tsv")
    orbits, cat = 0, [0] * (D + 1)
    with open(tsv) as fh:
        next(fh)
        for line in fh:
            parts = line.split("\t")
            orbits += 1
            cat[int(parts[1])] += int(parts[2])
    return {
        "singular_subspaces_by_rank": n_r,
        "lifts_of_one_residue_by_rank": lift_counts,
        "odd_codes_by_rank": odd_by_rank,
        "even_codes_by_rank": even_by_rank,
        "odd_total": sum(odd_by_rank),
        "even_total": sum(even_by_rank),
        "all_total": sum(odd_by_rank) + sum(even_by_rank),
        "catalogue_orbits": orbits,
        "catalogue_odd_by_rank": cat,
    }


if __name__ == "__main__":
    print(json.dumps(run(), sort_keys=True, indent=1))
