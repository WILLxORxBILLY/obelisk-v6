"""Mermin's game on X and Z, and the Lagrangian subgroups of three cells, exactly.

Words on three cells are 6-bit vectors (a1 a2 a3 | b1 b2 b3): cell i carries X^ai Z^bi. Two words
commute when sum_i (ai b'i + bi a'i) is even.

Checks:
1. The Lagrangian subgroups (isotropic, order 8) of the three-cell words: there are 135; those all
   of whose elements carry XZ on an even number of cells (real symmetric: the real slice) are
   counted; the GHZ subgroup <XXX, XZZ, ZXZ> is among them, and the number of Lagrangians with no
   element supported on one cell alone (entangled across all three) is counted.
2. The game on the real joint fixed direction psi = (-1, 1, 1, 1, 1, 1, 1, -1)/sqrt 8: for each of
   the four questions, the law of the three local answers (each player reads its own X or Z), and
   the probability that the product has the required sign is 1 (exact, squared amplitudes).
3. Every one of the 64 deterministic strategies wins at most 3 of the 4 questions.
"""
from fractions import Fraction as F
from itertools import combinations, product
import json, os, sys


def bt(v, k): return (v >> k) & 1
def symp(v, w): return sum(bt(v, i) * bt(w, 3 + i) + bt(v, 3 + i) * bt(w, i) for i in range(3)) % 2
def ycount(v): return sum(bt(v, i) & bt(v, 3 + i) for i in range(3))
def support(v): return sum(1 for i in range(3) if bt(v, i) or bt(v, 3 + i))


def lagrangians():
    found = set()
    for a, b, c in combinations(range(1, 64), 3):
        S = {0, a, b, c, a ^ b, a ^ c, b ^ c, a ^ b ^ c}
        if len(S) == 8 and all(symp(v, w) == 0 for v in S for w in S):
            found.add(frozenset(S))
    return found


def run():
    st = {}
    L = lagrangians()
    st["lagrangians"] = len(L)
    real = [S for S in L if all(ycount(v) % 2 == 0 for v in S)]
    st["real_lagrangians"] = len(real)
    ghz = frozenset({0, 7, 1 + 8 * 6, 2 + 8 * 5, 7 ^ (1 + 48), 7 ^ (2 + 40), (1 + 48) ^ (2 + 40), 7 ^ (1 + 48) ^ (2 + 40)})
    st["ghz_is_lagrangian"] = int(ghz in L)
    st["ghz_is_real"] = int(ghz in real)
    st["entangled_all_three"] = sum(1 for S in L if all(v == 0 or support(v) >= 2 for v in S))
    # the game: amplitudes in local bases
    psi = [F(x) for x in (-1, 1, 1, 1, 1, 1, 1, -1)]
    norm = sum(x * x for x in psi)
    def amp(qs, outs):
        # qs[i] in {'X','Z'}, outs[i] in {+1,-1}; local vector e_i
        vecs = []
        for q, o in zip(qs, outs):
            if q == 'Z':
                vecs.append(([1, 0] if o == 1 else [0, 1], 1))
            else:
                vecs.append(([1, 1] if o == 1 else [1, -1], 2))
        tot = F(0); nn = 1
        for idx in range(8):
            bits = [(idx >> 2) & 1, (idx >> 1) & 1, idx & 1]
            c = 1
            for (v, _), bb in zip(vecs, bits):
                c *= v[bb]
            tot += c * psi[idx]
        for _, n in vecs:
            nn *= n
        return tot * tot / (nn * norm)
    questions = {"XXX": 1, "XZZ": -1, "ZXZ": -1, "ZZX": -1}
    wins = {}
    for q, sign in questions.items():
        p_win = F(0); p_tot = F(0)
        for outs in product((1, -1), repeat=3):
            p = amp(q, outs)
            p_tot += p
            if outs[0] * outs[1] * outs[2] == sign:
                p_win += p
        wins[q] = [str(p_win), str(p_tot)]
    st["quantum_win_probabilities"] = wins
    st["quantum_certain"] = int(all(w == ["1", "1"] for w in wins.values()))
    best = 0
    for x1, z1, x2, z2, x3, z3 in product((1, -1), repeat=6):
        w = (x1 * x2 * x3 == 1) + (x1 * z2 * z3 == -1) + (z1 * x2 * z3 == -1) + (z1 * z2 * x3 == -1)
        best = max(best, w)
    st["classical_max_wins"] = best
    return st


if __name__ == "__main__":
    res = run()
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certs", "ghz.json")
    if "--write" in sys.argv:
        with open(path, "w") as f:
            json.dump(res, f, indent=1, sort_keys=True)
    for k, v in res.items():
        print(k, v)
