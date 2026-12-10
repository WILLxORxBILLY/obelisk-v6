"""CHSH on the real slice, exactly.

Fractions, and Q(sqrt 2) as pairs (a, b) = a + b sqrt 2.

Checks:
1. For 2000 seeded quadruples of rational unit vectors (from Pythagorean triples and their
   rotations) the reflections R(u) = [[a, b], [b, -a]] satisfy C^2 = 4 - [A0, A1] (x) [B0, B1]
   entrywise, and the normalised CHSH value S on the real Bell state satisfies S^2 <= 8; the
   largest S^2 found is recorded (below 8: the optimum needs sqrt 2).
2. The derivation's settings, Alice X, Z and Bob (X +- Z)/sqrt 2, computed in Q(sqrt 2) on the
   normalised Bell state: S = 2 sqrt 2, and the CHSH game's win probability 1/2 + S/8 = (2 + sqrt 2)/4.
3. The CHSH game with inputs: all 16 deterministic strategies win at most 3 of the 4 input pairs,
   and some win 3 (classical value 3/4).
"""
from fractions import Fraction as F
from itertools import product
import random, json, os, sys


def R(u): a, b = u; return [[a, b], [b, -a]]
def mul(A, B): n = len(A); return [[sum(A[i][j] * B[j][k] for j in range(n)) for k in range(n)] for i in range(n)]
def kron(A, B): return [[A[i // 2][k // 2] * B[i % 2][k % 2] for k in range(4)] for i in range(4)]
def add(A, B, s=1): return [[A[i][j] + s * B[i][j] for j in range(len(A))] for i in range(len(A))]


def unit(rng):
    p, q, r = rng.choice([(3, 4, 5), (5, 12, 13), (8, 15, 17), (7, 24, 25), (20, 21, 29), (0, 1, 1), (1, 0, 1)])
    sx, sy = rng.choice([1, -1]), rng.choice([1, -1])
    return (F(sx * p, r), F(sy * q, r)) if rng.random() < .5 else (F(sy * q, r), F(sx * p, r))


def run():
    rng = random.Random(20261210)
    st = {"samples": 2000, "square_identity_failures": 0, "bound_violations": 0, "max_S2": "0"}
    best = F(0)
    I4 = kron([[1, 0], [0, 1]], [[1, 0], [0, 1]])
    for _ in range(2000):
        u0, u1, v0, v1 = (unit(rng) for _ in range(4))
        A0, A1, B0, B1 = R(u0), R(u1), R(v0), R(v1)
        C = add(kron(A0, add(B0, B1)), kron(A1, add(B0, B1, -1)))
        lhs = mul(C, C)
        rhs = add([[4 * x for x in row] for row in I4], kron(add(mul(A0, A1), mul(A1, A0), -1),
                                                             add(mul(B0, B1), mul(B1, B0), -1)), -1)
        if lhs != rhs:
            st["square_identity_failures"] += 1
        dot = lambda x, y: x[0] * y[0] + x[1] * y[1]
        S = dot(u0, (v0[0] + v1[0], v0[1] + v1[1])) + dot(u1, (v0[0] - v1[0], v0[1] - v1[1]))
        if S * S > 8:
            st["bound_violations"] += 1
        best = max(best, S * S)
    st["max_S2"] = str(best)
    # Q(sqrt 2): (a, b) = a + b r, r^2 = 2
    qm = lambda x, y: (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
    qa = lambda x, y: (x[0] + y[0], x[1] + y[1])
    h = (F(0), F(1, 2))                                   # 1/sqrt 2
    Xq = [[(F(0), F(0)), (F(1), F(0))], [(F(1), F(0)), (F(0), F(0))]]
    Zq = [[(F(1), F(0)), (F(0), F(0))], [(F(0), F(0)), (F(-1), F(0))]]
    def qadd(A, B, s=1): return [[qa(A[i][j], (s * B[i][j][0], s * B[i][j][1])) for j in range(2)] for i in range(2)]
    def qsc(c, A): return [[qm(c, A[i][j]) for j in range(2)] for i in range(2)]
    def qkron(A, B): return [[qm(A[i // 2][k // 2], B[i % 2][k % 2]) for k in range(4)] for i in range(4)]
    B0 = qsc(h, qadd(Xq, Zq)); B1 = qsc(h, qadd(Xq, Zq, -1))
    phi = [h, (F(0), F(0)), (F(0), F(0)), h]                 # normalised real Bell state
    def expect(M):
        tot = (F(0), F(0))
        for i in range(4):
            for k in range(4):
                tot = qa(tot, qm(qm(phi[i], M[i][k]), phi[k]))
        return tot
    E = {(x, y): expect(qkron([Xq, Zq][x], [B0, B1][y])) for x in (0, 1) for y in (0, 1)}
    S = qa(qa(E[(0, 0)], E[(0, 1)]), qa(E[(1, 0)], (-E[(1, 1)][0], -E[(1, 1)][1])))
    P = qa((F(1, 2), F(0)), (S[0] / 8, S[1] / 8))
    st["S_derivation"] = [str(S[0]), str(S[1])]
    st["win_probability"] = [str(P[0]), str(P[1])]
    st["value_correct"] = int(S == (F(0), F(2)) and P == (F(1, 2), F(1, 4)))
    # classical CHSH game
    wins = []
    for a0, a1, b0, b1 in product((0, 1), repeat=4):
        a, b = (a0, a1), (b0, b1)
        wins.append(sum(1 for x in (0, 1) for y in (0, 1) if (a[x] ^ b[y]) == (x & y)))
    st["classical_max_wins"] = max(wins)
    return st


if __name__ == "__main__":
    res = run()
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certs", "chsh.json")
    if "--write" in sys.argv:
        with open(path, "w") as f:
            json.dump(res, f, indent=1, sort_keys=True)
    for k, v in res.items():
        print(k, v)
