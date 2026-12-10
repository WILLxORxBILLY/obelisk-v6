"""Commutator flows on agents and the two-port replicator, exactly.

Fractions only. 2x2 matrices as tuples (a, b, c, d) = [[a, b], [c, d]].

1. Population: agents built from rational ports (the element with ports p, q), S their sum. One
   step of the flow dA/dt = [A, S] is taken exactly as the conjugation A -> C A C^-1 by the
   Cayley transform C = (I - hS/2)^-1 (I + hS/2) of S (a rational matrix commuting with S); ports
   move by C. Over 12 steps on 100 seeded random populations of four agents (a triangle and one
   more), it checks that every sq A, the sum S, every tr(A_i A_j), every triple tr(A[B, C]) and
   every cross-ratio of ports is unchanged, and that the moved ports are ports of the moved agents.
   Control: the Euler step A + h[A, S] changes sq A (at second order), so the conservation is a
   property of the flow, not of the step.
2. Two-port replicator: for every game with integer payoffs in -3..3, some traceless B moves the
   mix point [s : 1 - s] exactly as the replicator moves s, at every s, exactly when
   kappa = a - b - c + d = 0 (checked by solving for B from s = 0, 1, 1/2 and testing 9 more s).
   Counts the games with an interior rest point: none of them is a commutator flow.
3. Splits: exchanging the ports is conjugation by X; zero-sum exactly when the table commutes
   with J and has trace 0; common interest exactly when JM + MJ = tr(M) J.
"""
from fractions import Fraction as F
import random, json, os, sys


def mul(P, Q):
    a, b, c, d = P; e, f, g, h = Q
    return (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)


def add(P, Q): return tuple(x + y for x, y in zip(P, Q))
def sub(P, Q): return tuple(x - y for x, y in zip(P, Q))
def sc(k, P): return tuple(k * x for x in P)
def tr(P): return P[0] + P[3]
def det(P): return P[0] * P[3] - P[1] * P[2]
def inv(P):
    a, b, c, d = P; D = det(P)
    return (d / D, -b / D, -c / D, a / D)
def comm(P, Q): return sub(mul(P, Q), mul(Q, P))
def app(P, v): return (P[0] * v[0] + P[1] * v[1], P[2] * v[0] + P[3] * v[1])
def br(p, q): return p[0] * q[1] - p[1] * q[0]
def sq(P): return mul(P, P)[0]
I = (F(1), F(0), F(0), F(1))
X = (F(0), F(1), F(1), F(0))
J = (F(0), F(1), F(-1), F(0))


def element(p, q):
    """The traceless element with ports p, q: v -> p [q, v] + q [p, v]."""
    return (-(p[0] * q[1] + q[0] * p[1]), 2 * p[0] * q[0], -(2 * p[1] * q[1]), p[1] * q[0] + q[1] * p[0])


def fix(P, v):
    w = app(P, v)
    return br(v, w)


def cross(p, q, r, s):
    num, den = br(p, r) * br(q, s), br(p, s) * br(q, r)
    return num / den if den != 0 else None


def population_check(rng):
    stats = {"populations": 0, "steps": 0, "sq_changed": 0, "sum_changed": 0, "pair_changed": 0,
             "triple_changed": 0, "cross_changed": 0, "ports_lost": 0, "euler_sq_changed": 0}
    R = lambda: F(rng.randint(-6, 6))
    for _ in range(100):
        pts = []
        while len(pts) < 5:
            v = (R(), R())
            if v != (0, 0) and all(br(v, w) != 0 for w in pts):
                pts.append(v)
        a, b, c, d, e = pts
        ports = [(a, b), (b, c), (c, a), (d, e)]          # a triangle and one more agent
        A = [element(p, q) for p, q in ports]
        S = A[0]
        for M in A[1:]:
            S = add(S, M)
        h = F(1, rng.randint(2, 9))
        C = mul(inv(sub(I, sc(h / 2, S))), add(I, sc(h / 2, S)))
        Ci = inv(C)
        sq0 = [sq(M) for M in A]
        pair0 = {(i, j): tr(mul(A[i], A[j])) for i in range(4) for j in range(4)}
        tri0 = {(i, j, k): tr(mul(A[i], comm(A[j], A[k]))) for i in range(4) for j in range(4) for k in range(4)}
        cr0 = {(i, j): cross(*ports[i], *ports[j]) for i in range(4) for j in range(4) if i != j}
        stats["populations"] += 1
        # control: one Euler step
        if any(sq(add(M, sc(h, comm(M, S)))) != sq(M) for M in A):
            stats["euler_sq_changed"] += 1
        for _ in range(12):
            A = [mul(mul(C, M), Ci) for M in A]
            ports = [(app(C, p), app(C, q)) for p, q in ports]
            stats["steps"] += 1
            Snew = A[0]
            for M in A[1:]:
                Snew = add(Snew, M)
            stats["sum_changed"] += int(Snew != S)
            stats["sq_changed"] += sum(int(sq(M) != s0) for M, s0 in zip(A, sq0))
            stats["pair_changed"] += sum(int(tr(mul(A[i], A[j])) != v) for (i, j), v in pair0.items())
            stats["triple_changed"] += sum(int(tr(mul(A[i], comm(A[j], A[k]))) != v)
                                           for (i, j, k), v in tri0.items())
            stats["cross_changed"] += sum(int(cross(*ports[i], *ports[j]) != v) for (i, j), v in cr0.items())
            stats["ports_lost"] += sum(int(fix(M, p) != 0 or fix(M, q) != 0) for M, (p, q) in zip(A, ports))
    return stats


def replicator_check():
    out = {"games": 0, "kappa_zero": 0, "commutator_flow": 0, "mismatch": 0,
           "interior_rest_games": 0, "interior_rest_and_commutator": 0}
    rng = range(-3, 4)
    test = [F(k, 11) for k in range(-3, 15)]
    for a in rng:
        for b in rng:
            for c in rng:
                for d in rng:
                    a_, b_, c_, d_ = map(F, (a, b, c, d))
                    rep = lambda s: s * (1 - s) * (s * a_ + (1 - s) * b_ - s * c_ - (1 - s) * d_)
                    # point rate of [s:1-s] under -B, B = (x, y, z) traceless: z s^2 - 2 x s(1-s) - y (1-s)^2
                    y = -rep(F(0)); z = rep(F(1))
                    x = -(rep(F(1, 2)) - z / 4 + y / 4) * 2
                    pr = lambda s: z * s * s - 2 * x * s * (1 - s) - y * (1 - s) * (1 - s)
                    flow = all(pr(s) == rep(s) for s in test)
                    kappa = a_ - b_ - c_ + d_
                    out["games"] += 1
                    out["kappa_zero"] += int(kappa == 0)
                    out["commutator_flow"] += int(flow)
                    out["mismatch"] += int(flow != (kappa == 0))
                    if kappa != 0:
                        s0 = -(b_ - d_) / kappa
                        if 0 < s0 < 1:
                            out["interior_rest_games"] += 1
                            out["interior_rest_and_commutator"] += int(flow)
    return out


def split_check(rng):
    out = {"tables": 0, "portswap_not_conjugation": 0, "zerosum_J_mismatch": 0, "common_J_mismatch": 0}
    for _ in range(1000):
        M = tuple(F(rng.randint(-3, 3)) for _ in range(4))
        out["tables"] += 1
        if (M[3], M[2], M[1], M[0]) != mul(mul(X, M), X):
            out["portswap_not_conjugation"] += 1
        zs = M[0] == 0 and M[3] == 0 and M[1] + M[2] == 0
        if zs != (mul(J, M) == mul(M, J) and tr(M) == 0):
            out["zerosum_J_mismatch"] += 1
        ci = M[1] == M[2]
        if ci != (add(mul(J, M), mul(M, J)) == sc(tr(M), J)):
            out["common_J_mismatch"] += 1
    return out


def run():
    rng = random.Random(20261210)
    return {"population": population_check(rng), "replicator": replicator_check(),
            "splits": split_check(rng)}


if __name__ == "__main__":
    res = run()
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certs", "commutator.json")
    if "--write" in sys.argv:
        with open(path, "w") as f:
            json.dump(res, f, indent=1, sort_keys=True)
    for k, v in res.items():
        print(k, v)
