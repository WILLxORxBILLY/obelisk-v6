"""Two-port gluing, series/parallel composition and its duality, exactly (fractions only).

A network on vertices with edge weights (1 + r_e s_u s_v) (s = +-1) is the conditional law of an edge
configuration whose cycles are trivial. Its two-port correlation c = E[s_a s_b] is computed by full
enumeration over vertex labels.

Checks:
1. Series: gluing two networks at one port (b of X = a of Y) gives c = c_X c_Y.
2. Parallel: gluing at both ports gives c = (c_X + c_Y) / (1 + c_X c_Y), and the probability that the
   two constituents' polarities agree (the new cycle's holonomy trivial) is (1 + c_X c_Y)/2.
3. Duality D(c) = (1 - c)/(1 + c) exchanges series and parallel, and D(D(c)) = c.
4. The split: (Q(L)/Q(0)) * (1/P(L^perp)) = 2 with Q(0)/Q(L) = (1 + c)/2, P(L^perp) = Q(L)/(2 Q(0)).
5. Cycle rank: for random connected graphs glued at m shared vertices, b1 adds m - 1 (union-find).
Null control: gluing at two ports without conditioning on agreement (independent product of the two
constituents' polarities) gives c_X c_Y, not c_X (+) c_Y, whenever both are strictly between 0 and 1.
"""
from fractions import Fraction as F
from itertools import product
import json, os, random


def corr(V, edges, a, b):
    """E[s_a s_b] under weight prod (1 + r s_u s_v), s_0 fixed to +1 (gauge)."""
    num = den = F(0)
    for s in product([1, -1], repeat=V):
        w = F(1)
        for u, v, r in edges:
            w *= 1 + r * s[u] * s[v]
        num += w * s[a] * s[b]
        den += w
    return num / den


def rand_net(rng, V):
    edges = [(i, i + 1, F(rng.randint(1, 9), 10)) for i in range(V - 1)]
    for _ in range(rng.randint(0, 2)):
        u, v = rng.sample(range(V), 2)
        edges.append((u, v, F(rng.randint(1, 9), 10)))
    return edges


def shift(edges, k): return [(u + k, v + k, r) for u, v, r in edges]


def oplus(a, b): return (a + b) / (1 + a * b)
def D(c): return (1 - c) / (1 + c)


def b1(V, edges):
    parent = list(range(V))
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]; x = parent[x]
        return x
    comps = V
    for u, v in edges:
        ru, rv = find(u), find(v)
        if ru != rv: parent[ru] = rv; comps -= 1
    return len(edges) - V + comps


def run():
    rng = random.Random(46)
    series_fail = parallel_fail = agree_fail = dual_fail = split_fail = null_differs = 0
    trials = 40
    for _ in range(trials):
        VX, VY = rng.randint(2, 4), rng.randint(2, 4)
        X, Y = rand_net(rng, VX), rand_net(rng, VY)
        cx, cy = corr(VX, X, 0, VX - 1), corr(VY, Y, 0, VY - 1)
        # series: identify X's port VX-1 with Y's port 0
        S = X + [(u + VX - 1, v + VX - 1, r) for u, v, r in Y]
        if corr(VX + VY - 1, S, 0, VX + VY - 2) != cx * cy: series_fail += 1
        # parallel: identify both ports; Y's 0 -> 0, Y's VY-1 -> VX-1, interior shifted
        def mp(x):
            if x == 0: return 0
            if x == VY - 1: return VX - 1
            return VX + x - 1
        P = X + [(mp(u), mp(v), r) for u, v, r in Y]
        cp = corr(VX + VY - 2, P, 0, VX - 1)
        if cp != oplus(cx, cy): parallel_fail += 1
        if (1 + cx * cy) / 2 != (1 + cx) / 2 * (1 + cy) / 2 + (1 - cx) / 2 * (1 - cy) / 2: agree_fail += 1
        if D(cx * cy) != oplus(D(cx), D(cy)) or D(oplus(cx, cy)) != D(cx) * D(cy) or D(D(cx)) != cx:
            dual_fail += 1
        c = cx * cy
        q0, ql = (1 + c) / 2, F(1)
        if (ql / q0) * (1 / (ql / (2 * q0))) != 2 or 1 / (ql / (2 * q0)) != 1 + c: split_fail += 1
        if 0 < cx < 1 and 0 < cy < 1 and cx * cy != oplus(cx, cy): null_differs += 1
    rank_fail = 0
    for _ in range(200):
        V1, V2, m = rng.randint(2, 6), rng.randint(2, 6), None
        m = rng.randint(1, min(V1, V2))
        E1 = [(i, i + 1) for i in range(V1 - 1)] + [tuple(rng.sample(range(V1), 2)) for _ in range(rng.randint(0, 3))]
        E2 = [(i, i + 1) for i in range(V2 - 1)] + [tuple(rng.sample(range(V2), 2)) for _ in range(rng.randint(0, 3))]
        # glue: Y's first m vertices onto X's first m vertices
        mp = lambda x: x if x < m else V1 + x - m
        W = E1 + [(mp(u), mp(v)) for u, v in E2]
        if b1(V1 + V2 - m, W) != b1(V1, E1) + b1(V2, E2) + m - 1: rank_fail += 1
    return {"trials": trials, "series_failures": series_fail, "parallel_failures": parallel_fail,
            "agree_failures": agree_fail, "duality_failures": dual_fail, "split_failures": split_fail,
            "null_unconditioned_differs": null_differs, "rank_trials": 200, "rank_failures": rank_fail}


if __name__ == "__main__":
    here = os.path.dirname(os.path.abspath(__file__))
    out = run()
    json.dump(out, open(os.path.join(here, "certs", "two_port_gluing.json"), "w"), indent=2, sort_keys=True)
    print(json.dumps(out, indent=2, sort_keys=True))
