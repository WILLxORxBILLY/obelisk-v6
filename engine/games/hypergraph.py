"""Congestion on hypergraphs of agents, exactly.

Fractions only. Ports 0..4; an agent is a set of 2 or 3 ports (a hyperedge; at the rung n = 3 an
agent has three ports); a population is a collection of at most four distinct agents (6195
populations). Each agent uses one of its ports and pays the number of agents on that port.

Checks:
1. Rosenthal: every single move changes sum_v load(v)^2 by twice the mover's change of cost.
2. The uniform mix (each agent on each of its k ports with chance 1/k) rests, meaning every agent
   is indifferent among its ports, exactly when the ports of every agent have the same weighted
   degree w(v) = sum over agents j wired to v of 1/k_j.
3. The pairwise graph of agents loses information: three agents through one port and three agents
   sharing ports pairwise have the same pairwise relation, and their triple numbers are 0 and
   -8 [a,b][b,c][c,a] (nonzero), for every choice of distinct ports among the directions [k : 1].
"""
from fractions import Fraction as F
from itertools import combinations, product, permutations
import json, os, sys

PORTS = range(5)
AGENTS = [frozenset(c) for k in (2, 3) for c in combinations(PORTS, k)]


def run():
    st = {"populations": 0, "rosenthal_moves": 0, "rosenthal_failures": 0, "rest_mismatch": 0,
          "uniform_rest": 0, "with_three_port_agents": 0, "config_checks": 0, "config_failures": 0}
    for r in range(1, 5):
        for pop in combinations(AGENTS, r):
            st["populations"] += 1
            if any(len(a) == 3 for a in pop):
                st["with_three_port_agents"] += 1
            agents = [sorted(a) for a in pop]
            for sigma in product(*agents):
                load = {v: 0 for v in PORTS}
                for s in sigma:
                    load[s] += 1
                P0 = sum(n * n for n in load.values())
                for k, ports in enumerate(agents):
                    for w in ports:
                        if w == sigma[k]:
                            continue
                        l1 = dict(load); l1[sigma[k]] -= 1; l1[w] += 1
                        P1 = sum(n * n for n in l1.values())
                        st["rosenthal_moves"] += 1
                        if P1 - P0 != 2 * (l1[w] - load[sigma[k]]):
                            st["rosenthal_failures"] += 1
            wdeg = {v: sum(F(1, len(a)) for a in agents if v in a) for v in PORTS}
            def ucost(i, v):
                return sum((F(1, len(a)) for j, a in enumerate(agents) if j != i and v in a), F(0))
            rests = all(len({ucost(i, v) for v in a}) == 1 for i, a in enumerate(agents))
            equal_w = all(len({wdeg[v] for v in a}) == 1 for a in agents)
            st["uniform_rest"] += int(rests)
            if rests != equal_w:
                st["rest_mismatch"] += 1
    # configurations I and II
    D = {k: (F(k), F(1)) for k in PORTS}
    def br(p, q): return p[0] * q[1] - p[1] * q[0]
    def el(p, q): return (-(p[0] * q[1] + q[0] * p[1]), 2 * p[0] * q[0], -(2 * p[1] * q[1]))
    def comm(A, B): return (A[1] * B[2] - A[2] * B[1], 2 * (A[0] * B[1] - A[1] * B[0]), 2 * (A[2] * B[0] - A[0] * B[2]))
    def trip(A, B, C):
        N = comm(B, C); return 2 * A[0] * N[0] + A[1] * N[2] + A[2] * N[1]
    def meets(x, y): return len(set(x) & set(y)) > 0
    for a, b, c, d in permutations(PORTS, 4):
        one = [(a, b), (a, c), (a, d)]
        two = [(a, b), (b, c), (c, a)]
        st["config_checks"] += 1
        same_pairs = all(meets(x, y) for x, y in combinations(one, 2)) and all(meets(x, y) for x, y in combinations(two, 2))
        t1 = trip(el(D[a], D[b]), el(D[a], D[c]), el(D[a], D[d]))
        t2 = trip(el(D[a], D[b]), el(D[b], D[c]), el(D[c], D[a]))
        want = -8 * br(D[a], D[b]) * br(D[b], D[c]) * br(D[c], D[a])
        if not (same_pairs and t1 == 0 and t2 == want and t2 != 0):
            st["config_failures"] += 1
    return st


if __name__ == "__main__":
    res = run()
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certs", "hypergraph.json")
    if "--write" in sys.argv:
        with open(path, "w") as f:
            json.dump(res, f, indent=1, sort_keys=True)
    for k, v in res.items():
        print(k, v)
