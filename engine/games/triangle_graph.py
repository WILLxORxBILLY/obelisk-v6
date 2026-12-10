"""Triangles, stars and linking over every graph of agents on at most five ports, exactly.

Fractions only. Ports are five directions on the line, in circle order: [k : 1] for k = 0..4.
An agent is an edge {a, b} (all 1023 nonempty edge sets of K5). As a traceless element the agent
(p, q) is el = (a, b, c) = (-(p_u q_v + q_u p_v), 2 p_u q_u, -2 p_v q_v)
(Obelisk.Readings.Games.Triangle); the triple number is w(A, B, C) = tr(A [B, C]).

Per graph: the number of triangles, of stars (three agents through one port, sum of C(deg, 3)),
and of pairs of agents that share a port, are linked (resultant < 0, Obelisk.SharedPorts) or are
unlinked (resultant > 0). Against: rest of the half-and-half congestion mix (regular parts), the
least congestion potential (sum of squared loads), and whether the population's three-agent game
is a coboundary. That game: agents X, Y that meet play through every third agent Z that meets
both, T(X, Y) = sum_Z w(X, Y, Z); it is a coboundary when every triangle sum over three agents
is zero.

Checks, all exact:
1. w is 0 on every star and -8 [a,b][b,c][c,a] on every triangle.
2. The population game is a coboundary exactly when the graph has no triangle.
3. Linking changes no rest: adding a payoff read from the contact (shared 1, linked 2,
   unlinked 3) to congestion leaves the replicator field at the half mix and at a test mix unchanged.
Control: a common-interest payoff read from the contact (symmetric) has no zero-sum part on any
graph, so it is never cyclic.
"""
from fractions import Fraction as F
from itertools import combinations, product
import json, os, sys

PORTS = range(5)
DIR = {k: (F(k), F(1)) for k in PORTS}
ALL_EDGES = list(combinations(PORTS, 2))


def br(p, q):
    return p[0] * q[1] - p[1] * q[0]


def el(e):
    p, q = DIR[e[0]], DIR[e[1]]
    return (-(p[0] * q[1] + q[0] * p[1]), 2 * p[0] * q[0], -(2 * p[1] * q[1]))


def comm(A, B):
    return (A[1] * B[2] - A[2] * B[1], 2 * (A[0] * B[1] - A[1] * B[0]), 2 * (A[2] * B[0] - A[0] * B[2]))


def trmul(A, N):
    return 2 * A[0] * N[0] + A[1] * N[2] + A[2] * N[1]


def omega(A, B, C):
    return trmul(A, comm(B, C))


def resultant(E, Fe):
    form = lambda f, w: br(DIR[f[0]], DIR[w]) * br(DIR[f[1]], DIR[w])
    return form(Fe, E[0]) * form(Fe, E[1])


def meet(E, Fe):
    return len(set(E) & set(Fe)) > 0


def degs(edges):
    d = {v: 0 for v in PORTS}
    for a, b in edges:
        d[a] += 1; d[b] += 1
    return d


def comb3(n):
    return n * (n - 1) * (n - 2) // 6


def run():
    stats = {"graphs": 0, "star_nonzero": 0, "triangle_formula_failures": 0,
             "coboundary_mismatch_triangle_free": 0, "linking_changes_field": 0,
             "control_contact_game_cyclic": 0}
    table = {}
    for r in range(1, len(ALL_EDGES) + 1):
        for edges in combinations(ALL_EDGES, r):
            stats["graphs"] += 1
            es = list(edges)
            m = len(es)
            E = [el(e) for e in es]
            eset = set(es)
            d = degs(es)
            tri = sum(1 for a, b, c in combinations(PORTS, 3)
                      if (a, b) in eset and (b, c) in eset and (a, c) in eset)
            stars = sum(comb3(d[v]) for v in PORTS)
            shared = linked = unlinked = 0
            for i, j in combinations(range(m), 2):
                rr = resultant(es[i], es[j])
                if rr == 0: shared += 1
                elif rr < 0: linked += 1
                else: unlinked += 1
            # 1. w on stars and triangles
            for i, j, k in combinations(range(m), 3):
                common = set(es[i]) & set(es[j]) & set(es[k])
                if common and omega(E[i], E[j], E[k]) != 0:
                    stats["star_nonzero"] += 1
            for a, b, c in combinations(PORTS, 3):
                if (a, b) in eset and (b, c) in eset and (a, c) in eset:
                    want = -8 * br(DIR[a], DIR[b]) * br(DIR[b], DIR[c]) * br(DIR[c], DIR[a])
                    got = omega(el((a, b)), el((b, c)), el((c, a)))
                    if got != want:
                        stats["triangle_formula_failures"] += 1
            # 2. the population game
            T = [[F(0)] * m for _ in range(m)]
            for i in range(m):
                for j in range(m):
                    if i != j and meet(es[i], es[j]):
                        T[i][j] = sum((omega(E[i], E[j], E[k]) for k in range(m)
                                       if k not in (i, j) and meet(es[k], es[i]) and meet(es[k], es[j])), F(0))
            cob = all(T[i][j] + T[j][k] + T[k][i] == 0
                      for i in range(m) for j in range(m) for k in range(m))
            if cob != (tri == 0):
                stats["coboundary_mismatch_triangle_free"] += 1
            # 3. linking and the congestion field
            def field(x, extra):
                out = []
                for i, (a, b) in enumerate(es):
                    def ec(v):
                        return sum((x[j] * (v == es[j][0]) + (1 - x[j]) * (v == es[j][1])
                                    for j in range(m) if j != i), F(0))
                    kap = sum((extra(es[i], es[j]) for j in range(m) if j != i), F(0)) if extra else F(0)
                    out.append(x[i] * (1 - x[i]) * ((ec(b) - kap) - (ec(a) - kap)))
                return out
            pay = lambda A, B: (F(1) if resultant(A, B) == 0 else F(2) if resultant(A, B) < 0 else F(3))
            for x in ([F(1, 2)] * m, [F(k + 1, m + 2) for k in range(m)]):
                if field(x, None) != field(x, pay):
                    stats["linking_changes_field"] += 1
            # control: the contact game is common interest, never cyclic
            C = [[pay(es[i], es[j]) for j in range(m)] for i in range(m)]
            if any(C[i][j] != C[j][i] for i in range(m) for j in range(m)):
                stats["control_contact_game_cyclic"] += 1
            rest = all(d[a] == d[b] for a, b in es)
            best = min(sum(n * n for n in [sum(1 for s in sig if s == v) for v in PORTS])
                       for sig in product(*[(a, b) for a, b in es]))
            key = f"triangles={tri} stars={stars} linked={linked}"
            row = table.setdefault(key, {"graphs": 0, "rest": 0, "coboundary": 0, "least_potential": []})
            row["graphs"] += 1
            row["rest"] += int(rest)
            row["coboundary"] += int(cob)
            if best not in row["least_potential"]:
                row["least_potential"].append(best)
                row["least_potential"].sort()
    stats["table"] = table
    return stats


if __name__ == "__main__":
    res = run()
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certs", "triangle_graph.json")
    if "--write" in sys.argv:
        with open(path, "w") as f:
            json.dump(res, f, indent=1, sort_keys=True)
    for k, v in res.items():
        if k != "table":
            print(f"{k}: {v}")
    print("rows:", len(res["table"]))
    for k in sorted(res["table"], key=lambda s: [int(t.split('=')[1]) for t in s.split()])[:12]:
        print(" ", k, res["table"][k])
