"""Congestion on ports over every graph of agents on at most five ports, exactly.

Fractions only. Ports are 0..4; an agent is an edge {a, b}; a population is a set of edges (all
1023 nonempty edge sets of the complete graph K5, so every simple graph on at most five ports).
Each agent uses one of its two ports and pays the number of agents on that port.

Checks, all exact:
1. Rosenthal: for every pure profile and every single move, the change of
   pot = sum over ports of load^2 is twice the mover's change of cost.
2. The half-and-half mix at every agent is a rest point of the replicator field exactly when
   every agent joins two ports of equal degree, exactly when every connected part is regular.
3. Linearisation at the half-and-half mix (computed from the field by exact difference
   quotients; the field is affine in every other agent's share) equals -(1/4)(M^T M - 2 I), M the
   signed incidence matrix. On a rest graph: if some part has a cycle, a cycle vector v has
   J v = v / 2 (the mix breaks along it); if the graph is a matching, J = 0 (neutral). The mix is
   never asymptotically stable.
4. Pure equilibria and potential minimisers, and the agents that use the same port in every
   minimiser (forced).
Null control: coordination on ports (pay minus the load). The rest set at the half mix is the
same, and the linearisation changes sign, so cycles become stable directions: the breaking comes
from congestion, not from incidence alone.
"""
from fractions import Fraction as F
from itertools import combinations, product
import json, os, sys

PORTS = range(5)
ALL_EDGES = list(combinations(PORTS, 2))
HALF = F(1, 2)


def degs(edges):
    d = {v: 0 for v in PORTS}
    for a, b in edges:
        d[a] += 1; d[b] += 1
    return d


def components(edges):
    parent = {v: v for v in PORTS}
    def find(v):
        while parent[v] != v:
            v = parent[v]
        return v
    for a, b in edges:
        parent[find(a)] = find(b)
    comps = {}
    for v in PORTS:
        comps.setdefault(find(v), set()).add(v)
    return [c for c in comps.values()]


def regular_parts(edges):
    d = degs(edges)
    for c in components(edges):
        used = [v for v in c if d[v] > 0]
        if len({d[v] for v in used}) > 1:
            return False
    return True


def ecost(edges, x, i, v):
    s = F(0)
    for j, (a, b) in enumerate(edges):
        if j != i:
            s += x[j] * (v == a) + (1 - x[j]) * (v == b)
    return s


def rep(edges, x, sign=1):
    out = []
    for i, (a, b) in enumerate(edges):
        d = ecost(edges, x, i, b) - ecost(edges, x, i, a)
        out.append(x[i] * (1 - x[i]) * sign * d)
    return out


def pot(edges, sigma):
    load = {v: 0 for v in PORTS}
    for s in sigma:
        load[s] += 1
    return sum(n * n for n in load.values()), load


def cycle_vector(edges):
    """A nonzero circulation (signed cycle) if the graph has a cycle, else None."""
    adj = {v: [] for v in PORTS}
    for j, (a, b) in enumerate(edges):
        adj[a].append((b, j, 1)); adj[b].append((a, j, -1))
    parent = {}
    for root in PORTS:
        if root in parent:
            continue
        parent[root] = None
        stack = [root]
        while stack:
            u = stack.pop()
            for w, j, sgn in adj[u]:
                if parent[u] is not None and parent[u][1] == j:
                    continue
                if w in parent:
                    # cycle: path u -> root ... w, plus edge j
                    y = [F(0)] * len(edges)
                    y[j] = F(sgn)          # traverse u -> w
                    # walk from w back to the meeting point, and from u back
                    def path(z):
                        p = [z]
                        while parent[p[-1]] is not None:
                            p.append(parent[p[-1]][0])
                        return p
                    pw, pu = path(w), path(u)
                    common = next(z for z in pw if z in pu)
                    # from w up to common: edges traversed w->parent
                    z = w
                    while z != common:
                        pz, jz = parent[z]
                        a, b = edges[jz]
                        y[jz] += F(1) if (a == z and b == pz) else F(-1)
                        z = pz
                    z = u
                    while z != common:
                        pz, jz = parent[z]
                        a, b = edges[jz]
                        y[jz] += F(1) if (a == pz and b == z) else F(-1)
                        z = pz
                    return y
                parent[w] = (u, j)
                stack.append(w)
    return None


def run():
    stats = {"graphs": 0, "rosenthal_moves_checked": 0, "rosenthal_failures": 0,
             "rest_mismatch_equal_degree": 0, "rest_mismatch_regular_parts": 0,
             "rest_graphs": 0, "rest_graphs_breaking_along_a_cycle": 0, "rest_graphs_neutral_matching": 0,
             "rest_graphs_stable": 0, "linearisation_mismatches": 0, "cycle_vector_failures": 0,
             "null_coordination_cycle_directions_stable": 0, "graphs_with_a_forced_agent": 0}
    forced_examples = []
    for r in range(1, len(ALL_EDGES) + 1):
        for edges in combinations(ALL_EDGES, r):
            stats["graphs"] += 1
            m = len(edges)
            # 1. Rosenthal
            best, minimisers = None, []
            for sigma in product(*[(a, b) for a, b in edges]):
                P0, load = pot(edges, sigma)
                if best is None or P0 < best:
                    best, minimisers = P0, [sigma]
                elif P0 == best:
                    minimisers.append(sigma)
                for k, (a, b) in enumerate(edges):
                    w = b if sigma[k] == a else a
                    s2 = list(sigma); s2[k] = w
                    P1, load1 = pot(edges, s2)
                    dc = load1[w] - load[sigma[k]]
                    stats["rosenthal_moves_checked"] += 1
                    if P1 - P0 != 2 * dc:
                        stats["rosenthal_failures"] += 1
            forced = [k for k in range(m) if len({s[k] for s in minimisers}) == 1]
            if forced:
                stats["graphs_with_a_forced_agent"] += 1
                if len(forced_examples) < 6:
                    forced_examples.append({"edges": [list(e) for e in edges],
                                            "forced_agents": forced,
                                            "minimisers": len(minimisers)})
            # 2. rest at half
            x = [HALF] * m
            at_rest = all(v == 0 for v in rep(edges, x))
            d = degs(edges)
            eq_deg = all(d[a] == d[b] for a, b in edges)
            if at_rest != eq_deg:
                stats["rest_mismatch_equal_degree"] += 1
            if eq_deg != regular_parts(edges):
                stats["rest_mismatch_regular_parts"] += 1
            if not at_rest:
                continue
            stats["rest_graphs"] += 1
            # 3. linearisation
            t = F(1, 7)
            f0 = rep(edges, x)
            J = [[F(0)] * m for _ in range(m)]
            for j in range(m):
                xj = list(x); xj[j] += t
                fj = rep(edges, xj)
                for i in range(m):
                    J[i][j] = (fj[i] - f0[i]) / t
            for i, (a, b) in enumerate(edges):
                for j, (c, e) in enumerate(edges):
                    dot = (a == c) - (a == e) - (b == c) + (b == e)
                    want = -F(1, 4) * (dot - (2 if i == j else 0))
                    if J[i][j] != want:
                        stats["linearisation_mismatches"] += 1
            y = cycle_vector(edges)
            if y is None:
                if all(J[i][j] == 0 for i in range(m) for j in range(m)):
                    stats["rest_graphs_neutral_matching"] += 1
                else:
                    stats["rest_graphs_stable"] += 1
            else:
                Jy = [sum(J[i][j] * y[j] for j in range(m)) for i in range(m)]
                if Jy == [yi / 2 for yi in y]:
                    stats["rest_graphs_breaking_along_a_cycle"] += 1
                else:
                    stats["cycle_vector_failures"] += 1
                # null control: coordination flips the sign
                g0 = rep(edges, x, -1)
                Jn = []
                for j in range(m):
                    xj = list(x); xj[j] += t
                    gj = rep(edges, xj, -1)
                    Jn.append([(gj[i] - g0[i]) / t for i in range(m)])
                Jny = [sum(Jn[j][i] * y[j] for j in range(m)) for i in range(m)]
                if Jny == [-yi / 2 for yi in y]:
                    stats["null_coordination_cycle_directions_stable"] += 1
    stats["forced_examples"] = forced_examples
    return stats


if __name__ == "__main__":
    res = run()
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certs", "port_graph.json")
    if "--write" in sys.argv:
        with open(path, "w") as f:
            json.dump(res, f, indent=1, sort_keys=True)
    for k, v in res.items():
        print(f"{k}: {v}")
