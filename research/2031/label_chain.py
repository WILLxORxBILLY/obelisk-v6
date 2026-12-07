"""Exact classification of the exchange experiments. Run with Python and NumPy."""
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations, product
from math import comb

from returned_configuration import A, B, DEPTHS, first_contrast, graph, legal_depths


def components(neighbors):
    labels = [-1] * len(neighbors)
    count = 0
    for v in range(len(labels)):
        if labels[v] != -1:
            continue
        pending = [v]
        labels[v] = count
        while pending:
            for w in neighbors[pending.pop()]:
                if labels[w] == -1:
                    labels[w] = count
                    pending.append(w)
        count += 1
    return labels, count


def product_witness(neighbors, a, b, read):
    """Enumerate every two-factor edge coloring compatible with Cartesian squares."""
    edges = [(v, w) for v, ns in enumerate(neighbors) for w in sorted(ns) if v < w]
    parents = {e: e for e in edges}

    def edge(v, w):
        return (v, w) if v < w else (w, v)

    def root(e):
        while parents[e] != e:
            parents[e] = parents[parents[e]]
            e = parents[e]
        return e

    def join(e, f):
        parents[root(e)] = root(f)

    for v, ns in enumerate(neighbors):
        for w, u in combinations(ns, 2):
            corners = (neighbors[w] & neighbors[u]) - {v} - ns
            if u in neighbors[w]:
                corners = set()
            if len(corners) != 1:
                join(edge(v, w), edge(v, u))
            for z in corners:
                join(edge(v, w), edge(u, z))
                join(edge(v, u), edge(w, z))
    classes = sorted({root(e) for e in edges} - {root(edge(a, b))})
    for choices in product((False, True), repeat=len(classes)):
        first = {c for c, chosen in zip(classes, choices) if chosen}
        if not first:
            continue
        layers = [[set() for _ in neighbors] for _ in range(2)]
        for v, w in edges:
            group = 0 if root((v, w)) in first else 1
            layers[group][v].add(w)
            layers[group][w].add(v)
        x, nx = components(layers[1])
        y, ny = components(layers[0])
        coords = list(zip(x, y))
        if min(nx, ny) <= 1 or nx*ny != len(coords) or len(set(coords)) != len(coords):
            continue
        if x[a] != x[b] or len(set(zip(x, read))) != nx:
            continue
        ex = {edge(x[v], x[w]) for v, w in edges if x[v] != x[w]}
        ey = {edge(y[v], y[w]) for v, w in edges if y[v] != y[w]}
        if all((j in neighbors[i]) == ((x[i] == x[j] and edge(y[i], y[j]) in ey) or
                                      (y[i] == y[j] and edge(x[i], x[j]) in ex))
               for i, j in combinations(range(len(coords)), 2)):
            return nx, ny
    return None


def analyze(labels, ratio):
    states, h = graph(ratio, labels)
    n = len(states)
    a = states.index(labels)
    b = states.index(labels[:-2] + labels[-2:][::-1])
    neighbors = [{j for j, val in enumerate(row) if val} for row in h]
    assert components(neighbors)[1] == 1
    read = tuple(int(s[0] == 3) for s in states)
    u, v = labels[-2:]
    swap = {u: v, v: u}
    index = set(states)
    symmetric = all(tuple(swap.get(z, z) for z in s) in index for s in states)
    split = product_witness(neighbors, a, b, read)
    # Independent walk counts give the first odd commutator matrix element.
    # If the two structural proofs fail, Cayley-Hamilton bounds the search.
    moment = None
    order = None
    if not symmetric and split is None and len(set(read)) > 1:
        left = [[int(i == a) for i in range(n)]]
        right = [[int(i == b) for i in range(n)]]
        for k in range(1, n*n):
            for walks in (left, right):
                walks.append([sum(walks[-1][j] for j in ns) for ns in neighbors])
            if k % 2:
                moment = sum((-1)**j * comb(k,j) *
                             sum(s*t for p,s,t in zip(read,left[k-j],right[j]) if p)
                             for j in range(k+1))
                if moment:
                    order = k
                    break
    return symmetric, split, len(set(read)) == 1, order, moment


def run():
    rows = []
    for labels in combinations(range(3, 15), 6):
        if labels[0] != 3:
            continue
        b = labels[:-2] + labels[-2:][::-1]
        if any(x not in legal_depths(y, 2) for s in (labels,b) for x,y in zip(DEPTHS,s)):
            continue
        rows.append((labels, *analyze(labels, Fraction(2))))
    return rows


def path_walk_certificate():
    """Independent of the permutation graph constructor: independent sets of a path."""
    vertices = [s for s in product((0, 1), repeat=5)
                if all(not (x and y) for x, y in zip(s, s[1:]))]
    neighbors = [[j for j,t in enumerate(vertices) if sum(x != y for x,y in zip(s,t)) == 1]
                 for s in vertices]
    a = vertices.index((0, 0, 0, 0, 0))
    b = vertices.index((0, 0, 0, 0, 1))
    left = [[int(i == a) for i in range(len(vertices))]]
    right = [[int(i == b) for i in range(len(vertices))]]
    moments = []
    for k in range(1, 10):
        for walks in (left, right):
            walks.append([sum(walks[-1][j] for j in ns) for ns in neighbors])
        if k % 2:
            weights = [sum(x*y for x,y,s in zip(left[k-j],right[j],vertices) if s[0] == 0)
                       for j in range(k+1)]
            moments.append(sum((-1)**j * comb(k,j) * w for j,w in enumerate(weights)))
    assert moments == [0, 0, 0, 0, -945]
    print('path model, order-nine walk counts:', weights)


def unlabelled_gate_test(labels, ratio):
    """Effect of a legal site swap on the Boolean availability of other site swaps."""
    states, _ = graph(ratio, labels)
    legal = set(states)
    pairs = list(combinations(range(len(labels)), 2))

    def exchange(s, e):
        i,j = e
        t = list(s)
        t[i],t[j] = t[j],t[i]
        return tuple(t)

    arrows = {e: set() for e in pairs}
    receiver_moves = set()
    for s in states:
        for e in pairs:
            t = exchange(s, e)
            if t not in legal:
                continue
            if (s[0] == 3) != (t[0] == 3):
                receiver_moves.add(e)
            for f in pairs:
                if (exchange(s,f) in legal) != (exchange(t,f) in legal):
                    arrows[e].add(f)
    reached = {(4, 5)}
    pending = deque(reached)
    while pending:
        for f in arrows[pending.popleft()] - reached:
            reached.add(f)
            pending.append(f)
    return reached, receiver_moves


def verify():
    rows = run()
    counts = Counter((s, bool(p), c, k) for _,s,p,c,k,_ in rows)
    assert sum(counts.values()) == 294
    assert counts == {(True,True,False,None):114, (True,True,True,None):48,
                      (True,False,True,None):48, (False,True,True,None):28,
                      (False,True,False,None):24, (False,False,True,None):16,
                      (False,False,False,9):16}
    exceptions = {l for l,s,p,c,k,_ in rows if not s and p is None and k is None}
    assert exceptions == {(3,d,7,8,u,v) for d,u,v in product((5,6),(9,10),range(11,15))}
    assert all(len(graph(2,l)[0]) == 5 for l in exceptions)
    count64 = 0
    for l,s,p,c,k,m in rows:
        raw_equal, varying, exact_order = first_contrast(l, Fraction(2))
        assert varying == (not c) and exact_order == k
        if not raw_equal and varying:
            count64 += 1
            assert (k is not None) == (l[2] in (5,6) and l[3] == 8)
            assert (k == 9 and m == -945) or (k is None and p is not None)
    assert count64 == 64
    print('counts (sector symmetry, product, constant, first order):', counts)
    print('unexplained by symmetry or product:', sorted(exceptions))
    for r in sorted({Fraction(y,x) for x in DEPTHS for y in A if Fraction(y,x)>=Fraction(8,5)}):
        s,p,c,k,m = analyze(A,r)
        assert k == first_contrast(A,r)[2]
        assert (s or p is not None) == (k is None)
        print('ratio:', r, 'symmetry:', s, 'split:', p, 'first order:', k, 'moment:', m)
    assert analyze(A,None) == analyze(A,Fraction(11,2))
    reached, receivers = unlabelled_gate_test(A,Fraction(9,4))
    assert reached == {(4,5),(2,4)} and receivers == {(0,1)}
    path_walk_certificate()


if __name__ == '__main__':
    verify()
