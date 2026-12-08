"""Exact native-row and square-face checks for the equal-half finite-grid proof."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations

from ranks import heat_rows
from hosts import Cone3D


def check(n):
    host = Cone3D(n)
    fibers, heat = heat_rows(host)
    q = [Q(1, 2*i+1) for i in range(n)]
    edges = {}
    lap = defaultdict(lambda: defaultdict(Q))

    def bond(a, b, weight):
        edges[a,b] = weight
        for u,v in ((a,b),(b,a)):
            lap[u][u] += weight
            lap[u][v] -= weight

    for i,j in fibers:
        parity = (-1)**(i+j)
        if j+1 < n:
            bond((i,j), (i,j+1), -parity/q[i])
        if i < j:
            bond((i,j), (i+1,j), parity/q[j])
    for i,j in fibers:
        ext, inner = heat['E',j,i], heat['I',i,j]
        scale = Q((-1)**(i+j), 2 if i==j else 1)/(q[i]*q[j])
        native = {v:scale*(ext.get(v,0)-inner.get(v,0)) for v in ext.keys() | inner.keys()}
        row = lap[i,j]
        assert all(native.get(v,0)==row.get(v,0) for v in row.keys() | native.keys())

    faces = list(combinations(range(n-1),2))
    assert len(faces) == len(edges)-len(fibers)+1
    incident = defaultdict(list)
    for i,j in faces:
        cycle = [(i,j),(i+1,j),(i+1,j+1),(i,j+1),(i,j)]
        for a,b in zip(cycle,cycle[1:]):
            edge = tuple(sorted((a,b)))
            incident[edge].append(((i,j),1 if a<b else -1))
    matrix = defaultdict(Q)
    for edge, uses in incident.items():
        for f,orientation in uses:
            for g,other in uses:
                matrix[f,g] += (-1)**sum(f)*orientation*other/edges[edge]
    for (i,j) in faces:
        f = (i,j)
        diagonal = q[i+1]-q[i]-q[j+1]+q[j]
        assert matrix[f,f] == diagonal < 0
    for (f,g),value in matrix.items():
        if f != g:
            assert value == -matrix[g,f]
    if n == 2:
        assert len(edges) == 2 and not faces
    if n == 3:
        assert matrix[(0,1),(0,1)] == -Q(8,15)


if __name__ == '__main__':
    for bins in range(2,13):
        check(bins)
    print('All native paired rows and signed face identities reproduce exactly at n=2..12.')
