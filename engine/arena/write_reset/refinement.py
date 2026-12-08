"""Rigorous dyadic enclosures of the fixed-aperture blind quartets. Standard library."""
import argparse
import json
import shutil
import sys
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, isqrt, lcm
from pathlib import Path

from baseline import BASE_PAIRS, solve
from blind import TEMPORAL, SPATIAL, observations
from propagation import HOSTS, PAIRS

ROOT = Path(__file__).resolve().parent
SIZES = (4, 8, 16, 32)
OBSERVATIONS = tuple(dict.fromkeys(TEMPORAL + SPATIAL))
BRACKETS = tuple(combinations(range(4), 2))
REVERSIBLE = {'FlatMeridian', 'MatchedCylinder', 'OrderedTable', 'OrderedTableHalfDiagonal'}


def product(a, b):
    ends = [x*y for x in a for y in b]
    return min(ends), max(ends)


def bracket(a, b):
    plus, minus = product(a[0], b[1]), product(a[1], b[0])
    return plus[0]-minus[1], plus[1]-minus[0]


def contains_zero(bounds):
    return bounds[0] <= 0 <= bounds[1]


def decimal_box(bounds, digits=10):
    """Common decimal exponent, outward-rounded integer endpoints (no logs/floats)."""
    m = max(abs(x) for x in bounds)
    if not m:
        return [0, 0, 0]
    exponent = len(str(m.numerator))-len(str(m.denominator))
    if m < Q(10)**exponent:
        exponent -= 1
    exponent -= digits-1
    lo, hi = (x / Q(10)**exponent for x in bounds)
    return [lo.numerator//lo.denominator, -((-hi.numerator)//hi.denominator), exponent]


def pad_contact(k):
    """Cayley of the ten-mode original generator with physical step scaled by 1/k."""
    dim = len(PAIRS)+4
    half = Q(1, 2*k)
    a = [[Q(0)]*dim for _ in range(dim)]
    for j, pair in enumerate(PAIRS):
        for i in pair:
            a[j][6+i], a[6+i][j] = -half, half
    minus = [[int(i == j)-x for j, x in enumerate(row)] for i, row in enumerate(a)]
    columns = [solve(minus, [int(i == j)+a[i][j] for i in range(dim)]) for j in range(dim)]
    matrix = list(zip(*columns))
    assert all(sum(x*y for x, y in zip(p, q)) == int(i == j)
               for i, p in enumerate(matrix) for j, q in enumerate(matrix))
    den = lcm(*(x.denominator for row in matrix for x in row))
    return [[int(x*den) for x in row] for row in matrix], den


class Mesh:
    def __init__(self, host):
        n = self.n = host.n
        self.k = n//4
        self.contact, self.contact_den = pad_contact(self.k)
        sites = [s for s in host.sites if len(s) == 2 or s[0] == 'I']
        coords = {s: (host.y[s], host.x[s]) for s in sites}
        cyl = host.name == 'MatchedCylinder'
        rounded = cyl or host.name in {'Cone3D', 'Cone3DExactArea'}
        nodes = {(a, *coords[s]): a*len(sites)+i for a in range(4) for i, s in enumerate(sites)}
        self.groups = [[[nodes[a, n-1 if cyl else j, j] for j in range(g*self.k, (g+1)*self.k)]
                        for g in range(4)] for a in range(4)]
        ports = [[(i, i, Q(1))] for i in range(len(nodes))]
        self.size = len(ports)
        edges = {}

        def bond(u, v, conductance, su, sv):
            i = self.size
            self.size += 2
            ports[nodes[u]].append((i, i+1, conductance/host.vol[su]))
            ports[nodes[v]].append((i+1, i, conductance/host.vol[sv]))
            if host.name in REVERSIBLE:
                edges[u,v] = conductance/host.vol[su]
                edges[v,u] = conductance/host.vol[sv]

        for a in range(4):
            for (s, t), c in host.links.items():
                if s in coords and t in coords:
                    bond((a,*coords[s]), (a,*coords[t]), c, s, t)
            if host.name != 'MonotoneNull':
                for s, coord in coords.items():
                    r = Q(2*coord[0]+1, 2*n) if rounded else Q(1)
                    bond((a,*coord), ((a+1)%4,*coord), host.vol[s]/(2*n*n*r*r), s, s)

        if host.name in REVERSIBLE:
            def reverse(node):
                a, i, j = node
                return (a, i, n-1-j) if cyl else (a, n-1-j, n-1-i)
            # This permutation also exchanges aperture 1 with 4, and 2 with 3.
            for (u,v), weight in edges.items():
                assert edges[reverse(u),reverse(v)] == weight
            for (a,i,j), idx in nodes.items():
                if idx in self.groups[a][j//self.k]:
                    assert nodes[reverse((a,i,j))] in self.groups[a][3-j//self.k]
        self.scatters = []
        for channels in ports:
            den = lcm(*(v.denominator for _, _, v in channels))
            weights = [int(v*den) for _, _, v in channels]
            common = gcd(*weights)
            weights = [v//common for v in weights]
            self.scatters.append((tuple(i for i, _, _ in channels), tuple(j for _, j, _ in channels),
                                  weights, sum(v*v for v in weights)))

    def tick(self, exterior, inside):
        # Internal variable = sqrt(k) times normalized energy amplitude. Thus the
        # mode read is the *arithmetic mean*; writing adds the same change at all k sites.
        k = self.k
        divisor = self.contact_den*k
        for a, groups in enumerate(self.groups):
            start = 6*a
            sums = [sum(inside[i] for i in group) for group in groups]
            inputs = [v*k for v in exterior[start:start+6]] + sums
            numerators = [sum(v*x for v, x in zip(row, inputs)) for row in self.contact]
            exterior[start:start+6] = [x//divisor for x in numerators[:6]]
            for group, total, result in zip(groups, sums, numerators[6:]):
                increment = (result - total*self.contact_den)//divisor
                for i in group:
                    inside[i] += increment
        output = [0]*self.size
        for sources, dests, weights, norm2 in self.scatters:
            dot2 = 2*sum(w*inside[i] for w, i in zip(weights, sources))
            for i, j, w in zip(sources, dests, weights):
                output[j] = w*dot2//norm2 - inside[i]
        return output

    def sample(self, bits):
        scale = 1 << bits
        output = {key: [] for key in OBSERVATIONS}
        # Both maps are isometries in ||(e,z)||²=||e||²+||z||²/k.
        # Each floors each output coordinate at most once. Reset is a contraction.
        stride = 2*(isqrt(self.size+24)+1)
        for write in BASE_PAIRS:
            exterior = [0]*24
            exterior[PAIRS.index(write)] = scale
            inner = [0]*self.size
            for t in range(1, 2*self.n+1):
                inner = self.tick(exterior, inner)
                if t == self.n:
                    exterior = [0]*24
                s = t-self.n
                if s <= 0 or s % self.k:
                    continue
                for key in OBSERVATIONS:
                    read_tick, receiver = key
                    if s != read_tick*self.k:
                        continue
                    a, pair = receiver.split(':')
                    index = 6*int(a)+PAIRS.index(tuple(int(d)-1 for d in pair))
                    center = abs(exterior[index])
                    error = t*stride
                    # Component magnitude cannot exceed one for a unit trial.
                    low = max(0, center-error)
                    high = min(scale, center+error)
                    assert low <= high
                    output[key].append((Q(low**2, scale**2), Q(high**2, scale**2)))
        return {key: [tuple((x+y)/2 for x,y in zip(trials[j],trials[j+1])) for j in (0,2)]
                for key, trials in output.items()}


def classify(rows, symmetry):
    determinants = {}
    zero_rows = set()
    if symmetry == 'AA00':
        zero_rows = {2,3}
    uncertain = False
    for i, row in enumerate(rows):
        if i in zero_rows:
            assert all(contains_zero(x) for x in row)
        elif all(contains_zero(x) for x in row):
            uncertain = True
    for i, j in BRACKETS:
        value = bracket(rows[i], rows[j])
        if symmetry and (i in zero_rows or j in zero_rows or symmetry[i] == symmetry[j]):
            assert contains_zero(value)
            value = (Q(0), Q(0))
        elif contains_zero(value):
            uncertain = True
        determinants[f'{i+1}{j+1}'] = value
    numerator = product(determinants['13'], determinants['24'])
    denom = product(determinants['14'], determinants['23'])
    cross = None
    if not uncertain and not symmetry and not contains_zero(denom):
        cross = product(numerator, (1/denom[1], 1/denom[0]))
    # |P_i/(P_i+Q_i) - P_j/(P_j+Q_j)| separates dim rows from close rays.
    gaps = []
    for i, j in BRACKETS:
        if i in zero_rows or j in zero_rows:
            continue
        sums = [tuple(map(sum, zip(*rows[h]))) for h in (i, j)]
        divisor = product(*sums)
        if contains_zero(divisor):
            continue
        lo, hi = determinants[f'{i+1}{j+1}']
        absolute = (max(0, lo, -hi), max(abs(lo), abs(hi)))
        gaps.append(product(absolute, (1/divisor[1], 1/divisor[0])))
    min_gap = None if uncertain or not gaps else decimal_box(tuple(map(min, zip(*gaps))))
    return {'min_ray_gap': min_gap, 'pattern': 'uncertain' if uncertain else symmetry or 'ABCD',
            'brackets': {key:decimal_box(v) for key,v in determinants.items()},
            'cross': None if cross is None else decimal_box(cross)}, uncertain


def evaluate(host):
    mesh = Mesh(host)
    exact = observations(host) if host.n == 4 else None
    for bits in (128,256,512):
        rows = mesh.sample(bits)
        if exact:
            for key, powers in exact.items():
                assert all(lo <= value <= hi for (lo,hi),value in zip(rows[key],powers))
        result = {}
        unresolved = False
        for kind, keys in [('temporal',TEMPORAL),('spatial',SPATIAL)]:
            symmetry = None
            if host.name == 'MonotoneNull':
                # Disconnected interior: sector 1 stays zero. In sector 0 swapping
                # labels within the opposite endpoint pair exchanges the two mixtures.
                symmetry = 'AAAA' if kind == 'temporal' else 'AA00'
            elif kind == 'spatial' and host.name in REVERSIBLE:
                symmetry = 'AABB'
            result[kind], uncertain = classify([rows[key] for key in keys], symmetry)
            unresolved |= uncertain
        if not unresolved:
            break
    return {'bits': bits, **result}


def run(sizes):
    results = {}
    for n in sizes:
        if n == 32:
            free = shutil.disk_usage(ROOT).free
            print(f'Before N=32: {free//(1024**2)} MiB free; no trajectory files.',file=sys.stderr,flush=True)
        results[str(n)] = {make.__name__: evaluate(make(n)) for make in HOSTS}
    return results


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--certificate', action='store_true', help='emit the computed enclosures')
    p.add_argument('--size', type=int, choices=SIZES, action='append', help='restrict to named meshes')
    args = p.parse_args()
    actual = run(args.size or SIZES)
    if args.certificate:
        print(json.dumps(actual,indent=2,sort_keys=True))
    else:
        expected = json.loads((ROOT/'refinement.json').read_text())
        if actual != {n:expected[n] for n in actual}:
            raise SystemExit('refinement enclosures differ from the certificate')
        print(f'certified both blind quartets on eight hosts at N={",".join(actual)}')


if __name__ == '__main__':
    main()
