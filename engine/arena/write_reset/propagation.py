"""Exact lossless finite scattering walk. See contract.md for the pre-run forecast."""
import argparse
import hashlib
import json
import sys
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, lcm
from pathlib import Path

from baseline import BASE_PAIRS, basis, contact

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent))
from hosts import HOSTS

N = 4
PAIRS = tuple(combinations(range(N), 2))
SECTORS = range(4)
WRITE_TICKS = 4
RETURN_TICKS = 12


def port_matrix():
    size = len(PAIRS) + N
    columns = []
    for j in range(size):
        v = basis(size, j)
        out, inside = contact(PAIRS, v[:len(PAIRS)], v[len(PAIRS):])
        columns.append(out + inside)
    return list(zip(*columns))


class IntegerRows:
    """A rational operator as integer rows over one common positive denominator."""
    def __init__(self, rows):
        self.den = lcm(*(v.denominator for row in rows for v in row.values()))
        self.rows = [[(j, int(v*self.den)) for j, v in row.items() if v] for row in rows]

    def apply(self, v):
        return [sum(c*v[j] for j, c in row) for row in self.rows]


class Walk:
    def __init__(self, host, delayed):
        self.dwell, self.cells, self.lanes = {}, {}, {}
        self.size = 0

        def slot():
            i = self.size
            self.size += 1
            return i

        sites = [s for s in host.sites if len(s) == 2 or s[0] == 'I']
        medium = set(sites)
        edges = [(s, t, c) for (s, t), c in host.links.items() if s in medium and t in medium]
        cylinder = host.name == 'MatchedCylinder'
        rounded = host.name in ('MatchedCylinder', 'Cone3D', 'Cone3DExactArea')
        coords = {(host.y[s], host.x[s]): s for s in sites}
        self.pads = {}
        for a in SECTORS:
            for pair in PAIRS:
                i, j = pair
                q = (j-i) if delayed else 0
                lane = [slot() for _ in range(2*q+1)]
                self.lanes[a, pair] = lane
                self.cells[a, pair] = lane[q]
        self.exterior_size = self.size
        for a in SECTORS:
            for s in sites:
                self.dwell[a, s] = slot()
            for k in range(N):
                self.pads[a, k] = self.dwell[a, coords[N-1 if cylinder else k, k]]
        ports = {v: [(d, d, Q(1))] for v, d in self.dwell.items()}

        def bond(u, v, c):
            i, j = slot(), slot()
            ports[u].append((i, j, c/host.vol[u[1]]))
            ports[v].append((j, i, c/host.vol[v[1]]))

        for a in SECTORS:
            for s, t, c in edges:
                bond((a,s), (a,t), c)
            if host.name != 'MonotoneNull':
                for s in sites:
                    r = Q(2*host.y[s]+1, 2*N) if rounded else Q(1)
                    bond((a,s), ((a+1) % 4,s), host.vol[s]/(2*N*N*r*r))

        contact_rows = [{i: Q(1)} for i in range(self.size)]
        matrix = port_matrix()
        for a in SECTORS:
            starts = [self.lanes[a,p][0] for p in PAIRS]
            ends = [self.lanes[a,p][-1] for p in PAIRS]
            pads = [self.pads[a,k] for k in range(N)]
            for out, coefficients in zip(ends+pads, matrix):
                contact_rows[out] = dict(zip(starts+pads, coefficients))
            for p in PAIRS:
                lane = self.lanes[a,p]
                for out, incoming in zip(lane, lane[1:]):
                    contact_rows[out] = {incoming: Q(1)}
        self.contact = IntegerRows(contact_rows)

        scatter = [{i: Q(1)} for i in range(self.size)]
        for channels in ports.values():
            norm2 = sum(w*w for _, _, w in channels)
            for i, out, w in channels:
                scatter[out] = {j: 2*w*v/norm2-int(i == j) for j, _, v in channels}
        self.scatter = IntegerRows(scatter)

    def launch(self):
        states = []
        for p in BASE_PAIRS:
            vector = [0]*self.size
            vector[self.cells[0,p]] = 1
            states.append(vector)
        return states

    def advance(self, states, denominator):
        evolved = [self.scatter.apply(self.contact.apply(v)) for v in states]
        denominator *= self.contact.den*self.scatter.den
        divisor = denominator
        for v in evolved:
            divisor = gcd(divisor, *v)
        return [[x//divisor for x in v] for v in evolved], denominator//divisor


def powers(columns, i, j):
    """Numerators of uncentered second moments, common divisor 2*den²."""
    a,b,c,d = (v[i] for v in columns)
    e,f,g,h = (v[j] for v in columns)
    return ((a+b)*(e+f), (c+d)*(g+h)), (a*e+b*f, c*g+d*h)


def name(a, *labels):
    return f'{a}:'+''.join(str(k+1) for k in labels)


def energy(v):
    return sum(x*x for x in v)


def simulate(host, delayed, trace=None):
    walk = Walk(host, delayed)
    states, den = walk.launch(), 1
    for _ in range(WRITE_TICKS):
        states, den = walk.advance(states, den)
    assert all(energy(v) == den*den for v in states)
    # Verify conservation also for the cross terms of the coherent writes.
    for i,j in ((0,1),(2,3)):
        assert sum(x*y for x,y in zip(states[i],states[j])) == 0
    for v in states:
        v[:walk.exterior_size] = [0]*walk.exterior_size
    retained = [Q(energy(v),den*den) for v in states]
    retained_coherent = [Q(energy([x+y for x,y in zip(states[i],states[j])]),2*den*den)
                         for i,j in ((0,1),(2,3))]
    signals = {kind: {w: {} for w in ('coherent','mixture')}
               for kind in ('cell','endpoint','correlation')}
    observations = []
    for a in SECTORS:
        for k in range(N):
            i = walk.pads[a,k]
            observations.append(('endpoint', name(a,k), i,i))
        for p in PAIRS:
            i = walk.cells[a,p]
            observations.append(('cell',name(a,*p),i,i))
            observations.append(('correlation',name(a,*p),walk.pads[a,p[0]],walk.pads[a,p[1]]))
    fingerprint = hashlib.sha256()
    asymmetric = {'coherent': [], 'mixture': []}
    for t in range(RETURN_TICKS+1):
        contrasts = {}
        reflected = {}
        for kind, key, i, j in observations:
            for write,(first,second) in zip(('coherent','mixture'),powers(states,i,j)):
                diff = first-second
                if not delayed and write=='coherent':
                    assert diff==0
                sign = '+' if diff>0 else '-' if diff<0 else '.'
                dest = signals[kind][write]
                dest[key] = dest.get(key,'')+sign
                if kind=='cell':
                    contrasts[write,key] = diff
                first_value, second_value = Q(first,2*den*den), Q(second,2*den*den)
                record = f'{t} {kind} {key} {write} {first_value} {second_value}\n'
                fingerprint.update(record.encode('ascii'))
                if key.startswith('1:'):
                    reflected[kind,key[2:],write] = first,second
                elif key.startswith('3:'):
                    assert reflected[kind,key[2:],write] == (first,second)
                if trace:
                    trace(host.name, delayed, t, kind, key, write, first_value, second_value)
        for write in asymmetric:
            if contrasts[write,'0:12'] != contrasts[write,'0:34']:
                asymmetric[write].append(t)
        if t < RETURN_TICKS:
            states,den = walk.advance(states,den)
    assert [Q(energy(v),den*den) for v in states] == retained
    for k,(i,j) in enumerate(((0,1),(2,3))):
        assert Q(energy([x+y for x,y in zip(states[i],states[j])]),2*den*den)==retained_coherent[k]
    return {'readings_sha256':fingerprint.hexdigest(), 'state_dimension':walk.size,'retained_basis_energies':list(map(str,retained)),
            'retained_coherent_energies':list(map(str,retained_coherent)),
            'unequal_source_sector_12_34_contrast_ticks':asymmetric,'signs':signals}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--trace',choices=[h.__name__ for h in HOSTS],
                        help='emit both exact readings for every observation as TSV')
    parser.add_argument('--certificate',action='store_true',help='emit computed certificate to stdout')
    args=parser.parse_args()
    results={}
    if args.trace:
        print('host','delayed','postreset_tick','instrument','sector:labels','write','I','II',sep='\t')
    for constructor in HOSTS:
        host=constructor(N)
        if args.trace and args.trace != host.name:
            continue
        def trace(*row):
            print(*row,sep='\t')
        results[host.name]={key:simulate(host,delay,trace if args.trace else None)
                            for key,delay in [('instant',False),('flight',True)]}
    if args.trace:
        return
    cert={'evidence':'exact at a stated size','depths':N,'sectors':4,'write_ticks':WRITE_TICKS,
          'return_ticks':RETURN_TICKS,'host_results':results}
    if args.certificate:
        print(json.dumps(cert,indent=2,sort_keys=True))
    elif cert!=json.loads((ROOT/'propagation.json').read_text()):
        raise SystemExit('host, clock or reading differs from the frozen certificate')
    else:
        print('exact at a stated size: all eight hosts, both writes, both clocks, 13 postreset samples')


if __name__=='__main__':
    main()
