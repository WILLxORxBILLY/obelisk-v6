"""Exact finite-volume energies and continuum references for fixed macroscopic drives."""
import argparse
import json
import sys
from collections import defaultdict
from fractions import Fraction as Q
from math import comb
from pathlib import Path

from ranks import HOSTS, heat_rows

ROOT = Path(__file__).resolve().parent

SIZES = (8, 16, 32, 64)
DRIVES = ('sum', 'product', 'radial')


def drive(x, y):
    def a(z):
        return z**2*(1-z**2)**2
    u, v = a(x), a(y)
    return u+v, u*v, max(0, 1-x*x-y*y)**6


def energies(host, samples):
    fibers, rows = heat_rows(host)
    n2 = host.n**2
    visible, hidden = [Q(0)]*3, [Q(0)]*3
    for sites in fibers.values():
        masses = [host.vol[s]/n2 for s in sites]
        volume = sum(masses)
        rates = [[n2*sum(weight*samples[j][k] for j,weight in rows[s].items())
                  for s in sites] for k in range(3)]
        for k, derivatives in enumerate(rates):
            mean = sum(m*v for m,v in zip(masses,derivatives))/volume
            visible[k] += volume*mean**2
            hidden[k] += sum(m*(v-mean)**2 for m,v in zip(masses,derivatives))
    return {name: pack(h,v) for name,h,v in zip(DRIVES,hidden,visible)}


def pack(h, v):
    return {'hidden':str(h), 'visible':str(v), 'ratio':str(h/v) if v else None}


# Sparse polynomials keyed by ordinary x,y exponents. Integration and division
# below are exact, including the removable x+y denominator at the apex.
def add(*polys):
    out = defaultdict(int)
    for p in polys:
        for ij, c in p.items():
            out[ij] += c
    return {ij:c for ij,c in out.items() if c}


def multiply(p, q):
    out = defaultdict(int)
    for (i,j),a in p.items():
        for (k,l),b in q.items():
            out[i+k,j+l] += a*b
    return {ij:c for ij,c in out.items() if c}


def derivative(p, axis):
    out = {}
    for ij,c in p.items():
        e = list(ij)
        if e[axis]:
            c *= e[axis]
            e[axis] -= 1
            out[tuple(e)] = c
    return out


def divide_coordinate(p, axis):
    assert all(ij[axis] >= 1 for ij in p)
    return {(i-int(axis==0), j-int(axis==1)):c for (i,j),c in p.items()}


def divide_sum(p):
    out = defaultdict(int)
    for (i,j),c in p.items():
        for k in range(i):
            out[i-1-k,j+k] += c*(-1)**k
    q = add(out)
    assert multiply(q,{(1,0):1,(0,1):1}) == p
    return q


def integrate_triangle(p):
    return sum(Q(c,(i+1)*(i+j+2)) for (i,j),c in p.items())


def continuum():
    ax = {(2,0):1,(4,0):-2,(6,0):1}
    ay = {(j,i):c for (i,j),c in ax.items()}
    result = {}
    for name, f in [('sum',add(ax,ay)),('product',multiply(ax,ay))]:
        fx, fy = derivative(f,0), derivative(f,1)
        dx, dy = divide_coordinate(fx,0), divide_coordinate(fy,1)
        diff = add(dy,{ij:-c for ij,c in dx.items()})
        mean = add(derivative(fx,0),derivative(fy,1),divide_sum(add(fx,fy)))
        h = integrate_triangle(multiply({(1,1):1},multiply(diff,divide_sum(diff))))
        v = integrate_triangle(multiply({(1,0):1,(0,1):1},multiply(mean,mean)))
        assert h > 0 and v > 0
        result[name] = pack(h,v)
    # Radial control, s=x²+y²<1: M=6φ'+4sφ''. Angular integral of cos+sin is 1.
    phi = [(-1)**j*comb(6,j) for j in range(7)]
    m = [j*(6+4*(j-1))*phi[j] for j in range(1,7)]
    v = sum(Q(a*b,2*(i+j)+3) for i,a in enumerate(m) for j,b in enumerate(m))
    result['radial'] = pack(Q(0),v)
    return result


def run():
    limits = continuum()
    meshes = {}
    for n in SIZES:
        mid = [Q(2*i+1,2*n) for i in range(n)]
        samples = {(i,j):drive(mid[i],mid[j]) for j in range(n) for i in range(j+1)}
        mesh = {}
        for make in HOSTS:
            host = make(n)
            mesh[host.name] = energies(host,samples)
        assert all(mesh['FlatMeridian'][d]['hidden'] == '0' for d in DRIVES)
        # Splitting a diagonal changes its hidden variance but leaves total mass
        # and total flux unchanged. The cylinder uses the unsplit diagonal.
        for d in DRIVES:
            assert len({mesh[h][d]['visible'] for h in
                        ('Cone3D','Cone3DExactArea','MatchedCylinder')}) == 1
        meshes[str(n)] = mesh
    for host in ('Cone3D','Cone3DExactArea','MatchedCylinder'):
        for d in DRIVES:
            target = Q(limits[d]['ratio'])
            errors = [abs(Q(meshes[str(n)][host][d]['ratio'])-target) for n in SIZES]
            assert errors[-1] < errors[0], (host,d,errors)
    return {'continuum':limits,'meshes':meshes}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--emit',action='store_true')
    args = parser.parse_args()
    values = run()
    if args.emit:
        print(json.dumps(values,indent=2,sort_keys=True))
    elif values != json.loads((ROOT/'smooth.json').read_text()):
        sys.exit('smooth-drive energies differ from certificate')
    else:
        print('Exact H, V and H/V reproduce on eight hosts and four meshes; continuum integrals verified.')
