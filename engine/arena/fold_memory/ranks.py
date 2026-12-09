"""Certify the leakage rank over Q from the sealed host's exact heat rows."""
import argparse
import json
import sys
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent))
from hosts import HOSTS, FlatMeridian

PRIME = 65537
SIZES = (4, 8, 16, 32)


def heat_rows(host):
    address = {s: tuple(sorted((host.x[s], host.y[s]))) for s in host.sites}
    fibers = defaultdict(list)
    rows = {s: defaultdict(F) for s in host.sites}
    for site, pair in address.items():
        fibers[pair].append(site)
    for (a, b), conductance in host.links.items():
        for u, v in ((a,b), (b,a)):
            rate = conductance / host.vol[u]
            rows[u][address[v]] += rate
            rows[u][address[u]] -= rate
    return fibers, rows


def reduce_mod(value):
    return value.numerator * pow(value.denominator, -1, PRIME) % PRIME


def check_equal_half_stencil(n, fibers, heat):
    """Compare the Lean bridge's clamped row differences on every basis drive."""
    for (j, i), sites in fibers.items():
        assert len(sites) == 2
        ext, inner = heat['E', i, j], heat['I', j, i]
        row = defaultdict(F)
        qi, qj = F(1, 2*i+1), F(1, 2*j+1)
        following, previous = min(n-1, i+1), max(0, j-1)
        if i == j:
            row[j, following] += 2*qi
            row[previous, i] += 2*qi
            row[j, i] -= 4*qi
        else:
            row[j, following] += qi
            row[j, i-1] -= qi
            row[j+1, i] -= qj
            row[previous, i] += qj
        assert all(row.get(k,0) == ext.get(k,0)-inner.get(k,0)
                   for k in row.keys() | ext.keys() | inner.keys())


def certified_rank(host, fibers, heat):
    pivots = {}
    product = 1
    has_difference = False
    for sites in fibers.values():
        first = heat[sites[0]]
        for site in sites[1:]:
            second = heat[site]
            row = {j: second.get(j,0)-first.get(j,0) for j in first.keys() | second.keys()}
            assert sum(row.values()) == 0  # constants are always safe
            has_difference |= any(row.values())
            row = {j: reduce_mod(v) for j,v in row.items() if v}
            while row:
                j = min(row)
                coeff = row[j]
                if j not in pivots:
                    inv = pow(coeff, -1, PRIME)
                    pivots[j] = {k:v*inv % PRIME for k,v in row.items()}
                    product = product*coeff % PRIME
                    break
                for k,v in pivots[j].items():
                    entry = (row.get(k,0)-coeff*v) % PRIME
                    if entry:
                        row[k] = entry
                    else:
                        row.pop(k,None)
    # Lower bound is a modular rank. These upper bounds are in characteristic zero.
    addresses = len(fibers)
    upper = min(addresses-1, len(host.sites)-addresses) if has_difference else 0
    assert len(pivots) == upper, (host.name, host.n, len(pivots), upper)
    return {'addresses':addresses, 'rank_Q':upper, 'kernel_dimension':addresses-upper,
            'nonzero_rows_exist':has_difference, 'pivot_product_mod_65537':product}


def single_cell_ratio(fibers, heat, host, address):
    visible = hidden = F(0)
    for sites in fibers.values():
        volume = sum(host.vol[s] for s in sites)
        derivatives = [(host.vol[s], heat[s].get(address,0)) for s in sites]
        mean = sum(mass*v for mass,v in derivatives)/volume
        visible += volume*mean**2
        hidden += sum(mass*(v-mean)**2 for mass,v in derivatives)
    return str(hidden/visible) if visible else None


def corner_formula(name, n):
    t = 2*n-1
    visible = (2*t-1)**2*(F(1,t)+F(1,2*t-2))
    neighbor = F(t,2*(t-1)*(t-2))
    diagonal = {'Cone3D': F(1,t), 'Cone3DExactArea':F((t+1)**2,t*(9*t*t-1)),
                'MatchedCylinder':F(0)}
    tip = F(13 if name=='Cone3D' else 1,135)
    return [str(tip), str((neighbor+diagonal[name])/visible)]


def two_rate(n):
    host = FlatMeridian(n)
    host.name = 'TwoRateFlat'
    for edge in host.links:
        if edge[0][0] == 'E':
            host.links[edge] *= 2
    return host


def run():
    results = {}
    for n in (2,3,*SIZES):
        entries = {}
        for make in [*HOSTS,two_rate]:
            host = make(n)
            fibers, heat = heat_rows(host)
            if host.name == 'Cone3D':
                check_equal_half_stencil(n, fibers, heat)
            record = certified_rank(host, fibers, heat)
            ratios = [single_cell_ratio(fibers,heat,host,(k,k)) for k in (0,n-1)]
            if host.name in ('Cone3D','Cone3DExactArea','MatchedCylinder'):
                assert ratios == corner_formula(host.name,n)
            if host.name == 'TwoRateFlat':
                assert ratios == ['1/9','1/9']
            record['tip_rim_squared_ratios'] = ratios
            if host.name == 'Cone3D' and n in (8,16,32):
                drives = {'tip': (0,0), 'next_to_tip': (0,1), 'tip_to_rim': (0,n-1),
                          'mid_surface': (n//2,n//2), 'rim': (n-1,n-1)}
                record['single_cell_scaling'] = {
                    name: single_cell_ratio(fibers,heat,host,address)
                    for name,address in drives.items()}
            entries[host.name] = record
        results[str(n)] = entries
    return results


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--emit',action='store_true')
    args = p.parse_args()
    result = run()
    if args.emit:
        print(json.dumps(result,indent=2,sort_keys=True))
    elif result != json.loads((ROOT/'ranks.json').read_text()):
        sys.exit('fold ranks or endpoint readings differ from certificate')
    else:
        print('Exact rank bounds meet on eight hosts and the two-rate rival; endpoint ratios verified.')
