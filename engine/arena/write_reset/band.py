"""Inverse test for calibrated additive bands, using the frozen adjacent receiver."""
import argparse
import json
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt
from pathlib import Path

from propagation import HOSTS, N, PAIRS, WRITE_TICKS, Walk, energy

ROOT = Path(__file__).resolve().parent


def band_powers(host):
    walk = Walk(host, delayed=False)
    states = []
    for pair in PAIRS:
        vector = [0] * walk.size
        vector[walk.cells[0, pair]] = 1
        states.append(vector)
    denominator = 1
    for _ in range(WRITE_TICKS):
        states, denominator = walk.advance(states, denominator)
    assert all(energy(state) == denominator**2 for state in states)
    for state in states:
        state[:walk.exterior_size] = [0] * walk.exterior_size
    states, denominator = walk.advance(states, denominator)
    receiver = walk.cells[1, (0, 1)]
    amplitudes = {pair: Q(state[receiver], denominator) for pair, state in zip(PAIRS, states)}
    aligned = amplitudes[0, 2] + amplitudes[1, 3]
    crossed = amplitudes[0, 3] + amplitudes[1, 2]
    assert aligned == crossed
    return {pair: value**2 for pair, value in amplitudes.items()}, aligned**2 / 2


def incremental_gram(powers, strip_weights):
    distances = {(i, i): Q(0) for i in range(N)}
    for (i, j), power in powers.items():
        weight = sum(strip_weights[i:j]) if strip_weights is not None else Q(1)
        distances[i, j] = distances[j, i] = power * weight
    return [[(distances[i, j+1] + distances[i+1, j]
              - distances[i, j] - distances[i+1, j+1])/2
             for j in range(N-1)] for i in range(N-1)]


def principal_minors(g):
    minors = [g[i][i] for i in range(3)]
    minors.extend(g[i][i]*g[j][j] - g[i][j]**2 for i,j in combinations(range(3), 2))
    (a,b,c),(_,d,e),(_,_,f) = g
    minors.append(a*d*f + 2*b*c*e - a*e*e - d*c*c - f*b*b)
    return minors



def reciprocal_root_bounds(value, bits=100):
    """Dyadic bounds on 1/sqrt(value), including the exact-square case."""
    scale = 1 << bits
    floor = isqrt((scale*scale * value.denominator) // value.numerator)
    lo = Q(floor, scale)
    hi = lo if lo*lo*value == 1 else Q(floor+1, scale)
    return lo, hi


def coherent_power(g, powers, weights, a, b, unit_surface):
    """Half the squared norm of the sum of two calibrated band returns."""
    wa, wb = (sum(weights[i:j]) for i,j in (a,b))
    overlap = sum(weights[max(a[0],b[0]):min(a[1],b[1])])
    cross = sum(g[i][j] for i in range(*a) for j in range(*b))
    base = (powers[a]+powers[b])/2
    values = []
    for factor in reciprocal_root_bounds(wa*wb):
        value = base + cross*factor
        if unit_surface:
            value /= 1 + overlap*factor
        values.append(value)
    # The expression is fractional linear on this positive interval.
    return min(values), max(values)


def coherent_checks(g, powers, weights):
    # All non-null PSD cases use individually unit-energy bands.
    if weights is None:
        assert not any(powers.values())
        return {'coefficient': [0, 0], 'unit_surface': [0, 0]}
    out = {}
    for label, unit in [('coefficient', False), ('unit_surface', True)]:
        left = coherent_power(g, powers, weights, (0,2), (1,3), unit)
        right = coherent_power(g, powers, weights, (0,3), (1,2), unit)
        lo, hi = (left[0]-right[1])*10**15, (left[1]-right[0])*10**15
        out[label] = [lo.numerator//lo.denominator, -((-hi.numerator)//hi.denominator)]
    return out


def certificate():
    depths = [Q(2*i+1, 2*N) for i in range(N)]
    widths = [b-a for a,b in zip(depths, depths[1:])]
    areas = [(b*b-a*a)/2 for a,b in zip(depths, depths[1:])]
    result = {}
    for constructor in HOSTS:
        host = constructor(N)
        powers, coherent_power_observed = band_powers(host)
        tests = {}
        coherent = {}
        for label, weights in [('local', None), ('uniform_unit', widths), ('cone_area_unit', areas)]:
            g = incremental_gram(powers, weights)
            for (i,j), power in powers.items():
                rebuilt = sum(g[u][v] for u in range(i,j) for v in range(i,j))
                assert rebuilt == power * (sum(weights[i:j]) if weights is not None else 1)
            minors = principal_minors(g)
            tests[label] = ''.join('+' if m > 0 else '-' if m < 0 else '0' for m in minors)
            if min(minors) >= 0:
                coherent[label] = coherent_checks(g, powers, weights)
        result[host.name] = {
            'coherent_power_both_observed': str(coherent_power_observed),
            'coherent_difference_quadrillionths': coherent,
            'power': [str(powers[pair]) for pair in PAIRS],
            'minors': tests,
        }
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--certificate', action='store_true')
    args = parser.parse_args()
    results = certificate()
    if args.certificate:
        print(json.dumps(results, sort_keys=True, indent=2))
    elif results != json.loads((ROOT/'band.json').read_text()):
        raise SystemExit('whole-band inverse certificate changed')
    else:
        print('Six interval powers and three exact Gram tests reproduce on all eight hosts.')
