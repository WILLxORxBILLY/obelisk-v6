"""Projective classification of the two quartets fixed in blind-contract.md."""
import argparse
import json
from pathlib import Path

from propagation import HOSTS, N, simulate

ROOT = Path(__file__).resolve().parent
TEMPORAL = tuple((tick, '0:12') for tick in range(1, 5))
SPATIAL = tuple((1, key) for key in ('0:12', '0:34', '1:12', '1:34'))


def determinant(r, s):
    return r[0] * s[1] - r[1] * s[0]


def signature(rows):
    """Zero rows, labeled coincident rays and cross-ratio of four distinct rays."""
    representatives = []
    pattern = []
    for row in rows:
        if row == (0, 0):
            pattern.append('0')
            continue
        for index, other in enumerate(representatives):
            if determinant(row, other) == 0:
                break
        else:
            index = len(representatives)
            representatives.append(row)
        pattern.append('ABCD'[index])
    if len(representatives) < 4:
        return ''.join(pattern), None
    a, b, c, d = rows
    cross = determinant(a,c) * determinant(b,d) / (determinant(a,d) * determinant(b,c))
    return ''.join(pattern), cross


def calibrate(rows):
    """Two non-pure batches with different fractions, scales and receiver gains."""
    return [(g*(2*x+y), g*(x+4*y)) for g,(x,y) in enumerate(rows, 2)]


def observations(host):
    data = {}
    selected = set(TEMPORAL + SPATIAL)

    def capture(_, delayed, tick, instrument, key, write, first, second):
        if not delayed and instrument == 'cell' and write == 'mixture' and (tick, key) in selected:
            data[tick, key] = first, second

    simulate(host, False, capture)
    if set(data) != selected:
        raise ValueError(f'{host.name}: missing observations')
    return data


def certificate():
    result = {'temporal': {}, 'spatial': {}}
    for constructor in HOSTS:
        host = constructor(N)
        data = observations(host)
        for name, keys in [('temporal', TEMPORAL), ('spatial', SPATIAL)]:
            rows = [data[key] for key in keys]
            pattern, cross = signature(rows)
            assert signature(calibrate(rows)) == (pattern, cross)
            result[name][host.name] = {
                'pattern': pattern,
                'cross_ratio_floor_millionths': None if cross is None else (10**6 * cross.numerator) // cross.denominator,
            }
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--certificate', action='store_true')
    args = parser.parse_args()
    result = certificate()
    if args.certificate:
        print(json.dumps(result, sort_keys=True, indent=2))
    elif result != json.loads((ROOT/'blind.json').read_text()):
        raise SystemExit('blind pairing observations differ from the certificate')
    else:
        print('Both frozen quartets reproduce on all eight hosts with exact rational powers.')
