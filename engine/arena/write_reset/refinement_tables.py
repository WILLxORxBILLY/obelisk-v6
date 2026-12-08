"""Format the certified brackets and apply the decisions fixed in the forecast."""
import json
from fractions import Fraction as Q
from pathlib import Path


def unpack(box):
    lo, hi, exponent = box
    scale = Q(10)**exponent
    return lo*scale, hi*scale


def display(box):
    """Outward rounding to four significant digits, including negative bounds."""
    lo, hi, exp = box
    if lo == hi == 0:
        return '0'
    cut = max(0, len(str(max(abs(lo), abs(hi))))-4)
    unit = 10**cut
    return f'[{lo//unit},{-(-hi//unit)}]e{exp+cut}'


def distance(a, b):
    return max(0, a[0]-b[1], b[0]-a[1]), max(abs(a[0]-b[1]), abs(a[1]-b[0]))


def relation(a, b):
    if a[1] < b[0]:
        return '<'
    if a[0] > b[1]:
        return '>'
    return 'overlap'


def render(data):
    lines = ['# Certified brackets and cross-ratios at each mesh size', '',
             'Every numeric cell encloses an exact finite-network value at the indicated N. '
             'For example, `[3931,3932]e-4` means [0.3931, 0.3932]. A lone 0 is an exact '
             'symmetry zero. Brackets use the unscaled power rows. A and B denote distinct '
             'nonzero rays and 0 in a pattern denotes a silent row. The last column is the '
             'smallest distance between nonzero rows in the fixed preparation coordinates '
             'P/(P+Q). It measures proximity independently of their total signal strength. '
             '[Full-precision enclosures](refinement.json) · [Interpretation](refinement.md)']
    for kind in ('temporal', 'spatial'):
        lines += ['', f'## {kind.title()} quartet', '',
                  '| Host | N | [12] | [13] | [14] | [23] | [24] | [34] | C or pattern | Smallest ray gap |',
                  '|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|']
        for host in data['4']:
            for n in sorted(data, key=int):
                row = data[n][host][kind]
                cells = [host, n] + [display(row['brackets'][b]) for b in ('12','13','14','23','24','34')]
                cells += [display(row['cross']) if row['cross'] else row['pattern'],
                          display(row['min_ray_gap']) if row['min_ray_gap'] is not None else 'unresolved']
                lines.append('| ' + ' | '.join(cells) + ' |')
    lines += ['', '## Tests fixed in the forecast', '',
              'Comparisons below use rational interval endpoints from the certificate. '
              'For the gap and drift criteria, the later value must be smaller (<). '
              'For a control, the final distance must exceed (>) twice the sum of the last '
              'cone-convention gap and the last mesh drifts of that cone and control.', '',
              '| Quartet | Comparison | Observed relation |', '|---|---|---|']
    for kind in ('temporal', 'spatial'):
        def value(host, n):
            return unpack(data[str(n)][host][kind]['cross'])

        def drift(host, n):
            return distance(value(host, n), value(host, n//2))

        cones = ('Cone3D', 'Cone3DExactArea')
        gaps = {n: distance(value(cones[0], n), value(cones[1], n)) for n in (8,16,32)}
        for n in (16,32):
            lines.append(f'| {kind} | convention gap at {n} vs {n//2} | {relation(gaps[n], gaps[n//2])} |')
        for cone in cones:
            lines.append(f'| {kind} | {cone} last drift vs previous drift | {relation(drift(cone,32), drift(cone,16))} |')
            for other in ('FlatMeridian', 'MatchedCylinder', 'WeightedTable'):
                if data['32'][other][kind]['cross'] is None:
                    lines.append(f'| {kind} | {cone} vs {other} | control has repeated rows |')
                    continue
                margin = tuple(2*sum(z) for z in zip(gaps[32], drift(cone,32), drift(other,32)))
                actual = distance(value(cone,32), value(other,32))
                lines.append(f'| {kind} | {cone} distance from {other} vs required margin | {relation(actual,margin)} |')
    return '\n'.join(lines) + '\n'


if __name__ == '__main__':
    print(render(json.loads(Path(__file__).with_name('refinement.json').read_text())), end='')
