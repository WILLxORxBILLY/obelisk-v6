"""Exact four-cell port, with unit Euclidean energy. Standard library only."""
import json
from fractions import Fraction as Q
from pathlib import Path

ROOT = Path(__file__).resolve().parent
BASE_PAIRS = ((0, 2), (1, 3), (0, 3), (1, 2))


def solve(matrix, rhs):
    """Gauss–Jordan over Q. Used for the four endpoint equations."""
    rows = [[Q(x) for x in row] + [Q(y)] for row, y in zip(matrix, rhs)]
    for k in range(len(rows)):
        pivot = next(j for j in range(k, len(rows)) if rows[j][k])
        rows[k], rows[pivot] = rows[pivot], rows[k]
        rows[k] = [x / rows[k][k] for x in rows[k]]
        for j, row in enumerate(rows):
            if j != k and row[k]:
                rows[j] = [x - row[k] * y for x, y in zip(row, rows[k])]
    return [row[-1] for row in rows]


def contact(pairs, exterior, interior):
    """Solve the midpoint equations e'-e=-Bᵀ(i+i')/2, i'-i=B(e+e')/2."""
    n = len(interior)
    incident = [[int(j in pair) for pair in pairs] for j in range(n)]
    gram = [[Q(sum(x*y for x, y in zip(a, b)), 4) for b in incident] for a in incident]
    system = [[int(k == j) + g for j, g in enumerate(row)] for k, row in enumerate(gram)]
    rhs = [interior[k] - sum(g*x for g, x in zip(row, interior))
           + sum(x*y for x, y in zip(incident[k], exterior)) for k, row in enumerate(gram)]
    after = solve(system, rhs)
    outward = [v - sum(interior[k]+after[k] for k in pair)/2 for pair, v in zip(pairs, exterior)]
    return outward, after


def basis(n, j):
    return tuple(Q(int(i == j)) for i in range(n))


def readings():
    writes, returns = [], []
    for j in range(4):
        before, stored = contact(BASE_PAIRS, basis(4, j), (0,)*4)
        assert sum(q*q for q in before+stored) == 1
        returned, rest = contact(BASE_PAIRS, (0,)*4, stored)
        assert sum(q*q for q in returned+rest) == sum(q*q for q in stored)
        writes.append(stored)
        returns.append(returned[0])
    rows = {}
    for name, k in [('I', 0), ('II', 2)]:
        u, v = writes[k:k+2]
        a, b = returns[k:k+2]
        rows[name] = dict(coherent_power=str((a+b)**2/2), mixture_power=str((a*a+b*b)/2),
                          endpoint_powers=[str((x*x+y*y)/2) for x, y in zip(u, v)],
                          endpoint_13_second_moment=str((u[0]*u[2]+v[0]*v[2])/2))
    return {'evidence': 'exact at a stated size', 'exterior': 4, 'interior': 4,
            'receiver_row': list(map(str, returns)), 'preparations': rows}


if __name__ == '__main__':
    expected = json.loads((ROOT/'baseline.json').read_text())
    if readings() != expected:
        raise SystemExit('flat-table baseline disagrees with certificate')
    print('exact at a stated size: four exterior cells, four endpoint modes, both writes reproduce')
