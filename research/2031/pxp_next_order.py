"""Independent weighted-walk check of every extra-flip contribution, using integers."""
from fractions import Fraction
from math import comb, prod

from pxp_end_response import vertices


def weighted_walk_entry(length, weights, order=None):
    states = vertices(length)
    index = {s: i for i, s in enumerate(states)}
    edges = [[(index[s ^ (1 << j)], weight) for j, weight in enumerate(weights)
              if s ^ (1 << j) in index] for s in states]
    receiver = [i for i, s in enumerate(states) if not s & (1 << (length-1))]
    if order is None:
        order = 2*length+1

    def walks(start):
        values = [[int(s == start) for s in states]]
        for _ in range(order):
            values.append([sum(weight*values[-1][i] for i, weight in row) for row in edges])
        return values

    left, right = walks(0), walks(1)
    return sum((-1)**j * comb(order, j) *
               sum(left[order-j][i]*right[j][i] for i in receiver)
               for j in range(order+1))


def predicted_parts(length):
    if length == 1:
        return [-4]
    factor = -prod(range(1, 2*length+2, 2))
    weights = [1] + [Fraction(j*(j-1), 2*j-1) for j in range(2, length)]
    weights.append(Fraction(2*length-1, 3))
    return [factor*w for w in weights]


def check(length):
    base = weighted_walk_entry(length, [1]*length)
    parts = []
    for j in range(length):
        weights = [1]*length
        weights[j] = 2
        entry = weighted_walk_entry(length, weights)
        # Remove the mandatory monomial. Doubling one weight multiplies only
        # the corresponding extra pair by four in the remaining quadratic.
        mandatory_scale = 2 if j == 0 else 4
        parts.append((Fraction(entry, mandatory_scale)-base)/3)
    assert parts == predicted_parts(length)
    odd_sum = sum((Fraction(1, 2*r-1) for r in range(1, length)), Fraction(0))
    closed = -prod(range(1, 2*length+2, 2)) * (3*length**2+2*length+11-3*odd_sum)/12
    assert sum(parts) == base == closed
    if length in (5, 6):
        assert base == {5: -78804, 6: -1414842}[length]
    print(f'L={length:2d}  entry={base}  individual site contributions verified')


if __name__ == '__main__':
    for length in range(1, 15):
        check(length)
