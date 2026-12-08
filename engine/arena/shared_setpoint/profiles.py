"""Replay the shared-setpoint tent calculation with exact rational integrals."""

from fractions import Fraction as Q
from math import sqrt

SHARED = Q(1, 2)
PRIVATE = (Q(3, 8), Q(11, 16))
EXTENT = tuple(abs(end - SHARED) / 2 for end in PRIVATE)
WIDTH = Q(1, 512)
RATIOS = (Q(1, 16), Q(1, 4), Q(1), Q(4), Q(16))


def analytic(ratio, cone):
    """Gram integrals with the common angular and volume constant removed."""
    norms = []
    for end, depth in zip(PRIVATE, EXTENT):
        norm = 2 * WIDTH * (1 + ratio) * depth / 9
        mean_radius = (SHARED + ratio * end) / (1 + ratio) - depth / 4
        norms.append(norm * mean_radius if cone else norm)

    near, far = EXTENT
    fraction = near / far
    cross_mass = near * (3 - fraction) / 6
    cross_moment = near**2 * (2 - fraction) / 12
    cross = 2 * WIDTH / 3
    cross *= SHARED * cross_mass - cross_moment if cone else cross_mass
    return norms[0], cross, norms[1]


def tent(distance):
    return max(0, 1 - abs(distance))


def lobe_pair(cell, s, n, ratio):
    along = tent((s - SHARED) / WIDTH)
    along += tent((s - PRIVATE[cell]) / (ratio * WIDTH))
    return along * tent(n / EXTENT[cell])


def simpson_nodes(points):
    knots = sorted(set(points))
    for left, right in zip(knots, knots[1:]):
        step = (right - left) / 6
        yield left, step
        yield (left + right) / 2, 4 * step
        yield right, step


def exact_quadrature(ratio, cone):
    knots = [SHARED - WIDTH, SHARED, SHARED + WIDTH]
    for end in PRIVATE:
        knots.extend((end - ratio * WIDTH, end, end + ratio * WIDTH))
    assert PRIVATE[0] + ratio * WIDTH < SHARED - WIDTH
    assert SHARED + WIDTH < PRIVATE[1] - ratio * WIDTH
    assert min(knots) - max(EXTENT) > 0 and max(knots) + max(EXTENT) < 1
    entries = [Q(0), Q(0), Q(0)]
    for s, weight_s in simpson_nodes(knots):
        for n, weight_n in simpson_nodes((Q(0), *EXTENT)):
            a, b = (lobe_pair(i, s, n, ratio) for i in range(2))
            measure = (s - n) if cone else 1
            for i, value in enumerate((a * a, a * b, b * b)):
                entries[i] += value * measure * weight_s * weight_n
    return tuple(entries)


def overlap_squared(entries):
    left, cross, right = entries
    return cross**2 / (left * right)


def main():
    print("width ratio | cone overlap | flat overlap | matching flat width | angular energy lower ratio")
    flat_zero_squared = overlap_squared(analytic(Q(0), False))
    for ratio in RATIOS:
        values = []
        squared_overlaps = []
        for cone in (True, False):
            grams = analytic(ratio, cone)
            assert grams == exact_quadrature(ratio, cone)
            squared = overlap_squared(grams)
            assert 0 < squared < 1
            squared_overlaps.append(squared)
            values.append(sqrt(squared))
        cone_norm = analytic(ratio, True)[0]
        flat_norm = analytic(ratio, False)[0]
        angular_lower = (SHARED * flat_norm / cone_norm) ** 2
        assert angular_lower > 1
        flat_width_plus_one_squared = flat_zero_squared / squared_overlaps[0]
        assert 1 < flat_width_plus_one_squared < 21**2
        matching_width = sqrt(flat_width_plus_one_squared) - 1
        print(
            f"{str(ratio):>11} | {values[0]:.9f} | {values[1]:.9f} | "
            f"{matching_width:.9f} | {float(angular_lower):.9f}"
        )
        assert squared_overlaps[0] != squared_overlaps[1]
    print("All 30 Gram entries matched independent exact piecewise Simpson integration.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    main()
