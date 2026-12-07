"""Exact certificate for a configuration-law return and a common arrival read.

Run with Python 3 and NumPy. Model coefficients, graph operations, Taylor sums
and enclosure bounds use integer or rational arithmetic.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb, factorial

import numpy as np


DEPTHS = (2, 3, 4, 5, 8, 9)
A = (3, 4, 5, 8, 9, 11)
B = (3, 4, 5, 8, 11, 9)


def graph(ratio, labels=A):
    states = [s for s in permutations(labels)
              if all(x <= y and (ratio is None or y <= ratio*x)
                     for x, y in zip(DEPTHS, s))]
    index = {s: i for i, s in enumerate(states)}
    h = np.zeros((len(states), len(states)), dtype=object)
    for i, s in enumerate(states):
        for x, y in combinations(range(len(s)), 2):
            u = list(s)
            u[x], u[y] = u[y], u[x]
            j = index.get(tuple(u))
            if j is not None:
                h[i, j] = 1
    assert all(h[i, j] == int(sum(a != b for a, b in zip(s, u)) == 2)
               for i, s in enumerate(states) for j, u in enumerate(states))
    return states, h


def check(ratio, expected_leading=None, certify_time_two=False):
    states, h = graph(ratio)
    a, b = map(states.index, (A, B))
    assert h[a, b] == 1
    receiver = np.array([int(s[0] == 3) for s in states], dtype=object)
    # Each occupied cell has mass 1. Radial rows 0 and 1 are empty.
    # Equal shares give half a unit at the lower bin of each length-one cell.
    for s, value in zip(states, receiver):
        twice_arrival = sum(i <= 2 <= j and j-i == 1 for i, j in zip(DEPTHS, s))
        assert twice_arrival == value

    if expected_leading is None:
        def swap_labels(s):
            return tuple(11 if y == 9 else 9 if y == 11 else y for y in s)
        permutation = [states.index(swap_labels(s)) for s in states]
        assert permutation[a] == b and permutation[b] == a
        assert np.array_equal(receiver[permutation], receiver)
        assert np.array_equal(h[np.ix_(permutation, permutation)], h)
        print(f'ratio {ratio}, {len(states)} states: exact all-time symmetry')
        return

    # For before = (A - iB)/sqrt(2) minus after = (A + iB)/sqrt(2),
    # the difference of readings is twice the imaginary part of O(t)[a,b].
    degree = max(sum(row) for row in h)
    max_order = 120 if certify_time_two else 9
    observable = np.diag(receiver)
    left_walk = [np.eye(len(states), dtype=int).astype(object)[:, a]]
    right_walk = [np.eye(len(states), dtype=int).astype(object)[:, b]]
    coefficients = []
    for k in range(max_order+1):
        if k <= 9:
            # Walk counts from each end give an independent check of the commutator.
            independent = sum((-1)**j * comb(k, j) *
                              sum(left_walk[k-j] * receiver * right_walk[j])
                              for j in range(k+1))
            assert independent == observable[a, b]
            left_walk.append(h @ left_walk[-1])
            right_walk.append(h @ right_walk[-1])
        moment = 2*(-1)**((k-1)//2)*observable[a, b] if k % 2 else 0
        coefficients.append(F(moment, factorial(k)))
        observable = h @ observable - observable @ h
    assert coefficients[:9] == [0]*9
    assert coefficients[9] == expected_leading
    print(f'ratio {ratio}, {len(states)} states: order 9 mass coefficient {coefficients[9]}')
    if certify_time_two:
        # Integral Taylor remainder: unitary conjugation preserves norm and
        # each commutator costs at most 2||H||. The state difference has trace norm 2.
        t = 2
        partial = sum(c*t**k for k, c in enumerate(coefficients))
        tail = F(2*(2*degree*t)**(max_order+1), factorial(max_order+1))
        low, high = F(-112078, 10**6), F(-112077, 10**6)
        assert low < partial-tail <= partial+tail < high
        print(f't=2 mass contrast in ({low}, {high}); balanced arrival contrast is half')
        print(f'absolute Taylor enclosure radius below 1e-43: {tail < F(1, 10**43)}')


def legal_depths(label, ratio):
    return tuple(x for x in DEPTHS if x <= label and (ratio is None or label <= ratio*x))


def first_contrast(labels, ratio):
    """Return first nonzero order, or None for an all-time zero, for legal writes."""
    states, h = graph(ratio, labels)
    swapped = labels[:-2] + labels[-2:][::-1]
    a, b = states.index(labels), states.index(swapped)
    read = np.array([int(s[0] == 3) for s in states], dtype=object)
    left, right = labels[-2:]
    equal = legal_depths(left, ratio) == legal_depths(right, ratio)
    varying = len(set(read)) > 1
    if equal:
        rename = {left: right, right: left}
        perm = [states.index(tuple(rename.get(v, v) for v in s)) for s in states]
        assert perm[a] == b and perm[b] == a
        assert np.array_equal(h[np.ix_(perm, perm)], h)
        assert np.array_equal(read[perm], read)
        return equal, varying, None
    if varying:
        # Cayley-Hamilton on the N²-dimensional real space of Hermitian matrices.
        # Even moments have zero contrast, including the zeroth moment.
        op = np.diag(read)
        for k in range(1, len(states)**2):
            op = h @ op - op @ h
            if k % 2 and op[a, b]:
                return equal, varying, k
    return equal, varying, None


def check_receiver_factor():
    ratio = F(5, 2)
    states, h = graph(ratio)
    # Each configuration is (side holding 3, configuration with 3 deleted).
    def coords(s):
        return s.index(3), tuple(v for v in s if v != 3)
    remainders = sorted({coords(s)[1] for s in states})
    basis = sorted(range(len(states)), key=lambda i: coords(states[i]))
    assert [coords(states[i]) for i in basis] == [
        (side, r) for side in (0, 1) for r in remainders]
    blocks = h[np.ix_(basis, basis)]
    n = len(remainders)
    k = blocks[:n, :n]
    assert np.array_equal(blocks, np.block([[k, np.eye(n, dtype=int)],
                                            [np.eye(n, dtype=int), k]]))
    assert legal_depths(9, ratio) != legal_depths(11, ratio)
    assert (3, 4, 9, 5, 8, 11) in states and (3, 4, 11, 5, 8, 9) not in states
    assert len(states) == 22 and first_contrast(A, ratio) == (False, True, None)
    print('ratio 5/2: exact 2 x 11 receiver factor; unequal legal depths, zero for all times')


def check_original_ratio_intervals():
    minimum = max(F(y, x) for s in (A, B) for x, y in zip(DEPTHS, s))
    breaks = sorted({F(y, x) for x in DEPTHS for y in A if F(y, x) >= minimum})
    assert minimum == F(8, 5)
    active = []
    for i, ratio in enumerate(breaks):
        _, _, order = first_contrast(A, ratio)
        if order is not None:
            assert order == 9
            active.append((ratio, breaks[i+1] if i+1 < len(breaks) else None))
    assert active == [(F(2), F(11, 5)), (F(9, 4), F(5, 2)), (F(8, 3), F(11, 4)),
                      (F(3), F(11, 3)), (F(9, 2), F(11, 2))]
    print('original labels: active left-closed, right-open intervals:', active)


def check_converse():
    totals = Counter()
    fixed_exchange = Counter()
    for labels in combinations(range(3, 15), 6):
        if labels[0] != 3:
            continue
        swapped = labels[:-2] + labels[-2:][::-1]
        if any(x not in legal_depths(y, 2)
               for s in (labels, swapped) for x, y in zip(DEPTHS, s)):
            continue
        result = first_contrast(labels, F(2))
        totals[result] += 1
        if labels[-2:] == (9, 11):
            fixed_exchange[result] += 1
    assert totals == {(True, True, None): 90, (True, False, None): 88,
                      (False, True, None): 48, (False, False, None): 52,
                      (False, True, 9): 16}
    assert fixed_exchange == {(False, False, None): 4, (False, True, None): 4,
                              (False, True, 9): 2}
    print('ratio 2 label-set sweep (equal depths, varying receiver, first order):', dict(totals))
    print('same sweep restricted to swapping 9 and 11:', dict(fixed_exchange))


if __name__ == '__main__':
    check(F(2), F(-1, 192), certify_time_two=True)
    check(F(11, 5))
    check(F(9, 4), F(1, 96))
    check(None)  # The geometric inequalities x <= y alone, all depths normalized by 11.
    check_receiver_factor()
    check_converse()
    check_original_ratio_intervals()
