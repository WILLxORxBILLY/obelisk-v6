"""Exact finite witness for the interval-constrained exchange Hamiltonian.

Run with Python and NumPy. dtype=object keeps all matrix entries Python integers.
"""
from itertools import permutations
from math import comb, factorial
from fractions import Fraction

import numpy as np


DEPTHS = (2, 3, 4, 5, 8, 9)


def check(final_label):
    labels = (3, 4, 5, 8, 9, final_label)
    states = [s for s in permutations(labels)
              if all(x <= y <= 2*x for x, y in zip(DEPTHS, s))]
    # Two permutations differ at exactly two positions iff related by one exchange.
    h = np.array([[int(sum(a != b for a, b in zip(s, u)) == 2)
                   for u in states] for s in states], dtype=object)
    source = np.array([int(s[0] == 3) for s in states], dtype=object)
    far = np.array([int(s[-1] == 9) for s in states], dtype=object)
    source_projector = np.diag(source)
    left = states.index((3, 4, 5, 8, final_label, 9))
    right = states.index((3, 4, 5, 8, 9, final_label))
    # Equal mixtures with the same complete one-site marginal at all six sites.
    before = [states.index((4, 3, 5, 8, 9, final_label)),
              states.index((4, 3, 8, 5, final_label, 9))]
    after = [states.index(s[:-2] + s[-2:][::-1]) for s in (states[i] for i in before)]
    for site in range(len(DEPTHS)):
        assert sorted(states[i][site] for i in before) == sorted(states[i][site] for i in after)
    mixed_differences = []
    operator = source_projector.copy()
    comm_counts = []
    differences = []
    powers = [np.eye(len(states), dtype=int).astype(object)]
    for k in range(9):
        comm_counts.append(np.count_nonzero(operator * (far[None, :] - far[:, None])))
        differences.append(operator[left, left] - operator[right, right])
        # Independent walk expansion of the same readout from both sides of P.
        def diagonal_from_walks(index):
            return sum((-1)**j * comb(k, j) *
                       sum(powers[k-j][:, index] * source * powers[j][:, index])
                       for j in range(k+1))
        assert differences[-1] == diagonal_from_walks(left) - diagonal_from_walks(right)
        difference = sum(operator[i, i] for i in before) - sum(operator[i, i] for i in after)
        assert difference == sum(diagonal_from_walks(i) for i in before) - sum(diagonal_from_walks(i) for i in after)
        mixed_differences.append(Fraction(difference, 2))
        powers.append(h @ powers[-1])
        operator = h @ operator - operator @ h
    print(f'last label {final_label}, {len(states)} legal states, {sum(h.flat)//2} swap edges')
    print('nonzero entries of remote commutator, orders 0..8:', comm_counts)
    print('diagonal commutator differences, orders 0..8:', differences)
    if final_label == 11:
        assert comm_counts[:6] == [0, 0, 0, 0, 0, 2]
        assert differences == [0]*8 + [-384]
        assert mixed_differences == [0]*8 + [-99]
        print('all-marginals-matched contrast coefficient:', mixed_differences[8] / factorial(8))
        print('physical contrast coefficient at order 8:', Fraction(differences[8], factorial(8)))
    else:
        def swap_names(s):
            return tuple(10 if z == 9 else 9 if z == 10 else z for z in s)
        perm = [states.index(swap_names(s)) for s in states]
        assert perm[left] == right
        assert [perm[i] for i in before] == after
        assert mixed_differences == [0]*9
        assert np.array_equal(h[np.ix_(perm, perm)], h)
        assert np.array_equal(source[perm], source)
        assert differences == [0]*9
        print('permutation certificate: the two preparations have identical readings for all times')


if __name__ == '__main__':
    check(11)
    check(10)
