"""Integer-walk checks for the open constrained label chain. Standard library only."""
from fractions import Fraction
from itertools import permutations
from math import comb, factorial, prod


def vertices(length):
    return [s for s in range(1 << length) if not (s & (s >> 1))]


def commutator_moments(length, maximum):
    states = vertices(length)
    index = {s: i for i, s in enumerate(states)}
    neighbors = [[index[s ^ (1 << j)] for j in range(length)
                  if s ^ (1 << j) in index] for s in states]
    final_empty = [i for i, s in enumerate(states) if not s & (1 << (length - 1))]

    def walks(start):
        rows = [[int(s == start) for s in states]]
        for _ in range(maximum):
            rows.append([sum(rows[-1][j] for j in adjacent) for adjacent in neighbors])
        return rows

    left, right = walks(0), walks(1)
    return [sum((-1)**j * comb(k, j) *
                sum(left[k-j][i]*right[j][i] for i in final_empty)
                for j in range(k+1)) for k in range(maximum+1)]


def check_geometry(length):
    # Integer-scaled version of x_i = (4/3)^i and y_i = (4/3)x_i, i = 0,...,L.
    x = [3**(length+1-i)*4**i for i in range(length+1)]
    y = [4*v//3 for v in x]
    for i, depth in enumerate(x):
        assert [j for j,v in enumerate(y) if depth <= v <= 2*depth] == [
            j for j in range(length+1) if abs(j-i) <= 1]
    if length > 6:
        return
    legal = {p for p in permutations(range(length+1))
             if all(depth <= y[j] <= 2*depth for depth,j in zip(x,p))}
    encoded = {}
    for bits in vertices(length):
        p = list(range(length+1))
        for j in range(length):
            if bits & (1 << j):
                p[j],p[j+1] = p[j+1],p[j]
        encoded[tuple(p)] = bits
    assert set(encoded) == legal
    for s in legal:
        for t in legal:
            assert (sum(a != b for a,b in zip(s,t)) == 2) == (
                bin(encoded[s] ^ encoded[t]).count("1") == 1)


if __name__ == '__main__':
    for length in range(1, 15):
        check_geometry(length)
        k = 2*length-1
        m = commutator_moments(length, k+2)
        assert m[:k] == [0]*k
        assert m[k] == -prod(range(1, k+1, 2))
        contrast = Fraction(2*(-1)**((k-1)//2) * m[k], factorial(k))
        assert contrast == Fraction((-1)**length) * 2 / (2**(length-1)*factorial(length-1))
        if length in (5, 6):
            assert m[k+2] == {5: -78804, 6: -1414842}[length]
        print(f'L={length:2d}  first order={k:2d}  entry={m[k]}  next odd entry={m[k+2]}')
