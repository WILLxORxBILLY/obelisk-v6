"""Exact finite controls for the proofs in README.md. Run with python3 check.py."""
from itertools import product
from petersen import verify as check_petersen
from sympy import I, Matrix, Rational, eye, zeros, kronecker_product, sqrt


def local_spaces():
    spaces = {frozenset([0])}
    for vector in range(1, 16):
        spaces |= {space | {x ^ vector for x in space} for space in spaces}
    return spaces


def commutes(a, b):
    cross = ((a & 3) & (b >> 2)) ^ ((b & 3) & (a >> 2))
    return bin(cross).count('1') % 2 == 0


def carrier(space):
    radical = [a for a in space if all(commutes(a, b) for b in space)]
    return int(sqrt(len(space) * len(radical)))


def check_code():
    # Local XX=3 and ZZ=12. Product of two local labels uses the high/low nibbles.
    stabilizers = [0, 0x33, 0xcc, 0xff]
    quotient = {min(x ^ s for s in stabilizers) for x in range(256)
                if all(commutes(x >> 4, s >> 4) == commutes(x & 15, s & 15)
                       for s in stabilizers)}
    assert len(quotient) == 16
    spaces = local_spaces()
    assert len(spaces) == 67
    feasible = set()
    for left, right in product(spaces, repeat=2):
        represented = {min(((a << 4) | b) ^ s for s in stabilizers)
                       for a, b in product(left, right)}
        if quotient <= represented:
            feasible.add((carrier(left), carrier(right)))
    frontier = sorted(p for p in feasible if not any(
        q != p and q[0] <= p[0] and q[1] <= p[1] for q in feasible))
    assert frontier == [(2, 4), (4, 2)]
    print('[[4,2,2]]: 4489 Pauli-space pairs; full-algebra minima', frontier)


def check_logical_subspaces():
    # In local Bell coordinates a normalizer pair has equal X translations,
    # and its logical Z label is the sum of its two local Z labels.
    spaces = local_spaces()
    qubit_spaces = [s for s in spaces if carrier(s) <= 2]
    attainable = []
    for left, right in product(qubit_spaces, repeat=2):
        attainable.append({(a & 3) | ((a ^ b) & 12) for a, b in product(left, right)
                           if (a & 3) == (b & 3)})
    accepted = 0
    for space in spaces:
        translations = {s & 3 for s in space}
        isotropic = all(commutes(s, t) for s, t in product(space, repeat=2))
        predicted = len(translations) < 4 or (len(space) == 4 and isotropic)
        assert predicted == any(space <= reachable for reachable in attainable)
        accepted += int(predicted)
    print('[[4,2,2]]: all 67 logical spaces; (2,2) feasible for', accepted)


def check_decoder():
    w = (-1 + I * sqrt(3)) / 2
    shifts = [(a, b) for a, b in product(range(3), repeat=2)][:8]
    unitaries = [Matrix(3, 3, lambda i, j: w**((b*j) % 3)
                       if i == (j+a) % 3 else 0) for a, b in shifts]
    for x, y in product(range(8), repeat=2):
        u, v = unitaries[x], unitaries[y]
        assert ((u.H*v).trace() - 3*int(x == y)).expand().simplify() == 0
        # Encoded |x><y| has block U_x U_y^*/3 on the transmitted qutrit.
        decoded_block = u.H * (u*v.H/3) * v
        assert (decoded_block - eye(3)/3).applyfunc(lambda a: a.expand().simplify()) == zeros(3)
    print('qutrit: 64 exact Weyl Gram entries and 64 decoded logical matrix units')


def check_square():
    x = Matrix([[0, 1], [1, 0]])
    z = Matrix.diag(1, -1)
    rho = (eye(16) + kronecker_product(*([x]*4))) * (
        eye(16) + kronecker_product(*([z]*4))) / 16
    for a, b, c, d in [(0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)]:
        mixture = zeros(16)
        for s, t in product(range(2), repeat=2):
            vector = zeros(16, 1)
            for u, v in product(range(2), repeat=2):
                bits = {a: u, b: u ^ s, c: v, d: v ^ s}
                idx = sum(bits[i] << (3-i) for i in range(4))
                vector[idx] = Rational((-1)**(t*(u+v)), 2)
            mixture += vector * vector.T / 4
        assert mixture == rho
    assert rho.rank() == 4 and rho.trace() == 1
    for v in range(4):
        reduced_test = zeros(16)
        mask = 1 << v
        for i, j in product(range(16), repeat=2):
            swap = (i ^ j) & mask
            reduced_test[i, j] = rho[i ^ swap, j ^ swap]
        assert reduced_test.eigenvals() == {Rational(1, 8): 12, Rational(-1, 8): 4}
    print('diamond: three identical pair decompositions; four singleton partial transposes checked')


if __name__ == '__main__':
    check_code()
    check_logical_subspaces()
    check_decoder()
    check_square()
    check_petersen()
