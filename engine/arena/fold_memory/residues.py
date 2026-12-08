"""Equal-half cone residue certificates and exact tests of two weight generalizations."""
from argparse import ArgumentParser
from fractions import Fraction
from functools import lru_cache
from itertools import accumulate
from math import factorial, prod


PRIME = 65537
EXPECTED_DETERMINANTS = {4: 33449, 8: 58813, 16: 43292, 32: 41568,
                         33: 37291, 64: 7194, 128: 40449, 256: 6296}
EXPECTED_CONVEX = {2: (1, -1, -1, -1), 3: (1, 1, 1, 1), 4: (10, -4, -1, -22),
                   5: (137, 1, 370, 6813), 6: (2372, -1467996, -1, -139393584)}


def modular_det(rows):
    det = 1
    for j, row in enumerate(rows):
        pivot = next((i for i in range(j, len(rows)) if rows[i][j]), None)
        if pivot is None:
            return 0
        if pivot != j:
            rows[j], rows[pivot] = rows[pivot], row
            det = -det
        row = rows[j]
        det = det * row[j] % PRIME
        inverse = pow(row[j], -1, PRIME)
        for later in rows[j + 1:]:
            scale = later[j] * inverse % PRIME
            if scale:
                for k in range(j + 1, len(row)):
                    later[k] = (later[k] - scale * row[k]) % PRIME
    return det


def checked_polynomials(n):
    """Build exact recurrence rows and check both Bessel ODEs coefficient by coefficient."""
    exact = [[1]]
    for i in range(n):
        previous = exact[i-1] if i else [1]
        following = [0] + [(2*i + 1)*a for a in exact[i]]
        for j, a in enumerate(previous):
            following[j] += a
        exact.append(following)
    facts = [factorial(k) for k in range(2*n+1)]
    for k, polynomial in enumerate(exact):
        for j, a in enumerate(polynomial):
            assert a * (2**j * facts[j] * facts[k-j]) == facts[k+j]
            following = polynomial[j+1] if j < k else 0
            assert 2*(j+1)*following == (k*(k+1) - j*(j+1))*a
        if k:
            m = k - 1
            boundary = [a-b for a, b in zip(polynomial, exact[k-1]+[0])]
            assert boundary[0] == 0
            for j, a in enumerate(boundary[1:]):
                assert a * (2**j * facts[j] * facts[m-j]) == facts[m+1+j]
                following = boundary[j+2] if j < m else 0
                assert 2*(j+1)*following == (m*(m+2) - j*(j+2))*a
    return [[a % PRIME for a in polynomial] for polynomial in exact]


def residue_det(n, polys):
    boundary = [(a - b) % PRIME for a, b in zip(polys[n], polys[n-1] + [0])]
    assert boundary[0] == 0 and boundary[-1] != 0
    leading_inverse = pow(boundary[-1], -1, PRIME)
    modulus = [a * leading_inverse % PRIME for a in boundary[1:]]
    degree = n - 1
    rows = []
    for polynomial in polys[:degree]:
        square = [0] * (2 * len(polynomial) - 1)
        for i, a in enumerate(polynomial):
            for j, b in enumerate(polynomial):
                square[i+j] += a * b
        # The kth diagonal generator divided by x is (x p_k(x)^2)'.
        remainder = [(j+1) * a % PRIME for j, a in enumerate(square)]
        for i in range(len(remainder) - 1, degree - 1, -1):
            leading = remainder[i]
            for j in range(degree):
                index = i - degree + j
                remainder[index] = (remainder[index] - leading * modulus[j]) % PRIME
        rows.append((remainder + [0] * degree)[:degree])
    return modular_det(rows)


def leading_coefficient_checks():
    """Check the odd leading term in the uniform bound directly from coefficients."""
    for m in range(2, 32):
        def top_row(k, j):
            def coefficient(l):
                if l > k:
                    return 0
                return Fraction(factorial(2*k-l), 2**(k-l)*factorial(k-l)*factorial(l))
            convolution = sum(coefficient(l)*coefficient(j-l) for l in range(j+1))
            return Fraction(2*k+1-j, 2*k+1) * convolution / coefficient(0)**2

        def top_modulus(j):
            return Fraction(2**j * factorial(m) * factorial(2*m+1-j),
                            factorial(j)*factorial(m-j)*factorial(2*m+1))

        k = (m+1)//2
        if m % 2 == 0:
            assert top_row(k, 1) - top_modulus(1) == Fraction(2*m*m, (m+1)*(2*m+1))
        else:
            a = top_row(k, 1) - top_modulus(1)
            b = top_row(k, 2) - top_modulus(2) - a*top_modulus(1)
            odd = top_row(k, 3) - top_modulus(3) - a*top_modulus(2) - b*top_row(k-1, 1)
            assert odd == Fraction(-4*(m-1)**2*(m+1)*(2*m*m-2*m+3),
                                   3*m*(m+2)*(2*m-1)*(2*m+1)**2)


def addresses(n):
    return [(i, j) for i in range(n) for j in range(i + 1)]


def difference_rows(weights, midpoint=False):
    """Independent reciprocal q-stencil or physical midpoint faces with radial w."""
    n = len(weights)
    sites = addresses(n)
    pos = {site: k for k, site in enumerate(sites)}
    rows = [[0] * len(sites) for _ in sites]
    for row, (i, j) in zip(rows, sites):
        for k, l, axis, step, sign in ((i+1, j, i, 1, 1), (i-1, j, i, -1, 1),
                                        (i, j+1, j, 1, -1), (i, j-1, j, -1, -1)):
            if (k, l) not in pos:
                continue
            if midpoint:
                rate = Fraction(weights[axis+step] - weights[axis], 2 * weights[axis])
            else:
                rate = weights[axis] * step
            coefficient = sign * rate * (2 if midpoint and i == j else 1)
            row[pos[k, l]] += coefficient
            row[pos[i, j]] -= coefficient
    return rows


def apply_rows(rows, drive):
    return [sum(a * b for a, b in zip(row, drive)) for row in rows]


def witness_checks():
    radial = [12, 15, 20]
    drive = [0, 0, 1, Fraction(5, 4), 2, 2]
    assert apply_rows(difference_rows([Fraction(1, w) for w in radial]), drive) == [0]*6
    physical = apply_rows(difference_rows(radial, midpoint=True), drive)
    assert physical == [0, Fraction(1, 12), Fraction(2, 15), Fraction(1, 16),
                        Fraction(1, 20), 0]
    for n in (3, 5, 7, 9):
        for t in (2, 3, Fraction(7, 5)):
            rows = difference_rows([t**k for k in range(n)], midpoint=True)
            drive = [1+t if i+j < n-1 else 1 if i+j == n-1 else 0
                     for i, j in addresses(n)]
            assert all(value == 0 for value in apply_rows(rows, drive))


def integer_det(rows):
    """Fraction-free Bareiss elimination of an integer matrix."""
    previous, sign = 1, 1
    size = len(rows)
    for j in range(size - 1):
        if not rows[j][j]:
            pivot = next((i for i in range(j+1, size) if rows[i][j]), None)
            if pivot is None:
                return 0
            rows[j], rows[pivot] = rows[pivot], rows[j]
            sign = -sign
        row = rows[j]
        for later in rows[j+1:]:
            multiple = later[j]
            for k in range(j+1, size):
                later[k] = (later[k] * row[j] - multiple * row[k]) // previous
        previous = row[j]
    return sign * rows[-1][-1]


def compositions(total, slots):
    if slots == 1:
        yield (total,)
        return
    for k in range(total + 1):
        for tail in compositions(total-k, slots-1):
            yield (k,) + tail


def convex_coefficients(n):
    """Inspect every coefficient of the homogeneous normalized principal minor."""
    degree = (n-1) * (n-2) // 2

    def normalized_minor(point):
        # Shift each convexity variable by one so the normalization is invertible.
        shifted = [v+1 for v in point]
        reverse_q = list(accumulate([shifted[0], *accumulate(shifted[1:])]))
        q = reverse_q[::-1]
        rows = difference_rows(q)
        cofactor = integer_det([row[1:] for row in rows[1:]])
        divisor = prod(q[1:])**2
        quotient, remainder = divmod(cofactor, divisor)
        assert remainder == 0
        return quotient

    # A forward difference of total order degree extracts the homogeneous
    # coefficient times its multi-factorial. Shifting leaves that layer intact.
    @lru_cache(maxsize=None)
    def difference(order, point):
        axis = next((i for i, k in enumerate(order) if k), None)
        if axis is None:
            return normalized_minor(point)
        lower = list(order)
        lower[axis] -= 1
        right = list(point)
        right[axis] += 1
        return difference(tuple(lower), tuple(right)) - difference(tuple(lower), point)

    zero = (0,) * n
    coeffs = []
    for order in compositions(degree, n):
        coefficient, remainder = divmod(difference(order, zero), prod(map(factorial, order)))
        assert remainder == 0
        if coefficient:
            coeffs.append(coefficient)
    difference.cache_clear()
    return len(coeffs), min(coeffs), max(coeffs), sum(coeffs)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--convex", action="store_true",
                        help="also reconstruct strict-convex cofactor polynomials through n=6")
    args = parser.parse_args()
    witness_checks()
    leading_coefficient_checks()
    print("Checked the two weight conventions, odd-mesh geometric drives and leading terms.")
    polys = checked_polynomials(max(EXPECTED_DETERMINANTS))
    for n, expected in EXPECTED_DETERMINANTS.items():
        det = residue_det(n, polys)
        print(f"n={n}  dimension={n-1}  determinant mod {PRIME}={det}")
        assert det == expected
    if args.convex:
        for n, expected in EXPECTED_CONVEX.items():
            count, least, greatest, total = convex_coefficients(n)
            print(f"n={n}  nonzero coefficients={count}  range=[{least},{greatest}]  sum={total}")
            assert (count, least, greatest, total) == expected and least * greatest > 0


if __name__ == "__main__":
    main()
