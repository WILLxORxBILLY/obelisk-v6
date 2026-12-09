"""Exact bounds for the two receive windows at the shared surface pad."""
from fractions import Fraction

from check import enclosing_millionths


def timing_certificate(fixture, g_squared, cone_u, flat_u_range):
    """Certify P(3T/2)/P(T) after one pulse, with T the inverse gap times 2π.

    In the basis (φ1, g φ2), the surface row is proportional to (1,u).
    The bulk Gram is [[1,k],[k,k]] for k=g². Subtracting (A12/g) times
    the Gram from the native stiffness leaves diag(a,k b). The two powers
    give the squared difference of modal weights divided by their squared sum.
    """
    diag1, cross, diag2 = [
        tuple(map(Fraction, bounds))
        for bounds in fixture["cone_total_stiffness_over_mass_entry_bounds"]
    ]
    k = g_squared
    a_lo, a_hi = diag1[0] - cross[1], diag1[1] - cross[0]
    b_lo, b_hi = diag2[0] - cross[1], diag2[1] - cross[0]
    sum_lo, sum_hi = a_lo + b_lo, a_hi + b_hi
    if not (0 < k < 1 and a_lo > 0 > b_hi and sum_lo > 0):
        raise ValueError("The fixture is outside the certified stiffness ranges")

    # The squared energy gap times (1-k)² is (a+b)² + 4(1-k)a(-b).
    gap_lo = sum_lo**2 + 4*(1-k)*a_lo*(-b_hi)
    gap_hi = sum_hi**2 + 4*(1-k)*a_hi*(-b_lo)

    def contrast(u_lo, u_hi):
        if not k < u_lo <= u_hi < 1:
            raise ValueError("The shared-pad direction is outside the certified range")

        # D increases for u>k. N increases in a and b and decreases in u
        # here, since a>0>b and k<u<1. The normalized energy expectation
        # of the pad above the midpoint, times 2(1-k), is 2N/D-(a+b).
        def denominator(u):
            return 1 - 2*u + u*u/k

        def numerator(a, b, u):
            return a*(1-u)**2 + b*(u-k)**2/k

        n_lo = numerator(a_lo, b_lo, u_hi)
        n_hi = numerator(a_hi, b_hi, u_lo)
        centered_lo = 2*n_lo/denominator(u_hi) - sum_hi
        centered_hi = 2*n_hi/denominator(u_lo) - sum_lo
        if n_lo <= 0 or centered_lo <= 0:
            raise ValueError("Could not certify the sign of the shared-pad energy contrast")
        return enclosing_millionths(centered_lo**2/gap_hi, centered_hi**2/gap_lo)

    cone = contrast(cone_u, cone_u)
    flat = contrast(*flat_u_range)
    if flat[1] >= cone[0]:
        raise ValueError("One shared-pad pulse did not certify disjoint timing ratios")
    return {"cone": list(map(str, cone)), "matched_flat": list(map(str, flat))}
