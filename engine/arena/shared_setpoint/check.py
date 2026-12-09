"""Verify the continuum two-cell certificate using only standard-library rationals."""
import argparse
import json
from fractions import Fraction as Q
from itertools import product
from math import ceil, floor
from pathlib import Path

from cone import cone_integrals
from profiles import EXTENT, PRIVATE, SHARED, WIDTH, analytic, exact_quadrature, overlap_squared

CERTIFICATE = Path(__file__).with_name("certificate.json")
CONE_ANGULAR_WIDTH = Q(1, 16)
THRESHOLD = Q(1, 256)
ANGULAR_ENERGY = 3 / CONE_ANGULAR_WIDTH**2


def enclosing_millionths(lower, upper):
    scale = 10**6
    return Q(floor(lower * scale), scale), Q(ceil(upper * scale), scale)


def certify():
    # Entry order is 11, 12, 22 throughout. Dividing stiffness entrywise
    # by mass gives A11, A12/g, A22 without any square-root roundoff.
    mass, mer, low, high = cone_integrals(64)
    target = [
        enclosing_millionths((m + ANGULAR_ENERGY*l)/v, (m + ANGULAR_ENERGY*h)/v)
        for v, m, l, h in zip(mass, mer, low, high)
    ]
    cone_gram = exact_quadrature(Q(1), True)
    flat_gram = exact_quadrature(Q(1), False)
    assert cone_gram == tuple(m*SHARED for m in mass)
    assert flat_gram == analytic(Q(1), False)
    g2 = overlap_squared(cone_gram)
    g0_sq = overlap_squared(analytic(Q(0), False))
    assert g2 == Q(16, 73) and g0_sq == Q(49, 54)
    # Jensen's inequality for 1/W, with W=(s-n)/q and density f_1^2.
    fixed_energy_lower_ratio = (SHARED*flat_gram[0]/cone_gram[0])**2
    assert fixed_energy_lower_ratio == Q(1024, 729)
    assert low[0]/mass[0] > fixed_energy_lower_ratio

    h1, h2 = EXTENT
    normal_cross = 3/(h1*h2*(3-h1/h2))
    offsets = []
    for k, h in zip((0, 2), EXTENT):
        shift = normal_cross - 3/(2*h*h)
        offsets.append((target[k][0]-target[1][1]+shift, target[k][1]-target[1][0]+shift))
    K = g0_sq/g2
    t_lo, t_hi = Q("836.60"), Q("836.79")
    # P(T) is affine in each uncertain offset separately at fixed T.
    # The corner tests cover their entire rectangle, including correlations.
    for a, b in product(*offsets):
        A, B, C = 4-K, (2-K)*(a+b), (1-K)*a*b
        assert A < 0 and C > 0
        assert A*t_lo*t_lo+B*t_lo+C > 0 > A*t_hi*t_hi+B*t_hi+C

    w_lo, w_hi = Q("0.04233"), Q("0.04235")
    assert w_lo*w_lo < 3/(2*t_hi) < 3/(2*t_lo) < w_hi*w_hi
    ratios = []
    for bounds, p in zip(offsets, PRIVATE):
        assert t_lo+min(bounds) > 0
        # T/(T+a) is monotone in either input with the other fixed.
        corners = [t/(t+a) for t, a in product((t_lo, t_hi), bounds)]
        ratios.append(enclosing_millionths(min(corners), max(corners)))
        assert min(corners) > 0 and w_hi*(1+max(corners)) < abs(p-SHARED)

    energy_lo = target[1][0]-t_hi-normal_cross
    energy_hi = target[1][1]-t_lo-normal_cross
    assert 393199 < energy_lo < energy_hi < 393201
    assert 3/energy_lo < THRESHOLD**2
    # Restoring E=3/ell^2 matches the missing scalar energy exactly.
    # With the old common hat E=768, the operator difference is scalar.
    assert ANGULAR_ENERGY == 768 < energy_lo

    cone_hit = (1-THRESHOLD/CONE_ANGULAR_WIDTH)**3
    assert cone_hit == Q(3375, 4096)
    flat_hit = Q(0)  # certified support ell < THRESHOLD above

    # Meridional slab, independent of angular half-width. Every cone lobe
    # misses; the entire slab lies inside only the shared flat lobe.
    left, right = Q(1, 128), Q(1, 64)
    assert WIDTH < left < right < w_lo
    for p, (_, r_hi) in zip(PRIVATE, ratios):
        for half_width in (WIDTH, w_hi*r_hi):
            assert p+half_width < SHARED+left or p-half_width > SHARED+right
    beta_lo = ((1-left/w_lo)**3-(1-right/w_hi)**3)/2
    beta_hi = ((1-left/w_hi)**3-(1-right/w_lo)**3)/2
    assert 0 < beta_lo < beta_hi < 1
    native_bounds = [(Q(".082"), Q(".084")), (Q(".061"), Q(".063"))]
    inverse_widths = [(1/(1+hi), 1/(1+lo)) for lo, hi in ratios]
    for (lo, hi), (u_lo, u_hi) in zip(native_bounds, inverse_widths):
        assert lo < beta_lo*u_lo < beta_hi*u_hi < hi

    # The effect in native coordinates is beta [[u1,g],[g,u2]].
    # u1*u2=1/K exactly by the matched Gram equation. Isolate both
    # generalized eigenvalues via the signs of det(effect - t G).
    sum_lo, sum_hi = map(sum, zip(*inverse_widths))
    det_coeff = 1/K - g2
    assert det_coeff > 0 and sum_lo > 2*g2
    eigen_bounds = [(Q(".0055"), Q(".0065")), (Q(".096"), Q(".098"))]
    for t, sign in zip((*eigen_bounds[0], *eigen_bounds[1]), (1, -1, -1, 1)):
        leading = (1-g2)*t*t
        lower = leading - t*beta_hi*(sum_hi-2*g2) + beta_lo**2*det_coeff
        upper = leading - t*beta_lo*(sum_lo-2*g2) + beta_hi**2*det_coeff
        assert (lower if sign == 1 else -upper) > 0

    return {
        "cone_gram_squared_off_diagonal": str(g2),
        "cone_mass_11_12_22": list(map(str, mass)),
        "cone_meridional_stiffness_unnormalized_11_12_22": list(map(str, mer)),
        "cone_total_stiffness_over_mass_entry_bounds": [list(map(str, row)) for row in target],
        "fixed_hat_cone_cell_1_angular_energy_over_flat_lower_bound": str(fixed_energy_lower_ratio),
        "compact_cell_port": {
            "dimension": 2, "prepared_state": "compact unit vector z",
            "compact_footprint_drive": "sqrt(G) u", "raw_amplitude_return": "sqrt(G) z",
            "whitened_cell_probability": "abs(z_i)^2",
            "full_match": "equal G and A", "fixed_hat_match": "equal G and A modulo a scalar times G",
        },
        "full_flat_match": {
            "T_bounds": [str(t_lo), str(t_hi)],
            "shared_half_width_bounds": [str(w_lo), str(w_hi)],
            "private_to_shared_width_bounds": [list(map(str, r)) for r in ratios],
            "angular_energy_bounds": [393199, 393201],
        },
        "angular_bin": {
            "input": "normalized interior state", "output": "binary position click",
            "threshold": str(THRESHOLD), "cone": str(cone_hit),
            "full_flat": str(flat_hit), "fixed_hat_flat": str(cone_hit),
        },
        "meridional_slab": {
            "offsets_from_shared": [str(left), str(right)], "cone": "0",
            "either_flat_native_probability_bounds": [list(map(str, r)) for r in native_bounds],
            "either_flat_effect_eigenvalue_bounds": [list(map(str, r)) for r in eigen_bounds],
        },
    }


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", action="store_true", help="print the recomputed certificate as JSON")
    args = parser.parse_args()
    result = certify()
    if args.emit:
        print(json.dumps(result, indent=2))
        return
    if result != json.loads(CERTIFICATE.read_text()):
        raise ValueError("Recomputed shared-setpoint certificate differs from certificate.json")
    print("Full flat match: same Gram and projected stiffness, same compact cell ports at every time.")
    print("Fixed angular hat: matched generators differ only by a scalar energy offset.")
    print("Angular bulk bin: cone 3375/4096, full flat 0. Meridional slab: cone 0, either flat > 0 for every state.")


if __name__ == "__main__":
    main()
