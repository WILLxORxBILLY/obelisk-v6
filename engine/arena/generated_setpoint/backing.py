"""A flat interface and one tilted grounded wall can match both cone returns."""
from fractions import Fraction as F

if __package__:
    from .bounds import P, Q, PI_LO, PI_HI, SQRT2_LO, SQRT2_HI, certificate
else:
    from bounds import P, Q, PI_LO, PI_HI, SQRT2_LO, SQRT2_HI, certificate


def backing_certificate(cone=None):
    """Bracket an exact image-kernel match using only rational inequalities.

    Write D for the pad center distance, x for position along that line,
    and d(x)=beta*(B+x) for the distance below the grounded wall. The private
    and shared pad centers are at 0 and D. The image of a normal dipole below
    a Dirichlet plane gives an on-interface magnitude kernel

      beta*sqrt(1-beta^2)*(B+x_receiver) /
      (2*pi*(rho^2+4*beta^2*(B+x_receiver)*(B+x_source))^(3/2)),

    where rho is the lateral separation. The emitted tent has area integral
    a^2. Both received tents are normalized to unit integral.
    """
    cone = certificate() if cone is None else cone
    a = F(cone["pad_half_side"])
    distance_lo, distance_hi = (Q-P)*SQRT2_LO, (Q-P)*SQRT2_HI
    beta_lo, beta_hi = F(1, 10**10), F(1, 100)
    cone_reverse = tuple(map(F, cone["absolute_return_per_unit_peak_jump"]["shared_to_private"]["matched_tent"]))
    cone_ratio = tuple(map(F, cone["matched_tent_forward_over_reverse"]))

    # B/D ranges from 2 to 4. Coordinate offsets within each square lie
    # in [-a,a]. These estimates hold for every pair and every B.
    private_lo, private_hi = 2*distance_lo-a, 4*distance_hi+a
    shared_hi = 5*distance_hi+a
    product_hi = private_hi*shared_hi
    rho_lo = distance_lo-2*a
    rho_hi = distance_hi+4*a  # the two coordinate differences bound the norm
    if not 0 < a < rho_lo or private_lo <= 0:
        raise ValueError("Pads outside the admissible wedge")

    # For fixed B, beta * d(log kernel)/d beta equals
    # 1-beta^2/(1-beta^2) - 12*beta^2*XY/(rho^2+4*beta^2*XY),
    # where XY=(B+x_receiver)*(B+x_source)>0.
    monotonicity = 1-beta_hi**2/(1-beta_hi**2)-12*beta_hi**2*product_hi/rho_lo**2
    if monotonicity <= F(9, 10):
        raise ValueError("Could not certify strict tilt monotonicity")

    # At each beta endpoint bound every reverse kernel, then integrate.
    small_tilt_hi = a**2 * beta_lo * private_hi / (2*PI_LO*rho_lo**3)
    # sqrt(1-beta^2) >= 1-beta^2 and
    # sqrt(rho^2+4*beta^2*XY) <= rho+2*beta*sqrt(XY) <= rho+2*beta*shared_hi.
    image_distance_hi = rho_hi + 2*beta_hi*shared_hi
    large_tilt_lo = (a**2 * beta_hi * (1-beta_hi**2) * private_lo
                     / (2*PI_HI*image_distance_hi**3))
    if not small_tilt_hi < cone_reverse[0] <= cone_reverse[1] < large_tilt_lo:
        raise ValueError("Reverse target outside the tilt bracket")

    # The ratio is a weighted mean of (B+x_shared)/(B+x_private).
    # At B=2D every pointwise ratio exceeds the cone upper bound. At B=4D
    # each is below its lower bound, including at the unique tilt matching
    # the reverse return. That tilt depends continuously on B by strict
    # monotonicity, continuity and compactness of the bracket.
    ratio_at_two_lo = (3*distance_lo-a)/(2*distance_hi+a)
    ratio_at_four_hi = (5*distance_hi+a)/(4*distance_lo-a)
    if not ratio_at_four_hi < cone_ratio[0] <= cone_ratio[1] < ratio_at_two_lo:
        raise ValueError("Could not bracket directional ratio along the reverse match")

    # Fixed shorter fractions are outward bounds on the computed quantities.
    # The endpoint comparisons above always use the full rational values.
    if not (small_tilt_hi < F(1, 10**14) and large_tilt_lo > F(1, 10**8)
            and ratio_at_two_lo > F(149, 100) and ratio_at_four_hi < F(126, 100)):
        raise ValueError("Published coarse bounds no longer hold for these pads")
    # A second match keeps the wall farther away. Now the small parameter
    # is gamma=sqrt(1-beta^2), its normal's component along the dipole.
    # The kernel numerator is gamma*sqrt(1-gamma^2)*X. Its denominator
    # decreases as gamma grows, so gamma*d(log kernel)/d gamma exceeds
    # 1-gamma^2/(1-gamma^2). The pointwise forward/reverse ratio is unchanged.
    perpendicular_large_lo = (a**2 * beta_hi * (1-beta_hi**2) * private_lo
                              / (2*PI_HI*(rho_hi+2*shared_hi)**3))
    if not (F(1, 10**11) < perpendicular_large_lo and cone_reverse[1] < perpendicular_large_lo):
        raise ValueError("Could not bracket reverse target with the distant wall")
    return {
        "B_over_pad_center_distance": ["2", "4"],
        "wall_normal_tangential_component_magnitude": [str(beta_lo), str(beta_hi)],
        "beta_times_log_magnitude_derivative_lower_bound": "9/10",
        "reverse_at_small_tilt_upper_bound": str(F(1, 10**14)),
        "reverse_at_large_tilt_lower_bound": str(F(1, 10**8)),
        "forward_over_reverse_at_B_over_D_2_lower_bound": "149/100",
        "forward_over_reverse_at_B_over_D_4_upper_bound": "63/50",
        "almost_perpendicular_wall": {
            "wall_normal_component_along_dipole": [str(beta_lo), str(beta_hi)],
            "reverse_at_small_parameter_upper_bound": str(F(1, 10**14)),
            "reverse_at_large_parameter_lower_bound": str(F(1, 10**11)),
        },
    }


def numerical_witness(order=8, *, almost_perpendicular=False):
    """Locate one witness by finite-pad quadrature independently of the bounds."""
    import numpy as np
    from scipy.optimize import brentq
    if __package__:
        from .replay import both_directions, patch_quadrature
    else:
        from replay import both_directions, patch_quadrature

    distance = float((Q-P))*np.sqrt(2.)
    private, across, send, _ = patch_quadrature(order)
    shared = distance + private
    rho2 = (shared[:, None]-private[None, :])**2+(across[:, None]-across[None, :])**2
    weights = np.outer(send, send/send.sum()) / (2*np.pi)
    target = -both_directions("cone", order)[:, 0]

    def orientation(parameter):
        complement = np.sqrt(1-parameter**2)
        return (complement, parameter) if almost_perpendicular else (parameter, complement)

    def returns(B, parameter):
        beta, gamma = orientation(parameter)
        x, y = B+shared[:, None], B+private[None, :]
        common = beta*gamma*weights/(rho2+4*beta**2*x*y)**1.5
        return np.array([np.sum(x*common), np.sum(y*common)])

    def tilt(B):
        return brentq(lambda b: returns(B, b)[1]-target[1], 1e-10, 1e-2,
                      xtol=1e-20, rtol=1e-13)

    B = brentq(lambda d: returns(d, tilt(d))[0]-target[0], 2*distance, 4*distance,
               xtol=1e-13, rtol=1e-13)
    parameter = tilt(B)
    beta, gamma = orientation(parameter)
    matched = returns(B, parameter)
    np.testing.assert_allclose(matched, target, atol=0, rtol=1e-12)
    # Rationalize the difference of the direct and image monopoles near
    # the almost parallel wall. The weights above contain 1/(2*pi).
    product = 4*beta**2*(B+shared[:, None])*(B+private[None, :])
    direct = np.sqrt(rho2)
    image = np.sqrt(rho2+product)
    monopole = np.sum(weights*product / (2*direct*image*(direct+image)))
    free_plane = np.sum(weights/(2*direct))
    cone_monopole = both_directions("cone", order)[0, 1]
    if not 0 < monopole < free_plane < cone_monopole:
        raise ValueError("Inconsistent calibrated monopole comparison")
    return {"B_over_distance": float(B/distance), "beta": float(beta), "gamma": float(gamma),
            "private_center_distance_to_grounded_wall": float(beta*B),
            "unit_coefficient_monopole": float(monopole),
            "relative_conductivity_fitting_all_three": float(monopole/cone_monopole),
            "forward_reverse_magnitudes": matched.tolist()}


if __name__ == "__main__":
    import argparse
    import json
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--deep", action="store_true", help="locate a numerical witness")
    args = parser.parse_args()
    print(json.dumps(backing_certificate(), indent=2))
    if args.deep:
        for perpendicular in (False, True):
            print(json.dumps(numerical_witness(almost_perpendicular=perpendicular), indent=2))
