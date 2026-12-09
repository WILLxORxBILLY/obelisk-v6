"""A homogeneous flat rival with value-only contacts, certified by a sign change."""
from fractions import Fraction as F
from itertools import product
import json
from math import ceil, floor, isqrt
from pathlib import Path

from profiles import EXTENT, PRIVATE, SHARED


def unchanged_extents(k, g2, u):
    """Normal mass and half-gradient integrals of (1-v)(1+k*v) and the old second hat."""
    h1, h2 = EXTENT
    x = h1*(F(1, 3) + k/6 + k*k/30)
    y = h2/3
    z = h1*((3-h1/h2)/6 + k*(2-h1/h2)/12)
    widths = (z*u/(x*g2) - 1, z/(y*u) - 1)
    normal = ((1 + k*k/3)/(2*h1*x), 1/(2*h2*y), 1/(2*h2*z))
    return (x, y, z), widths, normal


def required_tangential(target, cross, normal, normal_cross, private_ratio):
    return (target-cross-normal+normal_cross)*private_ratio/(1-private_ratio)


def outward(bounds, places, *, root=False):
    """Format rational intervals outward; for sqrt use exact integer comparisons."""
    scale = 10**places
    lo, hi = bounds
    if lo > hi:
        raise ValueError("Unordered interval")
    if root:
        if lo < 0:
            raise ValueError("Negative squared width")
        lower = isqrt(floor(lo * scale**2))
        upper = isqrt(floor(hi * scale**2))
        if upper**2 < hi * scale**2:
            upper += 1
    else:
        lower, upper = floor(lo*scale), ceil(hi*scale)
    def render(n):
        integer, decimal = divmod(abs(n), scale)
        return f"{'-' if n < 0 else ''}{integer}.{decimal:0{places}d}"
    return [render(lower), render(upper)]


def sign_change(certificate, mass, g2):
    """All arithmetic is rational. The two endpoint signs hold for the true target."""
    m11, m12, m22 = mass
    if not (m11 > 0 and m22 > 0 and 0 < m12*m12 == g2*m11*m22 < m11*m22):
        raise ValueError("Expected a nondegenerate cone Gram with the specified overlap")
    u = m12/m22
    if not 0 < u < 1:
        raise ValueError("Expected positive terminal directions on the fixture")
    value_ratio = (1-u)**2 / (1-2*u+u*u/g2)
    diag1, cross, diag2 = [tuple(map(F, v)) for v in certificate["cone_total_stiffness_over_mass_entry_bounds"]]
    bracket = (F(-1, 20), F(-3, 100))
    residuals = []
    data = [unchanged_extents(k, g2, u) for k in bracket]
    for (x, y, z), (l1, l2), (n1, n2, n12) in data:
        if z/((1+l2)*y) != u or z*z/((1+l1)*(1+l2)*x*y) != g2:
            raise ValueError("New widths fail to preserve the terminal direction and normalized Gram")
        # At fixed k the residual is affine in all three uncertain target entries.
        residual = [required_tangential(a, d, n1, n12, l1) - required_tangential(b, d, n2, n12, l2)
                    for a, d, b in product(diag1, cross, diag2)]
        residuals.append((min(residual), max(residual)))
    if not (residuals[0][0] > 0 > residuals[1][1]):
        raise ValueError("Could not certify opposite endpoint signs")

    # x'(k)/h1 = 1/6+k/15 and z'(k)/h1 = (2-h1/h2)/12.
    h1, h2 = EXTENT
    if not (bracket[0] < bracket[1] and F(1, 6) + bracket[0]/15 > 0
            and 0 < h1 < h2 and max(map(abs, bracket)) < 1):
        raise ValueError("Uncertified normal mass, cross-mass or extent assumptions")
    (x0, y, z0), _, _ = data[0]
    (x1, _, z1), _, _ = data[1]
    l1_range = (u*z0/(g2*x1)-1, u*z1/(g2*x0)-1)
    l2_range = (z0/(y*u)-1, z1/(y*u)-1)
    if not (0 < l1_range[0] <= l1_range[1] < 1 < l2_range[0] <= l2_range[1]):
        raise ValueError("A width may be negative or a matching equation singular")
    n12_range = (1/(2*h2*z1), 1/(2*h2*z0))
    t_values = [required_tangential(b, d, 1/(2*h2*y), nc, l2)
                for b, d, nc, l2 in product(diag2, cross, n12_range, l2_range)]
    t_lo, t_hi = min(t_values), max(t_values)
    e_lo, e_hi = min(cross)-t_hi-max(n12_range), max(cross)-t_lo-min(n12_range)
    if t_lo <= 0 or e_lo <= 0:
        raise ValueError("Tangential or angular width could fail to exist")
    # At a root T=T2, w²=3/(2T), and ell²=3/E. All widths below are in
    # flat chart coordinates. The physical pad has |delta s| <= a/sqrt(2),
    # |delta x| <= a, so requiring each half-width > a suffices.
    if not PRIVATE[0] < SHARED < PRIVATE[1]:
        raise ValueError("Expected one private lobe on each side of the shared lobe")
    w2 = (3/(2*t_hi), 3/(2*t_lo))
    ell2 = (3/e_hi, 3/e_lo)
    pad = F(1, 1024)
    squared_widths = {"shared_s": w2, "angular_x": ell2}
    for i, (p, (ratio_lo, ratio_hi)) in enumerate(zip(PRIVATE, (l1_range, l2_range)), 1):
        squared_widths[f"private_{i}_s"] = (ratio_lo**2*w2[0], ratio_hi**2*w2[1])
        if (1+ratio_hi)**2*w2[1] >= (p-SHARED)**2:
            raise ValueError("Meridional lobes can overlap")
    if any(bounds[0] <= pad**2 for bounds in squared_widths.values()):
        raise ValueError("Could not certify that the congruent pads fit in their lobes")
    return {
        "inward_shape_parameter_bracket": list(map(str, bracket)),
        "residual_T1_minus_T2_at_left": outward(residuals[0], 3),
        "residual_T1_minus_T2_at_right": outward(residuals[1], 3),
        "private_to_shared_width_ratios": [outward(r, 5) for r in (l1_range, l2_range)],
        "tangential_energy_T_at_root": outward((t_lo, t_hi), 3),
        "angular_energy_E_at_root": outward((e_lo, e_hi), 3),
        "half_widths_at_root": {name: outward(v, 6, root=True) for name, v in squared_widths.items()},
        "physical_pad_half_side": str(pad),
        "value_only_ratio_at_a_root": str(value_ratio),
    }


if __name__ == "__main__":
    fixture = json.loads(Path(__file__).with_name("certificate.json").read_text())
    mass = tuple(map(F, fixture["cone_mass_11_12_22"]))
    print(json.dumps(sign_change(fixture, mass, F(fixture["cone_gram_squared_off_diagonal"])),
                     indent=2))
