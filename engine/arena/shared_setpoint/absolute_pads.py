"""Certify absolute value-only pad returns for a homogeneous two-mode flat rival."""
import argparse
import json
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from math import isqrt
from pathlib import Path

from profiles import PRIVATE, SHARED, WIDTH
from terminal_rival import outward, required_tangential, unchanged_extents

HERE = Path(__file__).resolve().parent
PAD = F(1, 1024)
CONE_ANGULAR = F(1, 16)
SHOULDERS = (F(1, 20), F(1, 10))


@dataclass(frozen=True)
class Interval:
    lo: F
    hi: F

    def __post_init__(self):
        if self.lo > self.hi:
            raise ValueError("Inverted bounds")

    def __add__(self, other):
        other = interval(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + -interval(other)

    def __rsub__(self, other):
        return interval(other) + -self

    def __mul__(self, other):
        other = interval(other)
        corners = [x*y for x, y in product((self.lo, self.hi), (other.lo, other.hi))]
        return Interval(min(corners), max(corners))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = interval(other)
        if other.lo <= 0 <= other.hi:
            raise ValueError("Possible zero denominator")
        return self * Interval(1/other.hi, 1/other.lo)

    def __rtruediv__(self, other):
        return interval(other) / self

    def sqrt(self):
        if self.lo < 0:
            raise ValueError("Negative radicand")
        scale = 10**12
        left = isqrt(int(self.lo*scale**2))
        right = isqrt(int(self.hi*scale**2))
        right += right**2 < self.hi*scale**2
        return Interval(F(left, scale), F(right, scale))

    def decimals(self, places=6):
        return outward((self.lo, self.hi), places)


def interval(x):
    return x if isinstance(x, Interval) else Interval(F(x), F(x))


def flat_fit(fixture):
    """Narrow the old sign bracket to enclose the absolute norm of mode one."""
    targets = [Interval(*map(F, row)) for row in fixture["cone_total_stiffness_over_mass_entry_bounds"]]
    diagonal1, cross, diagonal2 = targets
    masses = tuple(map(F, fixture["cone_mass_11_12_22"]))
    g2, u = F(fixture["cone_gram_squared_off_diagonal"]), masses[1]/masses[2]
    bracket = Interval(F("-0.0433"), F("-0.0428"))
    endpoint_signs = []
    for k in (bracket.lo, bracket.hi):
        _, (l1, l2), (n1, n2, nc) = unchanged_extents(k, g2, u)
        # For fixed k the difference is affine in the three uncertain target entries.
        residuals = [required_tangential(a, d, n1, nc, l1) - required_tangential(b, d, n2, nc, l2)
                     for a, d, b in product(*[(t.lo, t.hi) for t in targets])]
        endpoint_signs.append(Interval(min(residuals), max(residuals)))
    if not endpoint_signs[0].lo > 0 > endpoint_signs[1].hi:
        raise ValueError("Missing sign change in refined flat-fit bracket")
    (normal_mass, _, _), (l1, l2), (n1, n2, nc) = unchanged_extents(bracket, g2, u)
    # Both stiffness equations must be continuous throughout the bracket.
    if not 0 < l1.lo <= l1.hi < 1 < l2.lo:
        raise ValueError("Possible inadmissible or singular flat width")
    tangent = required_tangential(diagonal2, cross, n2, nc, l2)
    width = (interval(3)/(2*tangent)).sqrt()
    angular = (3/(cross-tangent-nc)).sqrt()
    # Squared 3D norms have the same factor from meridional measure and
    # angular tent integration. The old cone certificate removes this factor.
    norm_ratio = (F(2, 3)*width*(1+l1)*normal_mass*angular/(masses[0]*CONE_ANGULAR)).sqrt()
    return bracket, endpoint_signs, width, l1, angular, norm_ratio


def cone_pad(center):
    """Bound the original cone's square-area average before bulk normalization."""
    root2 = interval(2).sqrt()
    radius = root2*center
    near = radius-PAD
    # For square coordinates l,v, s differs from center+l/sqrt(2) by at
    # most ds. x differs from q*v/center by at most dx, using
    # |atan(t)-t| <= |t|^3/3. Both tent factors take values in [0,1].
    ds = PAD**2/(2*root2*near)
    dx = SHARED*root2*(PAD**2/(radius*near) + PAD**3/(3*near*near*near))
    if not (PAD/root2+ds).hi < WIDTH or not (SHARED*PAD/center+dx).hi < CONE_ANGULAR:
        raise ValueError("Cone pad leaves the target lobe")
    affine = (1-PAD/(2*root2*WIDTH))*(1-(SHARED/center)*PAD/(2*CONE_ANGULAR))
    error = ds/WIDTH + dx/CONE_ANGULAR
    return Interval(affine.lo-error.hi, affine.hi+error.hi)


def certify():
    fixture = json.loads((HERE/"certificate.json").read_text())
    bracket, signs, width, private_ratio, angular, norm_ratio = flat_fit(fixture)
    z = PAD/angular
    old_average = 1-z/2
    low, high = SHOULDERS
    if not (z.hi < (1-high)/(1+high+high**2) and angular.hi*(1+1/low) < F(1, 8)):
        raise ValueError("Pad leaves the steep segment or angular support leaves the chart")

    def new_relative_mean(h):
        # In the upper segment the new physical slope is (1+h+h^2)/ell.
        return (1-(1+h+h*h)*z/2)/old_average

    stronger, weaker = new_relative_mean(high), new_relative_mean(low)
    pads = {}
    for name, center, radial_width in (("private", PRIVATE[0], width*private_ratio),
                                       ("shared", SHARED, width)):
        flat_radial = 1-PAD/(2*interval(2).sqrt()*radial_width)
        target = cone_pad(center)*norm_ratio/(flat_radial*old_average)
        if not 0 < stronger.hi < target.lo <= target.hi < weaker.lo < 1:
            raise ValueError(f"Unbracketed flat shoulder for {name} pad")
        # h+h²=(1-ratio)(2/z-1). The positive root is unique.
        shoulder = ((1+4*(1-target)*(2/z-1)).sqrt()-1)/2
        if not low < shoulder.lo <= shoulder.hi < high:
            raise ValueError("Shoulder root outside its admissible interval")
        pads[name] = {"cone_over_old_flat_row": target.decimals(),
                      "new_flat_shoulder_height": shoulder.decimals()}
    return {"old_flat_inward_root_bracket": bracket.decimals(4),
            "old_flat_left_and_right_residuals": [x.decimals() for x in signs],
            "new_over_old_mean_at_shoulder_0.05": weaker.decimals(),
            "new_over_old_mean_at_shoulder_0.10": stronger.decimals(),
            "absolute_pad_matches": pads}


def replay():
    """Numerically integrate both angular moments, calibrated pads and pulse returns."""
    import numpy as np
    from dynamics import assemble, grid
    from profiles import EXTENT
    from terminal_pulses import deformed_flat, fixture_integrals, transfer

    gram, _, _, root, laws = assemble(32)
    h = laws["cone, full stiffness"]
    flat = deformed_flat(gram, root, h)
    w, ratios, ell, _ = flat
    unit_cone = fixture_integrals(True, float(WIDTH), (1., 1.), float(CONE_ANGULAR), 0., 16)[2]
    flat_mass, flat_energy, old_rows = fixture_integrals(False, *flat, 16)
    row_ratios = unit_cone[:, 0]/old_rows[:, 0]
    shoulders = (np.sqrt(1+4*(1-row_ratios)*(2*ell/float(PAD)-1))-1)/2
    new_rows = np.zeros_like(old_rows)
    for i, shoulder in enumerate(shoulders):
        slope = 1+shoulder+shoulder**2
        turn = ell*(1-shoulder)/slope
        end = turn+ell/shoulder
        def shape(x):
            return np.where(x <= turn, 1-slope*x/ell, shoulder-shoulder**2*(x-turn)/ell)
        x, dx = grid([0., turn, end], 8)
        squared_norm = 2*dx @ shape(x)**2
        squared_gradient = 2*dx @ (np.where(x <= turn, slope, shoulder**2)/ell)**2
        np.testing.assert_allclose([squared_norm, squared_gradient], [2*ell/3, 2/ell], rtol=2e-13)
        t, dt = grid([0., float(PAD)], 16)
        angular_mean = dt @ shape(t)/float(PAD)
        # Direct flat square-area averages. Native normalization includes both
        # meridional lobes of the cell, the normal depth and the angular norm.
        for j, (ratio, extent) in enumerate(zip(ratios, map(float, EXTENT))):
            if i == 0 and j == 1:
                continue
            radial_width = w*(ratio if i == 0 else 1)
            radial_mean = dt @ (1-t/(np.sqrt(2)*radial_width))/float(PAD)
            n, dn = grid([0., extent], 16)
            mode = (1-n/extent)*(1+(flat[3] if j == 0 else 0.)*n/extent)
            norm = np.sqrt(2*(2*w/3)*(1+ratio)*(dn @ mode**2)*squared_norm)
            new_rows[i, j] = angular_mean*radial_mean/norm
    np.testing.assert_allclose(flat_mass, gram, rtol=0, atol=1e-12)
    inverse = np.linalg.inv(root)
    flat_h = inverse @ flat_energy @ inverse
    np.testing.assert_allclose(flat_h, h, rtol=0, atol=1e-7)
    np.testing.assert_allclose(new_rows, unit_cone, rtol=1e-12, atol=1e-12)
    energies = np.linalg.eigvalsh(h)
    delay = 2*np.pi/(energies[1]-energies[0])
    for multiple in (1., 1.27, 1.5):
        args = (energies.mean(), multiple*delay, delay/2, 12)
        np.testing.assert_allclose(transfer(new_rows, root, flat_h, *args),
                                   transfer(unit_cone, root, h, *args), rtol=1e-9, atol=2e-5)
    print("Shoulder heights (private, shared):", shoulders)
    print("Unit-gain surface averages (rows private, shared) in the normalized native basis:")
    print(new_rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--deep", action="store_true", help="also perform independent numerical integration")
    args = parser.parse_args()
    actual = certify()
    if actual != json.loads((HERE/"absolute-certificate.json").read_text()):
        raise ValueError("Absolute pad result differs from recorded certificate")
    print(json.dumps(actual, indent=2))
    if args.deep:
        replay()
