"""Two calibrated surface pads on cell 1, with delayed finite-duration drive and read.

Optional numerical replay. Requires NumPy and SciPy. Use model length and time
units, and run from the shared-setpoint directory or by script path.
"""
from math import pi, sqrt

import numpy as np
from scipy.linalg import expm
from scipy.optimize import brentq

from dynamics import assemble, grid, tents
from profiles import EXTENT, PRIVATE, SHARED, WIDTH
from terminal_rival import required_tangential, unchanged_extents

PAD_HALF_LENGTH = 1 / 1024


def rematched_flat(gram, root, cone_h):
    """Solve the existing flat matching equations with the cone as target."""
    target = root @ cone_h @ root
    h1, h2 = map(float, EXTENT)
    normal_cross = 3 / (h1 * h2 * (3 - h1 / h2))
    off = target[0, 1] / gram[0, 1]
    shifts = np.diag(target) - off - 3 / (2 * np.array([h1, h2])**2) + normal_cross

    def flat_overlap_error(t):
        ratios = t / (t + shifts)
        return (49 / 54) / np.prod(1 + ratios) - gram[0, 1]**2

    # Existing rational brackets for the unique admissible root.
    t = brentq(flat_overlap_error, 836.60, 836.79)
    ratios = t / (t + shifts)
    width = sqrt(3 / (2 * t))
    angular_energy = off - t - normal_cross
    angular_width = sqrt(3 / angular_energy)
    return width, ratios, angular_width, 0.


def deformed_flat(gram, root, cone_h):
    """Locate the certified root that permits the homogeneous value-only rematch."""
    target = root @ cone_h @ root
    off = target[0, 1] / gram[0, 1]
    def parameters(k):
        _, ratios, (n1, n2, nc) = unchanged_extents(k, gram[0, 1]**2, 24/73)
        t1 = required_tangential(target[0, 0], off, n1, nc, ratios[0])
        t2 = required_tangential(target[1, 1], off, n2, nc, ratios[1])
        return t1-t2, t2, nc, ratios

    k = brentq(lambda val: parameters(val)[0], -0.05, -0.03, xtol=1e-14)
    _, t, nc, ratios = parameters(k)
    return sqrt(3/(2*t)), ratios, sqrt(3/(off-t-nc)), k


def fixture_integrals(cone, width, ratios, angular_width, k, order):
    """Quadrature of the full 3D Gram, gradient form and both surface averages."""
    q = float(SHARED)
    private = tuple(map(float, PRIVATE))
    centers = (private[0], q)
    knots = [q-width, q, q+width]
    for p, ratio in zip(private, ratios):
        knots.extend((p-ratio*width, p, p+ratio*width))
    s, ds = grid(knots, order)
    n, dn = grid([0., *map(float, EXTENT)], order)
    x, dx = grid([-angular_width, 0., angular_width], order)
    angular_mass = dx @ tents(x, 0., angular_width)[0]**2
    meridional_dv = 2 * np.outer(ds, dn)
    warp = (s[:, None]-n[None, :]) / q if cone else 1.
    meridional_dv = meridional_dv * warp

    # Identical Euclidean squares of area (2*PAD_HALF_LENGTH)^2 in the two
    # developed surfaces. The 45° cone develops with slant radius sqrt(2)*s
    # and planar polar angle theta/sqrt(2). No square approaches the apex.
    offsets, weights = grid([-PAD_HALF_LENGTH, 0., PAD_HALF_LENGTH], order)
    area = (2 * PAD_HALF_LENGTH)**2
    rows = np.empty((2, 2))
    fields, along_grad, normal_grad = [], [], []
    for j, (p, ratio, extent) in enumerate(zip(private, ratios, map(float, EXTENT))):
        def along(pos):
            return tents(pos, q, width)[0] + tents(pos, p, ratio*width)[0]
        base, dbase = tents(n, 0., extent)
        shape = k if j == 0 else 0.
        factor = 1 + shape*n/extent
        normal = base*factor
        normal_slope = dbase*factor + base*shape/extent
        mode = np.outer(along(s), normal)
        norm = sqrt(np.sum(meridional_dv * mode**2) * angular_mass)
        fields.append(mode / norm)
        ds_lobes = tents(s, q, width)[1] + tents(s, p, ratio*width)[1]
        along_grad.append(np.outer(ds_lobes, normal) / norm)
        normal_grad.append(np.outer(along(s), normal_slope) / norm)
        for i, center in enumerate(centers):
            radial_center = sqrt(2) * center
            integral = 0.
            for v, dv in zip(offsets, weights):
                # Radial coordinate of the tent's peak as a function of v.
                peak = -v*v/(sqrt(radial_center**2-v*v)+radial_center) if cone else 0.
                l, dl = grid([-PAD_HALF_LENGTH, peak, PAD_HALF_LENGTH], order)
                if cone:
                    radius = radial_center + l
                    s_pad = np.hypot(radius, v) / sqrt(2)
                    x_pad = q * sqrt(2) * np.arctan2(v, radius)
                else:
                    s_pad, x_pad = center + l/sqrt(2), v
                values = along(s_pad) * tents(x_pad, 0., angular_width)[0]
                integral += dv * (dl @ values)
            rows[i, j] = integral / (area * norm)
    def form(values, weight):
        return np.einsum("aij,bij,ij->ab", values, values, weight)

    mass = form(fields, angular_mass * meridional_dv)
    derivative_mass = dx @ tents(x, 0., angular_width)[1]**2
    angular = form(fields, derivative_mass * meridional_dv / warp**2)
    gradient_weight = angular_mass * meridional_dv / 2
    energy = angular + form(along_grad, gradient_weight) + form(normal_grad, gradient_weight)
    return mass, energy, rows


def transfer(rows, root, h, carrier, delay, width, order):
    """Convolve the measured boundary drive and read windows in the rotating frame."""
    ports = rows @ np.linalg.inv(root)
    h_rot = h - carrier * np.eye(2)
    # Rectangular envelopes of integral one on [0,width] and [delay,delay+width].
    times, weights = grid([0., width], order)
    weights = weights / width
    result = np.zeros((2, 2), dtype=complex)
    for read, wr in zip(delay + times, weights):
        for send, ws in zip(times, weights):
            result += wr * ws * (ports @ expm(-1j * h_rot * (read - send)) @ ports.T)
    return result


def power_ratio(response):
    powers = abs(response)**2
    return sqrt(powers[0, 1]*powers[1, 0] / (powers[0, 0]*powers[1, 1]))


def main():
    gram, _, _, root, laws = assemble(32)
    cone_h = laws["cone, full stiffness"]
    levels = np.linalg.eigvalsh(cone_h)
    carrier = levels.mean()
    delay = 2*pi/(levels[1]-levels[0])
    width = delay / 2
    fixtures = {
        "cone": (float(WIDTH), (1., 1.), 1/16, 0.),
        "flat": rematched_flat(gram, root, cone_h),
        "deformed flat": deformed_flat(gram, root, cone_h),
    }
    # T tests both terminals. 3T/2 adds a shared-pad-only test. The
    # nonspecial delay 1.27T checks the rematch on a complex-valued response.
    delays = (delay, 1.5*delay, 1.27*delay)
    inverse = np.linalg.inv(root)
    reference = {}
    print(f"Carrier {carrier:.12g}, delay {delay:.12g}, window length {width:.12g}")
    for name, fixture in fixtures.items():
        replays = []
        for order in (8, 16):
            mass, energy, rows = fixture_integrals(name == "cone", *fixture, order)
            np.testing.assert_allclose(mass, gram, rtol=0, atol=1e-13)
            h = inverse @ energy @ inverse
            np.testing.assert_allclose(h, cone_h, rtol=0, atol=1e-7)
            replays.append([transfer(rows, root, h, carrier, d, width, order) for d in delays])
        np.testing.assert_allclose(*replays, rtol=1e-10, atol=4e-7)
        at_t, at_later, at_generic = replays[-1]
        np.testing.assert_allclose(at_t, at_t.real, rtol=0, atol=1e-5)
        ratio = power_ratio(at_t)
        if name == "flat":
            if not 0.53641 < ratio < 0.53646:
                raise ArithmeticError(f"Flat response outside certified interval: {ratio}")
        else:
            np.testing.assert_allclose(ratio, 2401/4453, rtol=0, atol=1e-10)
        scaled = np.diag([1.7j, -0.4]) @ at_t @ np.diag([2.1, 0.7j])
        np.testing.assert_allclose(power_ratio(scaled), ratio, rtol=0, atol=1e-14)
        shared_power = abs(at_later[1, 1]/at_t[1, 1])**2
        # Derived independently in terminal_timing.py using rational intervals.
        lo, hi = ((0.178558, 0.178729) if name == "flat" else (0.182840, 0.182946))
        if not lo < shared_power < hi:
            raise ArithmeticError(f"{name} outside its shared-pad timing enclosure")
        print(f"{name}, at T, rows receive and columns drive [p,q]:\n{at_t.real}")
        print(f"cross ratio {ratio:.12f}, shared-pad power 3T/2 vs T {shared_power:.12f}")
        print(f"complex shared amplitudes at T and 3T/2: {at_t[1,1]}, {at_later[1,1]}")
        if name == "cone":
            reference = {"rows": rows, "responses": replays[-1], "shared_power": shared_power}
        elif name == "deformed flat":
            gains = np.diag(reference["rows"][:, 0] / rows[:, 0])
            np.testing.assert_allclose(gains @ rows, reference["rows"], rtol=1e-12, atol=1e-10)
            for observed, expected in zip(replays[-1], reference["responses"]):
                np.testing.assert_allclose(gains @ observed @ gains, expected, rtol=1e-10, atol=2e-5)
            np.testing.assert_allclose(shared_power, reference["shared_power"], rtol=1e-10)
            print(f"inward deformation k={fixture[3]:.12g}, terminal gains {gains.diagonal()}")
            print(f"complex rematched two-terminal response at 1.27T:\n{gains @ at_generic @ gains}")


if __name__ == "__main__":
    main()
