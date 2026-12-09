"""Integrate a surface dipole and a monopole over two disjoint setpoint pads.

The receiver reads the ordinary field value. Source density has peak one.
Matched receivers average with the same tent; the uniform control averages
with unit weight over the same physical square. Requires NumPy.
"""

from dataclasses import dataclass
from math import pi, sqrt

import numpy as np
from numpy.polynomial.legendre import leggauss


PRIVATE, SHARED = 3 / 8, 1 / 2
HALF_SIDE = 1 / 1024
SQRT2 = sqrt(2)


def patch_quadrature(order):
    """Product Gauss rules split at each tent's two center lines."""
    nodes, weights = leggauss(order)
    offsets = np.concatenate((nodes - 1, nodes + 1)) * (HALF_SIDE / 2)
    weights = np.tile(weights, 2) * (HALF_SIDE / 2)
    along, across = np.meshgrid(offsets, offsets, indexing="ij")
    area = np.outer(weights, weights).ravel()
    along, across = along.ravel(), across.ravel()
    density = (1 - abs(along) / HALF_SIDE) * (1 - abs(across) / HALF_SIDE)
    source = area * density
    np.testing.assert_allclose([area.sum(), source.sum()], [4*HALF_SIDE**2, HALF_SIDE**2])
    return along, across, source, area


@dataclass
class Pad:
    xyz: np.ndarray
    normal: np.ndarray
    radius: np.ndarray
    angle: np.ndarray


def physical_pad(host, depth, along, across):
    """Map equal physical squares to the 45-degree cone, cylinder or plane."""
    slant = SQRT2 * depth + along
    if host == "cone":
        radius = np.hypot(slant, across) / SQRT2
        angle = SQRT2 * np.arctan2(across, slant)
        height = radius
        radial_normal, axial_normal = 1 / SQRT2, -1 / SQRT2
    elif host == "cylinder":
        radius = np.full_like(along, SHARED)
        angle = across / SHARED
        height = slant
        radial_normal, axial_normal = 1., 0.
    elif host == "plane":
        zero = np.zeros_like(along)
        xyz = np.column_stack((zero, across, slant))
        normal = np.column_stack((np.ones_like(along), zero, zero))
        return Pad(xyz, normal, zero, zero)
    else:
        raise ValueError(f"Unknown host {host}")
    xyz = np.column_stack((radius * np.cos(angle), radius * np.sin(angle), height))
    normal = np.column_stack((radial_normal * np.cos(angle), radial_normal * np.sin(angle),
                              np.full_like(along, axial_normal)))
    return Pad(xyz, normal, radius, angle)


def layer_integrals(host, source, receiver, send_weights, read_weights):
    """Return the dipole and monopole amplitudes; cross-check Cartesian coordinates."""
    stable = np.zeros(2)
    cartesian = np.zeros(2)
    for i, weight in enumerate(read_weights):
        delta = receiver.xyz[i] - source.xyz
        distance_sq = np.sum(delta**2, axis=1)
        normal_offset = np.sum(delta * source.normal, axis=1)
        inverse = 1 / np.sqrt(distance_sq)
        cartesian += weight * np.array([send_weights @ (normal_offset * inverse**3),
                                        send_weights @ inverse])
        if host == "plane":
            # The two tangential offsets give the entire displacement.
            distance_sq = delta[:, 1]**2 + delta[:, 2]**2
            normal_offset = np.zeros_like(distance_sq)
        else:
            # Avoid subtracting nearly equal numbers in 1 - cos(theta).
            one_minus_cos = 2 * np.sin((receiver.angle[i] - source.angle) / 2)**2
            r = receiver.radius[i]
            distance_sq = ((r - source.radius)**2 + 2*r*source.radius*one_minus_cos
                           + delta[:, 2]**2)
            normal_offset = -r * one_minus_cos
            if host == "cone":
                normal_offset /= SQRT2
        inverse = 1 / np.sqrt(distance_sq)
        stable += weight * np.array([send_weights @ (normal_offset * inverse**3),
                                     send_weights @ inverse])
    np.testing.assert_allclose(stable, cartesian, rtol=4e-10, atol=0.)
    return stable / (4 * pi)


def both_directions(host, order, matched=True):
    along, across, source, area = patch_quadrature(order)
    read = source / HALF_SIDE**2 if matched else area / (4 * HALF_SIDE**2)
    p = physical_pad(host, PRIVATE, along, across)
    q = physical_pad(host, SHARED, along, across)
    return np.array([layer_integrals(host, p, q, source, read),
                     layer_integrals(host, q, p, source, read)])


def monopole_difference(order):
    """Integrate the chord-shortening signal without subtracting two large returns."""
    along, across, source, _ = patch_quadrature(order)
    p = physical_pad("cone", PRIVATE, along, across)
    q = physical_pad("cone", SHARED, along, across)
    total = 0.
    for i, w in enumerate(source / HALF_SIDE**2):
        delta = q.angle[i] - p.angle
        # Difference of squared chords in slant-plane and 3D coordinates.
        # The next term in this factor is bounded by |delta|^6 / 3628800.
        correction = delta**4 * (1/48 - delta**2/960 + delta**4/46080)
        chord_gap = 2*p.radius*q.radius[i]*correction
        cone_distance = np.linalg.norm(q.xyz[i]-p.xyz, axis=1)
        flat_distance = np.hypot(SQRT2*(SHARED-PRIVATE)+along[i]-along, across[i]-across)
        total += w * (source @ (chord_gap / (flat_distance*cone_distance*(flat_distance+cone_distance))))
    return total / (4*pi)


def main():
    print("Matched tents: host, p->q dipole, q->p dipole, p->q monopole, q->p monopole")
    for host in ("cone", "cylinder", "plane"):
        replays = [both_directions(host, n) for n in (4, 8, 12)]
        for earlier in replays[:-1]:
            np.testing.assert_allclose(earlier, replays[-1], rtol=2e-12, atol=0.)
        dipoles, monopoles = replays[-1].T
        np.testing.assert_allclose(*monopoles, rtol=2e-13, atol=0.)
        print(host, *(f"{value:.12g}" for value in (*dipoles, *monopoles)))
        if host == "plane":
            np.testing.assert_array_equal(dipoles, [0., 0.])
        elif host == "cylinder":
            np.testing.assert_allclose(*dipoles, rtol=2e-13, atol=0.)
            np.testing.assert_allclose(dipoles, -4.367194282390e-12, rtol=1e-10, atol=0.)
        else:
            np.testing.assert_allclose(dipoles, [-4.288962403718e-12, -3.216749798624e-12],
                                       rtol=1e-10, atol=0.)
            print(f"cone, forward/reverse dipole: {dipoles[0] / dipoles[1]:.12g}")
    # Changing the receiver mask changes the observable and its normalization.
    uniform = both_directions("cone", 8, matched=False)[:, 0]
    np.testing.assert_allclose(uniform, [-5.833096163029e-12, -5.275540045359e-12],
                               rtol=1e-10, atol=0.)
    print("cone, uniform receiver dipoles:", *(f"{value:.12g}" for value in uniform))
    gap = monopole_difference(8)
    np.testing.assert_allclose(gap, monopole_difference(12), rtol=1e-12, atol=0.)
    if not 4e-19 < gap < 5e-19:
        raise ValueError("Absolute monopole contrast outside its rational bounds")
    print(f"cone minus free plane, matched monopole: {gap:.12g}")


if __name__ == "__main__":
    main()
