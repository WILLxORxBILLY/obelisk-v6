"""Matched-overlap, two-cell Galerkin test, with a cone angular-metric control."""

from math import pi, sqrt

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.linalg import expm

from profiles import EXTENT, PRIVATE, Q, RATIOS, SHARED, WIDTH, analytic, overlap_squared

ANGULAR_ENERGY = 768


def grid(knots, order):
    nodes, weights = leggauss(order)
    knots = sorted(set(knots))
    left, right = np.array(knots[:-1]), np.array(knots[1:])
    half = (right-left)/2
    return ((right[:, None]+left[:, None])/2 + half[:, None]*nodes).ravel(), (
        half[:, None]*weights
    ).ravel()


def tents(points, center, width):
    z = (points - center) / width
    return np.maximum(0, 1-abs(z)), np.where(abs(z) < 1, -np.sign(z)/width, 0)


def stiffness(ratio, cone, order, *, shared_width=None, private_ratios=None,
              angular_energy=ANGULAR_ENERGY):
    w = float(WIDTH) if shared_width is None else shared_width
    q = float(SHARED)
    if private_ratios is None:
        private_ratios = (ratio, ratio)
    knots = [q-w, q, q+w]
    for end, private_ratio in zip(map(float, PRIVATE), private_ratios):
        knots.extend((end-private_ratio*w, end, end+private_ratio*w))
    s, ws = grid(knots, order)
    n, wn = grid([0., *map(float, EXTENT)], order)
    radius = (s[:, None]-n[None, :])/q
    assert radius.min() > 0
    fields, along, inward = [], [], []
    common, dc = tents(s, q, w)
    for p, depth, private_ratio in zip(map(float, PRIVATE), map(float, EXTENT), private_ratios):
        private, dp = tents(s, p, private_ratio*w)
        normal, dn = tents(n, 0, depth)
        fields.append(np.outer(common+private, normal))
        along.append(np.outer(dc+dp, normal))
        inward.append(np.outer(common+private, dn))
    weights = np.outer(ws, wn)

    def integrate(profiles, factor):
        profiles = np.array(profiles)
        return np.einsum("kij,lij,ij->kl", profiles, profiles, weights*factor)

    volume = radius if cone else 1.
    mass = integrate(fields, volume)
    normalization = 1/np.sqrt(np.outer(mass.diagonal(), mass.diagonal()))
    return (
        mass*normalization,
        (integrate(along, volume)+integrate(inward, volume))*normalization/2,
        angular_energy*integrate(fields, 1/volume)*normalization,
    )


def two_cell_parameters(h):
    coupling = h[0, 1]
    detuning = (h[0, 0] - h[1, 1])/2
    omega_squared = coupling**2 + detuning**2
    return sqrt(omega_squared), coupling**2/omega_squared


def read_probability(h, time):
    omega, maximum = two_cell_parameters(h)
    p = maximum*np.sin(omega*time)**2
    direct = abs(expm(-1j*time*h)[1, 0])**2
    assert abs(p-direct) < 1e-9
    return p


def native_read_probability(h, time, root):
    prepared, read = root[:, 0], root[:, 1]
    direct = abs(read @ expm(-1j*time*h) @ prepared)**2
    omega, maximum = two_cell_parameters(h)
    baseline = (read @ prepared)**2
    expected = baseline + (maximum-baseline)*np.sin(omega*time)**2
    assert abs(direct-expected) < 1e-9
    return expected


def assemble(order, cone_width=Q(1)):
    cone_squared = overlap_squared(analytic(cone_width, True))
    flat_width = sqrt(overlap_squared(analytic(Q(0), False))/cone_squared) - 1
    g = sqrt(cone_squared)
    gram = np.array([[1., g], [g, 1.]])
    g_cone, mer_cone, ang_cone = stiffness(float(cone_width), True, order)
    g_flat, mer_flat, ang_flat = stiffness(flat_width, False, order)
    np.testing.assert_allclose(g_cone, gram, rtol=0, atol=1e-13)
    np.testing.assert_allclose(g_flat, gram, rtol=0, atol=1e-13)
    np.testing.assert_allclose(ang_flat, ANGULAR_ENERGY*gram, rtol=0, atol=1e-10)
    eigenvalues, vectors = np.linalg.eigh(gram)
    inverse_root = (vectors / np.sqrt(eigenvalues)) @ vectors.T
    plain_root = (vectors * np.sqrt(eigenvalues)) @ vectors.T

    def hamiltonian(a):
        h = inverse_root @ a @ inverse_root
        return (h + h.T)/2

    return gram, flat_width, ang_cone, plain_root, {
        "overlap-only cone": plain_root,
        "overlap-only flat": plain_root,
        "flat, full stiffness": hamiltonian(mer_flat+ang_flat),
        "cone, flat angular metric": hamiltonian(mer_cone+ANGULAR_ENERGY*gram),
        "cone, full stiffness": hamiltonian(mer_cone+ang_cone),
    }


def main():
    gram, flat_width, ang_cone, root, laws = assemble(32)
    _, _, _, _, check = assemble(16)
    for key in laws:
        np.testing.assert_allclose(laws[key], check[key], rtol=2e-11, atol=1e-7)
    reference_time = pi/(4*two_cell_parameters(laws["flat, full stiffness"])[0])
    print(f"Matched overlap {gram[0, 1]:.12f}, flat private width ratio {flat_width:.12f}")
    angular_time = pi/(4*two_cell_parameters(laws["cone, flat angular metric"])[0])
    print(f"Time from flat full stiffness: {reference_time:.12g}")
    print(f"Time from cone with flat angular metric: {angular_time:.12g}")
    print("law | H11 | H12 | H22 | P(cell 2, common time) | max P(cell 2)")
    for label, h in laws.items():
        probability = read_probability(h, reference_time)
        maximum = two_cell_parameters(h)[1]
        print(f"{label} | {h[0,0]:.9f} | {h[0,1]:.9f} | {h[1,1]:.9f} | "
              f"{probability:.12f} | {maximum:.12f}")
    print("law | native cell 2 read at first time | native cell 2 read at second time")
    for label, h in laws.items():
        first = native_read_probability(h, reference_time, root)
        second = native_read_probability(h, angular_time, root)
        print(f"{label} | {first:.12f} | {second:.12f}")
    print(f"Initial native cell 2 read: {gram[0, 1]**2:.12f}")
    print("Cone angular stiffness in normalized native basis:")
    print(ang_cone)
    isolated = laws["cone, full stiffness"] - laws["cone, flat angular metric"]
    print("Isolated angular contribution to H:")
    print(isolated)
    assert ang_cone[0, 0] / ANGULAR_ENERGY > 1024/729
    assert abs(isolated[0, 1]) > 1
    print("width | overlap | max code P: flat, angular control, cone | native P at angular-control phase pi/4: control, cone")
    for width in RATIOS:
        g, _, _, local_root, models = assemble(32, width)
        _, _, _, _, alternate = assemble(16, width)
        for label in models:
            np.testing.assert_allclose(models[label], alternate[label], rtol=2e-11, atol=1e-7)
        flat, control, cone = (
            models[label] for label in ("flat, full stiffness", "cone, flat angular metric", "cone, full stiffness")
        )
        time = pi/(4*two_cell_parameters(control)[0])
        maxima = ", ".join(f"{two_cell_parameters(h)[1]:.9f}" for h in (flat, control, cone))
        readings = ", ".join(f"{native_read_probability(h,time,local_root):.9f}" for h in (control, cone))
        print(f"{width} | {g[0,1]:.9f} | {maxima} | {readings}")
    assert np.array_equal(laws["overlap-only cone"], laws["overlap-only flat"])


if __name__ == "__main__":
    main()
