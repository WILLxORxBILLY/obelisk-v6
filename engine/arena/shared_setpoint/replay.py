"""Independent Gauss quadrature and matrix-exponential replay (NumPy, SciPy)."""
from fractions import Fraction as Q
from math import sqrt

import numpy as np

from profiles import EXTENT, analytic, overlap_squared
from dynamics import ANGULAR_ENERGY, assemble, stiffness, native_read_probability, read_probability, main as controls


def replay():
    G, _, _, S, laws = assemble(32)
    H = laws["cone, full stiffness"]
    target = S @ H @ S
    g = G[0, 1]
    h = np.array([float(d) for d in EXTENT])
    normal_cross = 3/(h[0]*h[1]*(3-h[0]/h[1]))
    E = np.diag(target)-target[0, 1]/g-3/(2*h*h)+normal_cross
    K = float(overlap_squared(analytic(Q(0), False)))/g**2
    A, B, C = 4-K, (2-K)*sum(E), (1-K)*np.prod(E)
    tangential = (-B-sqrt(B*B-4*A*C))/(2*A)
    ratios = tangential/(tangential+E)
    width = sqrt(3/(2*tangential))
    angular = target[0, 1]/g-tangential-normal_cross
    print("Replay center: shared width, ratios, angular half-width:",
          width, *ratios, sqrt(3/angular))
    # Independent quadrature of the wider flat profiles, using the original
    # Galerkin integration routine with only its widths and angular energy varied.
    masses, mer, ang = stiffness(1., False, 32, shared_width=width,
                                  private_ratios=ratios, angular_energy=angular)
    np.testing.assert_allclose(masses, G, rtol=0, atol=1e-13)
    np.testing.assert_allclose(mer+ang, target, rtol=0, atol=1e-7)
    _, mer_fixed, ang_fixed = stiffness(1., False, 32, shared_width=width,
                                        private_ratios=ratios, angular_energy=ANGULAR_ENERGY)
    np.testing.assert_allclose(mer_fixed+ang_fixed-target, (ANGULAR_ENERGY-angular)*G,
                               rtol=0, atol=1e-7)
    inverse = np.linalg.inv(S)
    h_flat = inverse @ (mer+ang) @ inverse
    for t in (0., .0001, .001, .003, .00649380713313, .01, .1, 1.):
        assert abs(read_probability(H, t)-read_probability(h_flat, t)) < 1e-8
        assert abs(native_read_probability(H, t, S)-native_read_probability(h_flat, t, S)) < 1e-8
    print("Full Gram and stiffness replay passed. Both readouts agree at eight sample times.")
    print("Original angular hat replay passed. The stiffness offset is proportional to G.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    controls()
    replay()
