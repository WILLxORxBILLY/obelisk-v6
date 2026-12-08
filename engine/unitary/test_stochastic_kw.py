from pathlib import Path
import sys
import unittest
import warnings

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from stochastic_kw import (
    SX, SZ, critical_ising, eta, kramers_wannier, markov_step, site_op, stochastic_map, translation,
)


class TestStochasticKW(unittest.TestCase):
    def setUp(self):
        # Apple Silicon Accelerate BLAS raises spurious FPE RuntimeWarnings on small matmul
        # even for all-zero/finite arrays in NumPy 2.0.x; tests verify finite values explicitly.
        self._warn_ctx = warnings.catch_warnings()
        self._warn_ctx.__enter__()
        warnings.filterwarnings("ignore", message=".*encountered in matmul", category=RuntimeWarning)

    def tearDown(self):
        self._warn_ctx.__exit__(None, None, None)

    def test_unitary_shadow_is_doubly_stochastic(self):
        for t in (0.1, 0.7, 2.3):
            G = stochastic_map(t)
            self.assertTrue(np.allclose(G.sum(0), 1) and np.allclose(G.sum(1), 1) and (G >= 0).all())

    def test_negativity_iff_ratio_exceeds_one(self):
        for t1, t2 in ((0.4, 0.9), (0.7, 0.9), (0.3, 1.2), (0.75, 1.0)):
            r = np.cos(2 * t2) / np.cos(2 * t1)
            self.assertEqual(bool(markov_step(t1, t2).min() < 0), bool(abs(r) > 1))

    def test_kramers_wannier_identities(self):
        for N in (3, 4, 5):
            D, I, E, T, H = kramers_wannier(N), np.eye(2**N), eta(N), translation(N), critical_ising(N)
            self.assertTrue(np.allclose(D @ H, H @ D))
            self.assertTrue(np.allclose(D @ E, D) and np.allclose(E @ D, D))
            self.assertTrue(np.allclose(D.T @ D, I + E))
            self.assertTrue(np.allclose(D @ D, (I + E) @ T))
            self.assertEqual(int(np.linalg.matrix_rank(D)), 2 ** (N - 1))
            for j in range(N):
                zz = site_op(SZ, j, N) @ site_op(SZ, (j + 1) % N, N)
                self.assertTrue(np.allclose(D @ site_op(SX, j, N), site_op(SZ, (j - 1) % N, N) @ site_op(SZ, j, N) @ D))
                self.assertTrue(np.allclose(D @ zz, site_op(SX, j, N) @ D))
            self.assertTrue(np.allclose(np.abs(D) ** 2, 2.0**-N))


if __name__ == "__main__":
    unittest.main()
