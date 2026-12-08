"""Checks for theory/dynamics/topological-chiral-polarity.md."""
from __future__ import annotations

import unittest
import warnings

try:
    import numpy as np
    import scipy.linalg as sla
    from engine.unitary import topological_polarity as tp
    HAVE = True
except ImportError:
    HAVE = False


@unittest.skipUnless(HAVE, "NumPy/SciPy required")
class GramBlindnessAndPolarityTests(unittest.TestCase):
    def setUp(self) -> None:
        # Apple Silicon Accelerate BLAS raises spurious FPE RuntimeWarnings on small matmul
        # even for finite arrays in NumPy 2.0.x; tests assert finite error norms explicitly.
        self._warn_ctx = warnings.catch_warnings()
        self._warn_ctx.__enter__()
        warnings.filterwarnings("ignore", message=".*encountered in matmul", category=RuntimeWarning)

    def tearDown(self) -> None:
        self._warn_ctx.__exit__(None, None, None)

    def test_three_distinct_topological_phases_share_identical_gram_matrix(self) -> None:
        m = 16
        u, v = 0.35, 1.15
        b_triv = tp.polarized_ring_bridge(m, u, v, 0)
        b_plus = tp.polarized_ring_bridge(m, u, v, +1)
        b_minus = tp.polarized_ring_bridge(m, u, v, -1)

        q_triv, g_triv = tp.polar_isometry(b_triv)
        q_plus, g_plus = tp.polar_isometry(b_plus)
        q_minus, g_minus = tp.polar_isometry(b_minus)

        self.assertLess(float(np.linalg.norm(g_plus - g_triv)), 1e-14)
        self.assertLess(float(np.linalg.norm(g_minus - g_triv)), 1e-14)

        # Cut across one bond: Q and B share the exact integer winding (+0, +1, -1).
        for polarity, mat in ((0, b_triv), (+1, b_plus), (-1, b_minus)):
            m_zero = mat.copy()
            m_plus = np.zeros_like(mat)
            m_minus = np.zeros_like(mat)
            m_plus[m - 1, 0] = m_zero[m - 1, 0]
            m_zero[m - 1, 0] = 0.0
            m_minus[0, m - 1] = m_zero[0, m - 1]
            m_zero[0, m - 1] = 0.0
            self.assertEqual(tp.companion_winding_number(m_zero, m_plus, m_minus), polarity)
            self.assertAlmostEqual(tp.contour_winding_number(m_zero, m_plus, m_minus), float(polarity), places=9)

        # Polar factors Q are distinct even though G is identical.
        self.assertGreater(float(np.linalg.norm(q_plus - q_triv)), 1.0)
        self.assertGreater(float(np.linalg.norm(q_minus - q_triv)), 1.0)

    def test_winding_is_cut_invariant_and_flips_under_angular_reflection(self) -> None:
        rng = np.random.default_rng(7)
        m, r = 10, 2
        # Same disordered ring cut at three different meridians -> identical integer winding ([R-007]).
        cuts = []
        for cut in (0, 3, 7):
            rng_local = np.random.default_rng(7)
            _closed, m_open, m_plus, m_minus = tp.disordered_ring_cut(
                m, r, u=0.35, v=1.1, polarity=+1, disorder=0.15, rng=rng_local, cut_sector=cut
            )
            cuts.append(tp.companion_winding_number(m_open, m_plus, m_minus))
        self.assertEqual(cuts, [2, 2, 2])

        # Reversing sector order (theta -> -theta) negates the winding number (+2 -> -2).
        _closed, m_open, m_plus, m_minus = tp.disordered_ring_cut(
            m, r, u=0.35, v=1.1, polarity=+1, disorder=0.15, rng=rng, cut_sector=0
        )
        # Reversal permutation of sector blocks
        perm = np.kron(np.eye(m)[::-1], np.eye(r))
        b_closed = m_open + m_plus + m_minus
        b_rev = perm @ b_closed @ perm.T
        # Extract cut (m-1, 0) of reversed ring
        m0_r = b_rev.copy()
        mp_r = np.zeros_like(b_rev)
        mm_r = np.zeros_like(b_rev)
        sl_last = slice((m - 1) * r, m * r)
        sl_first = slice(0, r)
        mp_r[sl_last, sl_first] = m0_r[sl_last, sl_first]
        m0_r[sl_last, sl_first] = 0.0
        mm_r[sl_first, sl_last] = m0_r[sl_first, sl_last]
        m0_r[sl_first, sl_last] = 0.0
        self.assertEqual(tp.companion_winding_number(m0_r, mp_r, mm_r), -2)


@unittest.skipUnless(HAVE, "NumPy/SciPy required")
class SeamLocalizationAndScatteringTests(unittest.TestCase):
    def setUp(self) -> None:
        self._warn_ctx = warnings.catch_warnings()
        self._warn_ctx.__enter__()
        warnings.filterwarnings("ignore", message=".*encountered in matmul", category=RuntimeWarning)

    def tearDown(self) -> None:
        self._warn_ctx.__exit__(None, None, None)

    def test_disordered_open_arc_and_single_port_chiral_reflection(self) -> None:
        rng = np.random.default_rng(42)
        m, r = 14, 2
        for polarity, expected in ((0, 0), (+1, +2), (-1, -2)):
            _closed, m_open, m_plus, m_minus = tp.disordered_ring_cut(
                m, r, u=0.35, v=1.15, polarity=polarity, disorder=0.12, rng=rng
            )
            self.assertEqual(tp.companion_winding_number(m_open, m_plus, m_minus), expected)
            readout = tp.port_reflection_polarity(m_open, channels=r, coupling=1.0)
            self.assertLess(readout["unitarity_error"], 1e-13)
            self.assertLess(readout["hermitian_error_left"], 1e-14)
            self.assertEqual(readout["nu_left"], expected)
            self.assertEqual(readout["nu_right"], -expected)

            sv = sla.svdvals(m_open)
            if polarity == 0:
                self.assertGreater(float(sv[-1]), 0.35)
            else:
                # Exactly r = 2 exponentially small topological singular modes on the open arc.
                self.assertLess(float(sv[-1]), 1e-5)
                self.assertLess(float(sv[-2]), 1e-5)
                self.assertGreater(float(sv[-3]), 0.4)
                # Quantization defect 1 - lambda^2 bounded by ||t_RL||^2.
                max_defect = float(np.max(1.0 - readout["eigs_left"] ** 2))
                self.assertLessEqual(max_defect, readout["transmission_norm"] ** 2 + 1e-12)

    def test_domain_wall_separates_dark_cell_mode_from_interior_self_stress(self) -> None:
        half = 12
        b_dw = tp.domain_wall_bridge(half, u=0.3, v=1.0)
        u_left, sv, vh_right = sla.svd(b_dw)
        # Step |Delta nu| = |(+1) - (-1)| = 2 creates two exponentially small singular modes:
        # both dark cell modes sit on the diverging wall (0 / 2*half-1), and both interior
        # self-stress modes sit on the antipodal converging wall (half / half+1).
        self.assertLess(float(sv[-1]), 1e-5)
        self.assertLess(float(sv[-2]), 1e-5)
        self.assertGreater(float(sv[-3]), 0.5)

        dist_matrix = np.minimum(
            np.abs(np.arange(2 * half)[:, None] - np.arange(2 * half)[None, :]),
            2 * half - np.abs(np.arange(2 * half)[:, None] - np.arange(2 * half)[None, :]),
        )
        for idx in (-1, -2):
            peak_cell = int(np.argmax(np.abs(vh_right[idx, :]) ** 2))
            peak_stress = int(np.argmax(np.abs(u_left[:, idx]) ** 2))
            self.assertGreaterEqual(int(dist_matrix[peak_cell, peak_stress]), half - 2)


@unittest.skipUnless(HAVE, "NumPy/SciPy required")
class ConeTaperDislocationTests(unittest.TestCase):
    def setUp(self) -> None:
        self._warn_ctx = warnings.catch_warnings()
        self._warn_ctx.__enter__()
        warnings.filterwarnings("ignore", message=".*encountered in matmul", category=RuntimeWarning)

    def tearDown(self) -> None:
        self._warn_ctx.__exit__(None, None, None)

    def test_disordered_cone_taper_locks_burgers_seam_modes_and_pumps_apex_zero_mode(self) -> None:
        bands = [8, 6, 4, 2]
        rings_per_band = 3

        # 1. Apex-pinned phase (u > v): exact zero mode sits on the apex; zero dark seam modes; r_apex < -0.9.
        rng_triv = np.random.default_rng(2026)
        b_apex, _ = tp.cone_taper_pyramid(bands, rings_per_band, u=1.1, v=0.25, include_apex=True,
                                          disorder=0.06, rng=rng_triv)
        diag_apex = tp.taper_pyramid_diagnostics(b_apex, bands, rings_per_band, k0=0.02)
        self.assertLess(diag_apex["zero_mode_residual"], 1e-14)
        self.assertGreater(diag_apex["apex_weight"], 0.90)
        self.assertLess(diag_apex["base_weight"], 1e-6)
        self.assertGreater(float(diag_apex["singular_values"][-1]), 0.70)
        self.assertEqual(diag_apex["base_half_signature"], 0)
        self.assertLess(diag_apex["base_hermitian_error"], 1e-14)
        self.assertAlmostEqual(diag_apex["apex_reflection"], diag_apex["apex_schur_reflection"], places=12)
        self.assertLess(diag_apex["apex_reflection"], -0.90)

        # 2. Scale-polarized phase (u < v): exact zero mode pumps to the base; m_0 - 1 = 7 dark exterior
        # modes distribute across the 4 taper bands with exact Burgers charges [2, 2, 2, 1]; r_apex > +0.9.
        rng_pol = np.random.default_rng(2026)
        b_pol, _ = tp.cone_taper_pyramid(bands, rings_per_band, u=0.25, v=1.1, include_apex=True,
                                         disorder=0.06, rng=rng_pol)
        diag_pol = tp.taper_pyramid_diagnostics(b_pol, bands, rings_per_band, k0=0.02)
        self.assertLess(diag_pol["zero_mode_residual"], 1e-14)
        self.assertLess(diag_pol["apex_weight"], 1e-6)
        self.assertGreater(diag_pol["base_weight"], 0.90)

        # 7 near-zero dislocation modes separated from the bulk (> 0.75).
        sv = diag_pol["singular_values"]
        self.assertLess(float(sv[-7]), 0.02)
        self.assertGreater(float(sv[-8]), 0.75)
        for occ, expected_burgers in zip(diag_pol["band_occupancies"], (2.0, 2.0, 2.0, 1.0)):
            self.assertAlmostEqual(occ, expected_burgers, delta=0.02)

        self.assertEqual(diag_pol["base_half_signature"], -8)
        self.assertLess(diag_pol["base_hermitian_error"], 1e-14)
        self.assertAlmostEqual(diag_pol["apex_reflection"], diag_pol["apex_schur_reflection"], places=12)
        self.assertGreater(diag_pol["apex_reflection"], 0.90)

        # 3. Contrast with a constant-m = 8 cylinder (no taper, no apex): interior bands trap zero
        # dislocation modes; all 8 modes pile onto the top rim band.
        b_cyl, _ = tp.cone_taper_pyramid([8, 8, 8, 8], rings_per_band, u=0.25, v=1.1, include_apex=False)
        diag_cyl = tp.taper_pyramid_diagnostics(b_cyl, [8, 8, 8, 8], rings_per_band, k0=0.02)
        for occ, expected_cyl in zip(diag_cyl["band_occupancies"], (0.0, 0.0, 0.0, 8.0)):
            self.assertAlmostEqual(occ, expected_cyl, delta=0.01)


if __name__ == "__main__":
    unittest.main()
