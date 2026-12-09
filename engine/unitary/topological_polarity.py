"""Topological chiral polarity on the polar bridge ``K = [[0, B], [B^H, 0]]``.

Implements the three structural mechanisms of ``theory/dynamics/topological-chiral-polarity.md``:

1. **Gram blindness and quantized ``[R-007]`` angular polarity:**
   On an ``m``-sector ring, ``B_triv = v I + u U``, ``B_+ = u I + v U`` and ``B_- = u I + v U^H``
   (``0 < u < v``) produce the **exact same** cell overlap Gram matrix ``G = B^H B``, while their
   polar factors ``Q = B G^{-1/2}`` carry distinct integer winding numbers ``nu in {0, +1, -1}``
   that are invariant under shifting the angular origin and odd under angular reflection.
2. **Active-arc (``[R-026]``) and domain-wall localization:**
   Opening a silent gap on the ring or joining opposite-polarity arcs localizes ``|nu|`` dark cell
   modes (near ``ker B``) on the outgoing seam and ``|nu|`` interior self-stress modes (near
   ``ker B^H``) on the incoming seam, stable against complex disorder up to the bulk gap.
3. **Single-boundary chiral port reflection readout:**
   Attaching chiral ports ``W = W_L (+) W_R`` to the dissipative-coherent generator ``W W^H + i K``
   yields a unitary scattering matrix ``S = I - 2 W^H (W W^H + i K)^{-1} W`` for which ``tau_z S``
   is Hermitian and the ``2r x 2r`` left reflection block ``H_L = tau_z r_L`` has signature ``2 nu``
   up to exponentially small end-to-end transmission ``||t_RL||``.
"""
from __future__ import annotations

from typing import Dict, Tuple

import numpy as np
import scipy.linalg as sla


def ring_shift(num_sectors: int) -> np.ndarray:
    """Unitary cyclic shift ``U`` on ``m`` ring sectors: ``(U a)_j = a_{(j + 1) mod m}``."""
    if num_sectors < 3:
        raise ValueError("a ring requires at least 3 sectors")
    return np.roll(np.eye(num_sectors, dtype=complex), -1, axis=0)


def polarized_ring_bridge(num_sectors: int, u: float, v: float, polarity: int) -> np.ndarray:
    """ footprint operator ``B`` with identical Gram ``G = (u^2 + v^2) I + u v (U + U^H)``.

    For ``0 <= u < v``:
    - ``polarity == 0``: ``B_triv = v I + u U`` (winding ``0``)
    - ``polarity == +1``: ``B_+ = u I + v U`` (winding ``+1``)
    - ``polarity == -1``: ``B_- = u I + v U^H`` (winding ``-1``).
    """
    if polarity not in (-1, 0, 1):
        raise ValueError("polarity must be -1, 0, or +1")
    shift = ring_shift(num_sectors)
    ident = np.eye(num_sectors, dtype=complex)
    if polarity == 0:
        return v * ident + u * shift
    if polarity == 1:
        return u * ident + v * shift
    return u * ident + v * shift.conj().T


def polar_isometry(footprint: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
    """Return ``(Q, G)`` with ``G = B^H B`` and ``Q = B G^{-1/2}`` for invertible ``B``."""
    footprint = np.asarray(footprint, dtype=complex)
    gram = footprint.conj().T @ footprint
    gram = 0.5 * (gram + gram.conj().T)
    vals, vecs = sla.eigh(gram)
    if float(vals[0]) <= 0.0:
        raise ValueError("polar_isometry requires full-rank footprint operator")
    inv_sqrt = (vecs * (1.0 / np.sqrt(vals))) @ vecs.conj().T
    return footprint @ inv_sqrt, gram


def companion_winding_number(m_zero: np.ndarray, m_plus: np.ndarray, m_minus: np.ndarray) -> int:
    """Exact winding number of ``det(M_0 + z M_+ + z^{-1} M_-)`` on ``|z| = 1``.

    Uses the companion matrix pencil ``(-M_- - z M_0 - z^2 M_+) psi = 0``. Since
    ``det(-M_- - z M_0 - z^2 M_+) = (-1)^N z^N det(M_0 + z M_+ + z^{-1} M_-)``, the argument
    principle gives ``nu = #{eigenvalues with |z| < 1} - N`` regardless of ``rank(M_±)``.
    """
    m_zero = np.asarray(m_zero, dtype=complex)
    m_plus = np.asarray(m_plus, dtype=complex)
    m_minus = np.asarray(m_minus, dtype=complex)
    dim = m_zero.shape[0]
    zeros = np.zeros((dim, dim), dtype=complex)
    ident = np.eye(dim, dtype=complex)
    pencil_a = np.block([[-m_minus, zeros], [zeros, ident]])
    pencil_b = np.block([[m_zero, m_plus], [ident, zeros]])
    evals = sla.eigvals(pencil_a, pencil_b)
    if np.any(np.abs(np.abs(evals) - 1.0) < 1e-7):
        raise ValueError("gap closed on |z| = 1; winding number is undefined")
    inside = int(np.sum(np.abs(evals) < 1.0))
    return inside - dim


def contour_winding_number(m_zero: np.ndarray, m_plus: np.ndarray, m_minus: np.ndarray,
                           grid: int = 512) -> float:
    """Quadrature check of ``(1 / 2 pi i) oint d log det(M_0 + z M_+ + z^{-1} M_-)``."""
    angles = np.linspace(0.0, 2.0 * np.pi, grid + 1)
    phases = []
    for theta in angles:
        z = np.exp(1j * float(theta))
        sign, _logabs = np.linalg.slogdet(m_zero + z * m_plus + (1.0 / z) * m_minus)
        phases.append(float(np.angle(sign)))
    unwrapped = np.unwrap(phases)
    return float((unwrapped[-1] - unwrapped[0]) / (2.0 * np.pi))


def disordered_ring_cut(num_sectors: int, channels: int, u: float, v: float, polarity: int,
                        disorder: float, rng: np.random.Generator, cut_sector: int = 0
                        ) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Build a disordered multi-channel ring cut across meridian ``(cut_sector - 1, cut_sector)``.

    Returns ``(B_closed, M_open, M_plus, M_minus)`` where ``B(z) = M_open + z M_+ + z^{-1} M_-``
    threads virtual flux ``z = e^{i Phi}`` across ``cut_sector`` and ``B_closed = B(1)``.
    """
    if polarity not in (-1, 0, 1):
        raise ValueError("polarity must be -1, 0, or +1")
    dim = num_sectors * channels
    m_open = np.zeros((dim, dim), dtype=complex)
    m_plus = np.zeros((dim, dim), dtype=complex)
    m_minus = np.zeros((dim, dim), dtype=complex)

    base_diag = v if polarity == 0 else u
    base_fwd = u if polarity == 0 else (v if polarity == 1 else 0.25 * u)
    base_bwd = 0.25 * u if polarity != -1 else v

    cut_prev = (cut_sector - 1) % num_sectors
    scale = disorder / np.sqrt(2.0 * channels)
    for j in range(num_sectors):
        sl_j = slice(j * channels, (j + 1) * channels)
        j_next = (j + 1) % num_sectors
        j_prev = (j - 1) % num_sectors
        sl_next = slice(j_next * channels, (j_next + 1) * channels)
        sl_prev = slice(j_prev * channels, (j_prev + 1) * channels)

        blk_0 = base_diag * np.eye(channels) + scale * (rng.normal(size=(channels, channels)) + 1j * rng.normal(size=(channels, channels)))
        blk_p = base_fwd * np.eye(channels) + 0.5 * scale * (rng.normal(size=(channels, channels)) + 1j * rng.normal(size=(channels, channels)))
        blk_m = base_bwd * np.eye(channels) + 0.5 * scale * (rng.normal(size=(channels, channels)) + 1j * rng.normal(size=(channels, channels)))

        m_open[sl_j, sl_j] += blk_0
        if j == cut_prev:
            m_plus[sl_j, sl_next] += blk_p
        else:
            m_open[sl_j, sl_next] += blk_p
        if j == cut_sector:
            m_minus[sl_j, sl_prev] += blk_m
        else:
            m_open[sl_j, sl_prev] += blk_m

    return m_open + m_plus + m_minus, m_open, m_plus, m_minus


def domain_wall_bridge(half_length: int, u: float, v: float) -> np.ndarray:
    """Closed ``2 L``-sector ring with ``nu = +1`` on ``[0, L)`` and ``nu = -1`` on ``[L, 2L)``.

    At ``j = 0`` the two leans diverge (dark exterior cell mode); at ``j = L`` they converge
    (unaddressed interior self-stress mode). Both singular values decay as ``O((u / v)^L)``.
    """
    if half_length < 3 or not 0.0 < u < v:
        raise ValueError("requires half_length >= 3 and 0 < u < v")
    total = 2 * half_length
    mat = u * np.eye(total, dtype=complex)
    # [0, L): forward shift j <- j + 1 (stops at L - 1 so interior L is converged upon)
    for j in range(half_length - 1):
        mat[j, j + 1] += v
    # Seam at j = L - 1 and j = L both feed interior patch L - 1 / L:
    mat[half_length - 1, half_length] += v
    # (L, 2L): backward shift j <- j - 1
    for j in range(half_length + 1, total):
        mat[j, j - 1] += v
    mat[half_length, half_length] = u
    return mat


def chiral_scattering_matrix(footprint_open: np.ndarray, port_int: np.ndarray,
                             port_ext: np.ndarray) -> np.ndarray:
    """Zero-frequency scattering matrix ``S = I - 2 W^H (W W^H + i K)^{-1} W`` of chiral ``K``."""
    footprint_open = np.asarray(footprint_open, dtype=complex)
    port_int = np.asarray(port_int, dtype=complex)
    port_ext = np.asarray(port_ext, dtype=complex)
    n_int, n_ext = footprint_open.shape
    k_mat = np.block([
        [np.zeros((n_int, n_int), dtype=complex), footprint_open],
        [footprint_open.conj().T, np.zeros((n_ext, n_ext), dtype=complex)],
    ])
    w_mat = np.block([
        [port_int, np.zeros((n_int, port_ext.shape[1]), dtype=complex)],
        [np.zeros((n_ext, port_int.shape[1]), dtype=complex), port_ext],
    ])
    n_ports = w_mat.shape[1]
    op = w_mat @ w_mat.conj().T + 1j * k_mat
    return np.eye(n_ports, dtype=complex) - 2.0 * w_mat.conj().T @ sla.solve(op, w_mat)


def port_reflection_polarity(footprint_open: np.ndarray, channels: int,
                             coupling: float = 1.0) -> Dict[str, object]:
    """Read topological polarity at the two ends of an open sector arc via chiral port reflection.

    Attaches ``channels`` interior and ``channels`` exterior port lines at the left boundary
    (indices ``0 .. channels-1``) and right boundary (indices ``N-channels .. N-1``), reordering
    ports as ``P_L (+) P_R`` with chiral grading ``tau_z = diag(I_r, -I_r)`` on each end.
    """
    footprint_open = np.asarray(footprint_open, dtype=complex)
    dim = footprint_open.shape[0]
    if footprint_open.shape != (dim, dim) or dim < 2 * channels or channels < 1:
        raise ValueError("footprint_open must be N x N with N >= 2 * channels >= 2")
    root_g = np.sqrt(coupling)

    # Build W = [W_L, W_R] on H_int (+) H_ext of dimension 2N x 4r.
    w_left = np.zeros((2 * dim, 2 * channels), dtype=complex)
    w_left[:channels, :channels] = root_g * np.eye(channels)
    w_left[dim:dim + channels, channels:2 * channels] = root_g * np.eye(channels)

    w_right = np.zeros((2 * dim, 2 * channels), dtype=complex)
    w_right[dim - channels:dim, :channels] = root_g * np.eye(channels)
    w_right[2 * dim - channels:2 * dim, channels:2 * channels] = root_g * np.eye(channels)

    w_mat = np.hstack([w_left, w_right])
    zeros = np.zeros((dim, dim), dtype=complex)
    k_mat = np.block([[zeros, footprint_open], [footprint_open.conj().T, zeros]])
    s_mat = np.eye(4 * channels, dtype=complex) - 2.0 * w_mat.conj().T @ sla.solve(
        w_mat @ w_mat.conj().T + 1j * k_mat, w_mat
    )

    r_left = s_mat[:2 * channels, :2 * channels]
    r_right = s_mat[2 * channels:, 2 * channels:]
    t_rl = s_mat[2 * channels:, :2 * channels]

    tau = np.diag([1.0] * channels + [-1.0] * channels)
    h_left = tau @ r_left
    h_right = tau @ r_right
    eigs_left = sla.eigvalsh(0.5 * (h_left + h_left.conj().T))
    eigs_right = sla.eigvalsh(0.5 * (h_right + h_right.conj().T))

    return {
        "nu_left": int(np.sum(eigs_left > 0.0) - channels),
        "nu_right": int(np.sum(eigs_right > 0.0) - channels),
        "eigs_left": eigs_left,
        "eigs_right": eigs_right,
        "hermitian_error_left": float(np.linalg.norm(h_left - h_left.conj().T)),
        "unitarity_error": float(np.linalg.norm(s_mat.conj().T @ s_mat - np.eye(4 * channels))),
        "transmission_norm": float(np.linalg.norm(t_rl, 2)),
    }


def fourier_coarsening_isometry(m_fine: int, m_coarse: int) -> np.ndarray:
    """Co-isometric harmonic restriction ``C : C^{m_fine} -> C^{m_coarse}`` (``C C^H = I``).

    Preserves the lowest ``m_coarse`` symmetric angular harmonics and annihilates the
    ``m_fine - m_coarse`` highest harmonics that cannot propagate onto the narrower ring.
    """
    if m_coarse < 1 or m_fine < m_coarse:
        raise ValueError("requires 1 <= m_coarse <= m_fine")
    k_f = np.arange(m_fine)
    dft_fine = np.exp(-2j * np.pi * np.outer(k_f, k_f) / m_fine) / np.sqrt(m_fine)
    k_c = np.arange(m_coarse)
    dft_coarse = np.exp(-2j * np.pi * np.outer(k_c, k_c) / m_coarse) / np.sqrt(m_coarse)

    def low_indices(size: int, count: int) -> list[int]:
        out = [0]
        harm = 1
        while len(out) < count:
            out.append(harm)
            if len(out) < count:
                out.append(size - harm)
            harm += 1
        return out

    proj = np.zeros((m_coarse, m_fine), dtype=complex)
    for ic, ifine in zip(low_indices(m_coarse, m_coarse), low_indices(m_fine, m_coarse)):
        proj[ic, ifine] = 1.0
    return dft_coarse.conj().T @ proj @ dft_fine


def cone_taper_pyramid(band_sectors: Tuple[int, ...] | list[int], rings_per_band: int,
                       u: float, v: float, *, include_apex: bool = True,
                       disorder: float = 0.0, rng: np.random.Generator | None = None
                       ) -> Tuple[np.ndarray, list[int]]:
    """Build a scale-polarized footprint operator ``B`` across a tapering ring pyramid.

    ``band_sectors`` lists sector counts from base toward apex (e.g. ``[8, 6, 4, 2]``), repeated
    ``rings_per_band`` times so each band has thickness ``L_band``. When ``include_apex=True``,
    the top ring feeds a single axisymmetric interior-only apex channel (``T = M + 1``).
    Returns ``(B, ring_sectors)``.
    """
    if rings_per_band < 1 or len(band_sectors) < 1:
        raise ValueError("requires at least one band and rings_per_band >= 1")
    for idx in range(len(band_sectors) - 1):
        if band_sectors[idx + 1] > band_sectors[idx] or band_sectors[idx + 1] < 1:
            raise ValueError("band_sectors must be nonincreasing and positive")
    ring_sectors = [int(m) for m in band_sectors for _ in range(rings_per_band)]
    m_ext = sum(ring_sectors)
    t_int = m_ext + (1 if include_apex else 0)
    offsets = np.cumsum([0] + ring_sectors)

    mat = np.zeros((t_int, m_ext), dtype=complex)
    for r, m_r in enumerate(ring_sectors):
        sl = slice(int(offsets[r]), int(offsets[r + 1]))
        local_blk = np.eye(m_r, dtype=complex)
        if disorder > 0.0 and rng is not None:
            local_blk = local_blk + (disorder / np.sqrt(2.0 * m_r)) * (
                rng.normal(size=(m_r, m_r)) + 1j * rng.normal(size=(m_r, m_r))
            )
        mat[sl, sl] = u * local_blk
        if r < len(ring_sectors) - 1:
            m_up = ring_sectors[r + 1]
            sl_up = slice(int(offsets[r + 1]), int(offsets[r + 2]))
            step_blk = fourier_coarsening_isometry(m_r, m_up)
            if disorder > 0.0 and rng is not None:
                step_blk = step_blk + (0.5 * disorder / np.sqrt(2.0 * m_r)) * (
                    rng.normal(size=(m_up, m_r)) + 1j * rng.normal(size=(m_up, m_r))
                )
            mat[sl_up, sl] = v * step_blk
        elif include_apex:
            step_apex = fourier_coarsening_isometry(m_r, 1)
            mat[m_ext:t_int, sl] = v * step_apex
    return mat, ring_sectors


def taper_pyramid_diagnostics(footprint: np.ndarray, band_sectors: Tuple[int, ...] | list[int],
                              rings_per_band: int, *, k0: float = 0.02) -> Dict[str, object]:
    """Analyze apex-to-base zero-mode localization, Burgers seam charges, and port readouts."""
    footprint = np.asarray(footprint, dtype=complex)
    t_int, m_ext = footprint.shape
    has_apex = (t_int == m_ext + 1)
    ring_sectors = [int(m) for m in band_sectors for _ in range(rings_per_band)]
    if sum(ring_sectors) != m_ext:
        raise ValueError("ring_sectors sum must equal exterior column dimension")
    offsets = np.cumsum([0] + ring_sectors)
    m0 = ring_sectors[0]

    u_left, sv, vh_right = sla.svd(footprint, full_matrices=True)
    # When include_apex=True, u_left[:, -1] spans the exact 1D kernel of B^H.
    zero_int = u_left[:, -1]
    residual = float(np.linalg.norm(footprint.conj().T @ zero_int))
    apex_weight = float(abs(zero_int[-1]) ** 2) if has_apex else 0.0
    base_weight = float(np.sum(np.abs(zero_int[:m0]) ** 2))

    # Occupancies of the (m_0 - T_apex) smallest right singular vectors across each band.
    expected_dark = m0 - (1 if has_apex else 0)
    dark_vecs = vh_right[-expected_dark:, :] if expected_dark > 0 else np.zeros((0, m_ext), dtype=complex)
    band_occupancies = []
    for b_idx in range(len(band_sectors)):
        c0 = int(offsets[b_idx * rings_per_band])
        c1 = int(offsets[(b_idx + 1) * rings_per_band])
        band_occupancies.append(float(np.sum(np.abs(dark_vecs[:, c0:c1]) ** 2)))

    # Damped base chiral port reflection H_base = tau_base S_base under k0 I + W W^H + i K.
    k_mat = np.block([
        [np.zeros((t_int, t_int), dtype=complex), footprint],
        [footprint.conj().T, np.zeros((m_ext, m_ext), dtype=complex)],
    ])
    w_base = np.zeros((t_int + m_ext, 2 * m0), dtype=complex)
    w_base[:m0, :m0] = np.eye(m0)
    w_base[t_int:t_int + m0, m0:2 * m0] = np.eye(m0)
    s_base = np.eye(2 * m0, dtype=complex) - 2.0 * w_base.conj().T @ sla.solve(
        k0 * np.eye(t_int + m_ext) + w_base @ w_base.conj().T + 1j * k_mat, w_base
    )
    tau_base = np.diag([1.0] * m0 + [-1.0] * m0)
    h_base = tau_base @ s_base
    eigs_base = sla.eigvalsh(0.5 * (h_base + h_base.conj().T))
    base_half_sig = int(np.sum(eigs_base > 0.0) - m0)

    # Single-channel scalar reflection at the apex interior mode, plus exact Schur check.
    apex_reflection = None
    apex_schur_reflection = None
    if has_apex:
        w_apex = np.zeros((t_int + m_ext, 1), dtype=complex)
        w_apex[m_ext, 0] = 1.0
        r_mat = np.eye(1, dtype=complex) - 2.0 * w_apex.conj().T @ sla.solve(
            k0 * np.eye(t_int + m_ext) + w_apex @ w_apex.conj().T + 1j * k_mat, w_apex
        )
        apex_reflection = float(r_mat[0, 0].real)
        # Exact Schur identity: g_AA(k0) = k0 * ((k0^2 I + B B^H)^{-1})_{apex, apex}, r = (1 - g)/(1 + g).
        e_apex = np.zeros(t_int, dtype=complex)
        e_apex[-1] = 1.0
        g_aa = k0 * float(sla.solve(
            (k0 * k0) * np.eye(t_int) + footprint @ footprint.conj().T, e_apex
        )[-1].real)
        apex_schur_reflection = (1.0 - g_aa) / (1.0 + g_aa)

    return {
        "singular_values": sv,
        "zero_mode_residual": residual,
        "apex_weight": apex_weight,
        "base_weight": base_weight,
        "band_occupancies": band_occupancies,
        "base_half_signature": base_half_sig,
        "base_hermitian_error": float(np.linalg.norm(h_base - h_base.conj().T)),
        "apex_reflection": apex_reflection,
        "apex_schur_reflection": apex_schur_reflection,
    }
