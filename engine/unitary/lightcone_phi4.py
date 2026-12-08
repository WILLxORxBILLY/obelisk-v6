"""Centered light-cone box scheme for the 1+1D phi^4 (nonlinear Klein-Gordon) equation.

    phi_tt - phi_xx + m2*phi + lam*phi^3 = 0
In null coordinates u = (t - x)/sqrt(2), v = (t + x)/sqrt(2):
    2 phi_uv + m2*phi + lam*phi^3 = 0

Discretisation on the null diamond (i, j) -> (i+1, j+1), with phi_bar the
four-corner average:
    2 (p11 - p10 - p01 + p00) / (du dv) + V'(phi_bar) = 0

Data is posed on the two characteristics u = 0 and v = 0 (Goursat problem).
Cells on one anti-diagonal i + j = k only depend on earlier anti-diagonals, so
each anti-diagonal is solved at once with a vectorised Newton iteration on the
cubic (same result as a cell-by-cell scalar solve, ~500x faster).

Measured behaviour (see tests/test_lightcone_phi4.py):
- the scheme is second-order convergent (observed order 2.00);
- the stress-energy flux d_u(phi_v^2) + d_v V(phi) = 0 is NOT conserved exactly
  cell by cell: its discrete residual is O(h^2) truncation error (halves by 4x
  per grid halving), not round-off.
"""
from __future__ import annotations

import numpy as np


def V(phi, m2, lam):
    return 0.5 * m2 * phi**2 + 0.25 * lam * phi**4


def solve(boundary_v, boundary_u, du, dv, m2=1.0, lam=0.5, tol=1e-14, max_iter=50):
    """March the box scheme.

    boundary_v: phi on u = 0 as a function of v (length Nv)
    boundary_u: phi on v = 0 as a function of u (length Nu)
    The two must agree at the corner (u, v) = (0, 0).
    Returns phi with phi[i, j] = phi(u_i, v_j).
    """
    boundary_v = np.asarray(boundary_v, float)
    boundary_u = np.asarray(boundary_u, float)
    if not np.isclose(boundary_v[0], boundary_u[0]):
        raise ValueError("characteristic data must agree at the corner (0, 0)")
    Nu, Nv = len(boundary_u), len(boundary_v)
    phi = np.empty((Nu, Nv))
    phi[0, :] = boundary_v
    phi[:, 0] = boundary_u
    c = 2.0 / (du * dv)
    for k in range(Nu + Nv - 3):
        i = np.arange(max(0, k - (Nv - 2)), min(k, Nu - 2) + 1)
        j = k - i
        p00, p10, p01 = phi[i, j], phi[i + 1, j], phi[i, j + 1]
        s = p00 + p10 + p01
        x = p10 + p01 - p00  # linear extrapolation as the initial guess
        for _ in range(max_iter):
            a = 0.25 * (s + x)
            F = c * (x - p10 - p01 + p00) + m2 * a + lam * a**3
            dF = c + 0.25 * (m2 + 3.0 * lam * a**2)
            dx = F / dF
            x = x - dx
            if np.max(np.abs(dx)) <= tol * max(1.0, np.max(np.abs(x))):
                break
        else:
            raise RuntimeError(f"Newton did not converge on anti-diagonal {k}")
        phi[i + 1, j + 1] = x
    return phi


def scheme_residual(phi, du, dv, m2=1.0, lam=0.5):
    """Max |discrete equation| over all cells (should be round-off)."""
    a = 0.25 * (phi[:-1, :-1] + phi[1:, :-1] + phi[:-1, 1:] + phi[1:, 1:])
    box = phi[1:, 1:] - phi[1:, :-1] - phi[:-1, 1:] + phi[:-1, :-1]
    return np.abs(2.0 * box / (du * dv) + m2 * a + lam * a**3).max()


def stress_energy_residual(phi, du, dv, m2=1.0, lam=0.5):
    """Max cell residual of d_u(phi_v^2) + d_v V(phi) = 0 (O(h^2), not exact)."""
    dphi_dv = (phi[:, 1:] - phi[:, :-1]) / dv
    du_T = (dphi_dv[1:] ** 2 - dphi_dv[:-1] ** 2) / du
    phi_mid = 0.5 * (phi[1:] + phi[:-1])
    dv_T = (V(phi_mid[:, 1:], m2, lam) - V(phi_mid[:, :-1], m2, lam)) / dv
    return np.abs(du_T + dv_T).max()


def gaussian_goursat(h, L=10.0, amp=0.8, center=2.0, width=0.8):
    """Gaussian packet on u = 0 and zero on v = 0 (matching corners)."""
    N = int(round(L / h))
    v = np.arange(N) * h
    on_u0 = amp * np.exp(-(((v - center) / width) ** 2))
    on_u0 -= on_u0[0]  # exact zero at the corner so v = 0 data is really zero
    return on_u0, np.zeros(N)


if __name__ == "__main__":
    h = 0.05
    bv, bu = gaussian_goursat(h)
    phi = solve(bv, bu, h, h)
    print(f"scheme residual         {scheme_residual(phi, h, h):.1e}")
    print(f"stress-energy residual  {stress_energy_residual(phi, h, h):.3e}  (O(h^2))")
