"""Full angular resolution for the apex native path (theory/dynamics/apex-reference-extension.md §5).

The supported engine path is apex_engine.py (ObeliskSystem(reference=ApexReference(...)), [R-038]); this module
supplies its resolved matrices and remains the closed-form verification reference for normal generators.

apex_native.EnrichedApexSystem resolves the interior with cells + axisymmetric regular modes + the apex mode.
That converges the alpha-contrast of linear native readings but not absolute readings, intensities or
constitutive coactivities, because the non-axisymmetric part of the interior field was resolved by cells only.
This module adds every angular sector as interior-only regular modes

    f_{n,c|s,k,l} = r^n {cos, sin}(n theta) P_k(2 r^2 - 1) P_l(2 h - 1),   0 <= n <= M,  k + l <= N,

(smooth on the axis because of r^n) and evaluates EVERY Gram entry (cells, modes, apex mode) on one product
quadrature: Gauss in depth D and in u = r / D, trapezoid in theta. Theta integrals of cells against harmonics
are FFT coefficients on the same theta grid. The full Gram is therefore an exact quadrature Gram (PSD by
construction), so its small eigenvalues are tested, not assumed spurious (rank-tolerance sweep).

Observables are basis-independent: preparation, ports, noise and the bounded internal term are the same
functions (base-layout cell profiles) on every layout; they are mapped into an orthonormal basis of the
Galerkin space V = span(cells, modes, g_hat). The cell span projector gives the non-cell intensity. Dynamics:
gen = gamma I + i (H_alpha + V_int), normal, so mean and covariance are propagated exactly in its eigenbasis
(the engine's Van Loan formula in closed form for a normal generator with circular noise). NumPy required.
"""
from __future__ import annotations

import math
from typing import Dict, List, Optional, Sequence, Tuple

import numpy as np
from numpy.polynomial import legendre as Lg
from numpy.polynomial.legendre import leggauss

from .apex_reference import renormalized_energy, sector_quadrature, singular_mode
from .smooth_profiles import profile_and_gradient

TAU = 2.0 * math.pi


def _grid(nD: int, nU: int):
    xd, wd = leggauss(nD)
    xu, wu = leggauss(nU)
    D, wd = 0.5 * (xd + 1.0), 0.5 * wd
    U, wu = 0.5 * (xu + 1.0), 0.5 * wu
    DD, UU = np.meshgrid(D, U, indexing="ij")
    w2 = (wd[:, None] * wu[None, :] * DD ** 2 * UU).ravel()  # 2D weight of dV / dtheta
    return DD.ravel(), UU.ravel(), w2


def _radial_modes(r: np.ndarray, h: np.ndarray, n: int, N: int):
    """R = r^n P_k(2r^2-1) P_l(2h-1), k+l <= N, with dR/dr and dR/dh. Returns (K, P) arrays."""
    X, Y = 2 * r * r - 1, 2 * h - 1
    rn = r ** n
    drn = n * r ** (n - 1) if n > 0 else np.zeros_like(r)
    vals, dr, dh = [], [], []
    for k in range(N + 1):
        ck = np.eye(N + 1)[k]
        Pk, dPk = Lg.legval(X, ck), Lg.legval(X, Lg.legder(ck)) * 4 * r
        for l in range(N + 1 - k):
            cl = np.eye(N + 1)[l]
            Pl, dPl = Lg.legval(Y, cl), Lg.legval(Y, Lg.legder(cl)) * 2
            vals.append(rn * Pk * Pl)
            dr.append(drn * Pk * Pl + rn * dPk * Pl)
            dh.append(rn * Pk * dPl)
    return np.array(vals), np.array(dr), np.array(dh)


def resolved_matrices(cells: Sequence, M: int, N: int, r1: float = 0.45, r0: float = 0.9,
                      nD: int = 64, nU: int = 48, nT: int = 128) -> Dict[str, object]:
    """Gram G and alpha-free stiffness A0 on [cells (unit-normalized here), modes, g_hat]; the g_hat diagonal
    of the stiffness is kappa / ||g||^2, to which alpha / ||g||^2 is added by the caller."""
    if 2 * M >= nT:
        raise ValueError("theta grid too coarse for the requested harmonics")
    DD, UU, w2 = _grid(nD, nU)
    r, h = DD * UU, 1.0 - DD
    theta = TAU * np.arange(nT) / nT
    dth = TAU / nT
    m = len(cells)
    # --- cells on the 3D grid, Fourier coefficients in theta
    cosn = np.cos(np.outer(np.arange(M + 1), theta))  # (M+1, nT)
    sinn = np.sin(np.outer(np.arange(M + 1), theta))
    coef = {key: np.zeros((m, M + 1, r.size)) for key in ("vc", "vs", "rc", "rs", "tc", "ts", "hc", "hs")}
    G_cc = np.zeros((m, m))
    A_cc = np.zeros((m, m))
    T_cc = np.zeros((m, m))  # <phi_i, d_theta phi_j>, d_theta = x d_y - y d_x = r * (e_theta . grad)
    ct, st = np.cos(theta), np.sin(theta)
    block = 192
    for p0 in range(0, r.size, block):
        rb, hb, wb = r[p0:p0 + block], h[p0:p0 + block], w2[p0:p0 + block]
        pts = np.stack((rb[:, None] * ct[None, :], rb[:, None] * st[None, :],
                        np.broadcast_to(hb[:, None], (rb.size, nT))), axis=-1).reshape(-1, 3)
        vals = np.zeros((m, rb.size, nT))
        gr, gt, gh = (np.zeros((m, rb.size, nT)) for _ in range(3))
        for i, c in enumerate(cells):
            v, g = profile_and_gradient(pts, c)
            v, g = v.reshape(rb.size, nT), g.reshape(rb.size, nT, 3)
            vals[i] = v
            gr[i] = g[..., 0] * ct + g[..., 1] * st
            gt[i] = -g[..., 0] * st + g[..., 1] * ct
            gh[i] = g[..., 2]
        W3 = np.broadcast_to(wb[:, None] * dth, (rb.size, nT))
        G_cc += np.einsum("ipt,pt,jpt->ij", vals, W3, vals, optimize=True)
        A_cc += sum(np.einsum("ipt,pt,jpt->ij", x, W3, x, optimize=True) for x in (gr, gt, gh))
        T_cc += np.einsum("ipt,pt,jpt->ij", vals, W3 * rb[:, None], gt, optimize=True)
        for key, arr in (("v", vals), ("r", gr), ("t", gt), ("h", gh)):
            coef[key + "c"][:, :, p0:p0 + block] = np.einsum("ipt,nt->inp", arr, cosn, optimize=True) * dth
            coef[key + "s"][:, :, p0:p0 + block] = np.einsum("ipt,nt->inp", arr, sinn, optimize=True) * dth
    norms = np.sqrt(np.diag(G_cc))
    G_cc /= np.outer(norms, norms)
    A_cc /= np.outer(norms, norms)
    T_cc /= np.outer(norms, norms)
    for key in coef:
        coef[key] /= norms[:, None, None]
    # --- modes, block by harmonic
    labels: List[Tuple[int, str, int]] = []
    blocks = []
    for n in range(M + 1):
        R, Rr, Rh = _radial_modes(r, h, n, N)
        for kind in (("c",) if n == 0 else ("c", "s")):
            blocks.append((n, kind, R, Rr, Rh))
    nm = sum(b[2].shape[0] for b in blocks)
    dim = m + nm + 1
    G = np.zeros((dim, dim))
    A = np.zeros((dim, dim))
    Th = np.zeros((dim, dim))
    G[:m, :m], A[:m, :m], Th[:m, :m] = G_cc, A_cc, T_cc
    slices = {}
    off = m
    rsafe = np.where(r > 0, r, 1.0)
    gval, _, fval = singular_mode(DD * np.sqrt(1.0 + UU ** 2), r1, r0)
    # stiffness of the apex row: <u, f_g> on the spherical-sector rule aligned with the cutoff's shells
    sp, sw, srho = sector_quadrature(r0=r0, r1=r1)
    _, _, sf = singular_mode(srho, r1, r0)
    for n, kind, R, Rr, Rh in blocks:
        k = R.shape[0]
        sl = slice(off, off + k)
        cn = TAU if n == 0 else math.pi
        G[sl, sl] = cn * (R * w2) @ R.T
        A[sl, sl] = cn * ((Rr * w2) @ Rr.T + (Rh * w2) @ Rh.T + n * n * ((R / rsafe) * w2) @ (R / rsafe).T)
        if kind == "c":
            gm = (R * w2) @ coef["vc"][:, n, :].T                               # (k, m)
            am = (Rr * w2) @ coef["rc"][:, n, :].T + (Rh * w2) @ coef["hc"][:, n, :].T \
                - n * ((R / rsafe) * w2) @ coef["ts"][:, n, :].T
        else:
            gm = (R * w2) @ coef["vs"][:, n, :].T
            am = (Rr * w2) @ coef["rs"][:, n, :].T + (Rh * w2) @ coef["hs"][:, n, :].T \
                + n * ((R / rsafe) * w2) @ coef["tc"][:, n, :].T
        G[sl, :m], G[:m, sl] = gm, gm.T
        A[sl, :m], A[:m, sl] = am, am.T
        # <phi_i, d_theta f>: d_theta (R cos) = -n R sin, d_theta (R sin) = n R cos
        if n > 0:
            tm = (-n * (R * w2) @ coef["vs"][:, n, :].T) if kind == "c" else (n * (R * w2) @ coef["vc"][:, n, :].T)
            Th[:m, sl], Th[sl, :m] = tm.T, -tm
        slices[(n, kind)] = (sl, R)
        if n == 0:
            G[sl, -1] = G[-1, sl] = TAU * (R * w2) @ gval
            Rq, _, _ = _radial_modes(np.hypot(sp[:, 0], sp[:, 1]), sp[:, 2], 0, N)
            A[sl, -1] = A[-1, sl] = Rq @ (sw * sf)
        labels += [(n, kind, j) for j in range(k)]
        off += k
    for n in range(1, M + 1):
        (sc, R), (ss, _) = slices[(n, "c")], slices[(n, "s")]
        tm = n * math.pi * (R * w2) @ R.T  # <cos_a, d_theta sin_b>
        Th[sc, ss], Th[ss, sc] = tm, -tm.T
    G[:m, -1] = G[-1, :m] = coef["vc"][:, 0, :] @ (w2 * gval)
    A[:m, -1] = A[-1, :m] = np.array([float(np.sum(sw * sf * profile_and_gradient(sp, c)[0])) / norms[i]
                                      for i, c in enumerate(cells)])
    gg = TAU * float(np.sum(w2 * gval * gval))
    G[-1, -1] = gg
    gn = math.sqrt(gg)
    G[:, -1] /= gn
    G[-1, :] /= gn
    A[:, -1] /= gn
    A[-1, :] /= gn
    A[-1, -1] = renormalized_energy(r1, r0) / gg
    flux = float(np.sum(sw * sf))  # should be -1
    return {"G": 0.5 * (G + G.T), "A0": 0.5 * (A + A.T), "Jtheta": 0.5 * (Th - Th.T), "n_cells": m,
            "n_modes": nm, "g_norm": gn,
            "flux": flux, "labels": labels, "cell_norms": norms, "M": M, "N": N, "r1": r1, "r0": r0}


def basis_values(cells: Sequence, cell_norms: np.ndarray, M: int, N: int, r1: float, r0: float, g_norm: float,
                 points: np.ndarray, include_g: bool = True) -> np.ndarray:
    """Values of the basis [cells / cell_norms, modes (same order as resolved_matrices), g / g_norm] at points."""
    pts = np.atleast_2d(np.asarray(points, dtype=float))
    r, h = np.hypot(pts[:, 0], pts[:, 1]), pts[:, 2]
    th = np.arctan2(pts[:, 1], pts[:, 0])
    cols = [profile_and_gradient(pts, c)[0] / cell_norms[i] for i, c in enumerate(cells)]
    for n in range(M + 1):
        R, _, _ = _radial_modes(r, h, n, N)
        cols += list(R * np.cos(n * th)[None, :])
        if n > 0:
            cols += list(R * np.sin(n * th)[None, :])
    if include_g:
        rho = np.hypot(r, 1.0 - h)
        cols.append(singular_mode(rho, r1, r0)[0] / g_norm)
    return np.stack(cols, axis=1)


class ResolvedNativeSystem:
    """Orthonormal Galerkin coordinates of V = span(cells, modes, g_hat) and exact Gaussian propagation."""

    def __init__(self, mats: Dict[str, object], alpha: float, rank_tol: float = 1e-12):
        G = mats["G"]
        A = mats["A0"].copy()
        A[-1, -1] += float(alpha) / mats["g_norm"] ** 2
        s = 1.0 / np.sqrt(np.diag(G))
        Gs = s[:, None] * G * s[None, :]
        lam, U = np.linalg.eigh(Gs)
        if float(lam.min()) < -1e-12 * float(lam.max()):
            raise ValueError(f"Gram matrix is indefinite (min eigenvalue {lam.min():.3e})")
        keep = lam > rank_tol * float(lam.max())
        self.rank, self.dropped = int(keep.sum()), int((~keep).sum())
        self.min_kept = float(lam[keep].min())
        Q = (s[:, None] * U[:, keep]) / np.sqrt(lam[keep])[None, :]
        self.Q, self.G, self.A = Q, G, A
        self.n_cells = mats["n_cells"]
        self.coords = Q.T @ G  # column i: coordinates of basis function i
        H = Q.T @ A @ Q
        self.H = 0.5 * (H + H.T)
        # retention of the apex mode (unit norm) and of each cell in the kept subspace
        self.g_retained = float(np.sum(self.coords[:, -1] ** 2))
        self.cell_retained = np.sum(self.coords[:, : self.n_cells] ** 2, axis=0)
        Bc = self.coords[:, : self.n_cells]
        self.P_cell = Bc @ np.linalg.pinv(Bc.T @ Bc, rcond=1e-12) @ Bc.T

    def port(self, j: int) -> np.ndarray:
        return self.coords[:, int(j)]

    def operator(self, cells: Sequence[int], coeff: float) -> np.ndarray:
        B = self.coords[:, list(cells)]
        return float(coeff) * B @ B.T

    def propagate(self, prep: int, gamma: float, V: np.ndarray, D: np.ndarray, times: Sequence[float]):
        """Exact mean m(t) and complex covariance C(t) for gen = gamma I + i (H + V), noise rate D (circular)."""
        Hp = self.H + 0.5 * (V + V.T)
        lam, U = np.linalg.eigh(Hp)
        m0 = U.T @ self.port(prep).astype(complex)
        Dt = U.T @ D @ U
        dl = lam[:, None] - lam[None, :]
        out = []
        for t in times:
            mt = U @ (np.exp(-gamma * t - 1j * lam * t) * m0)
            z = 2.0 * gamma + 1j * dl
            Ct = U @ (Dt * (1.0 - np.exp(-z * t)) / z) @ U.T
            out.append((mt, 0.5 * (Ct + Ct.conj().T)))
        return out


def observables(sys_: ResolvedNativeSystem, state, read: int, pairs: Sequence[Tuple[int, int]]) -> Dict[str, object]:
    """Native mean beta = b^T m, projected covariance v = b^T C b, intensity I = |beta|^2 + v, coactivities
    Re(b_e^T R b_f), and the non-cell intensity Tr(R (I - P_cell))."""
    m, C = state
    R = np.outer(m, m.conj()) + C
    b = sys_.port(read)
    beta = complex(b @ m)
    v = float(np.real(b @ C @ b))
    co = [float(np.real(sys_.port(e) @ R @ sys_.port(f))) for e, f in pairs]
    tot = float(np.real(np.trace(R)))
    noncell = float(np.real(np.trace(R) - np.trace(sys_.P_cell @ R)))
    cmin = float(np.linalg.eigvalsh(C).min())
    return {"beta": beta, "v": v, "I": abs(beta) ** 2 + v, "coact": np.array(co), "noncell": noncell,
            "total": tot, "C_min_eig": cmin}
