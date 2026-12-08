"""The apex channel: A as the self-adjoint boundary condition at the cone's apex (candidate realization).

Theory: theory/dynamics/apex-reference-extension.md. Canon: geometry 1.1-1.2 ([R-001]), measurement 3.1, 5.2.

The interior stiffness of the engine is the gradient-energy form on H^1 of the interior (natural / Neumann
condition on Gamma, so cell profiles keep nonzero values at their peaks, canon fields_and_state 2.10.3). The
operator of that form is the Friedrichs (Neumann) Laplacian. At the apex the Laplacian on functions smooth
away from the apex has deficiency indices (1, 1): near the apex the axisymmetric mode admits both u ~ 1 and
u ~ 1/rho, and both are square integrable. Every self-adjoint realization that agrees with the Neumann one
away from the apex is H_alpha for exactly one alpha in R u {inf}, fixed by the asymptotic boundary condition

    psi(x) = q / (Omega rho) + p + o(1)  as  rho = |x - apex| -> 0,     p = alpha q,

with Omega = 2 pi (1 - cos 45deg) the apex solid angle. alpha = inf (q = 0) is Friedrichs: the apex is
invisible. The engine's closed gradient form on H^1 is already a complete specification: it selects this
Friedrichs (Neumann) realization. A finite alpha is an additional modelling choice: enlarge the form domain to
H^1 + span{g} and use the renormalized form below. H^1 Galerkin spans, however placed, are compressions of
the Friedrichs form (a point has zero capacity in 3D), so the engine as built runs alpha = inf.

Closed form on the enriched span {phi_i} + {g} (g = chi(rho) / (Omega rho), chi = 1 near the apex):

    Q_alpha[phi + q g] = ||grad phi||^2 + 2 Re conj(q) <phi, f_g> + (kappa_g + alpha) |q|^2,
    f_g = -Lap g  (smooth, supported where chi' != 0),
    kappa_g = lim_{eps->0} ( int_{rho>eps} |grad g|^2 - 1/(Omega eps) ).

No point value phi(apex) appears, so the form is bounded on H^1 + span{g}. alpha enters as exactly one real
number on the diagonal entry of one extra interior mode that is not a cell. Consequences checked in
test_apex_reference.py: for every finite alpha the bare generator H_alpha has exactly one negative eigenvalue
E_A (the A-mode), E_A runs monotonically over (-inf, 0) as alpha runs over R, and on a rotation-symmetric
layout only the rotation-invariant sector moves. The candidate operativity criterion is "alpha declared
finite", not "a negative mode exists": bounded terms keep the domain (p = alpha q) but move spectra.

Admissible internal terms (replaces an earlier, wrong "freeze the apex row" rule): alpha and the reference form
stay fixed; learned operators are lifted with ALL their enriched matrix elements (a bounded native operator
generally has apex entries, see lifted_projector), and their physical operator norms must stay bounded
uniformly under refinement. Reason (Schur complement): the Riesz representer v_m of the singular coefficient q
on the enriched span has ||v_m||^2 = (G_ext^-1)_gg = 1/s_m with s_m = ||g - P_reg g||^2, so imitating a fixed
shift delta alpha |q|^2 by an ordinary operator needs norm |delta alpha| / s_m, which diverges as the regular
span becomes dense. Real polynomials of the principal operator H_alpha (the degree the engine uses) are admissible:
they are self-adjoint on D(H_alpha^k), a smaller domain, and their unitary groups keep p = alpha q; no claim is made
for arbitrary functions. Adding the Friedrichs form
c q_F (c > 0) is NOT: the form-sum domain is H^1 and the extension disappears.

Model choices (not canon): the cutoff chi (quintic smoothstep between R1 and R0), R0 <= 1 so the support
of g is the exact spherical sector of the cone below the apex, and the sign convention p = alpha q.
NumPy required.
"""
from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Dict, Optional

import numpy as np
from numpy.polynomial.legendre import leggauss

from .smooth_profiles import profile_and_gradient

OMEGA_45 = 2.0 * math.pi * (1.0 - math.cos(math.pi / 4.0))  # apex solid angle of the 45-degree cone
CAP_HALF_ANGLE = math.pi / 4.0


def _chi(rho: np.ndarray, r1: float, r0: float):
    """Quintic smoothstep cutoff: 1 on [0, r1], 0 on [r0, inf), C^2. Returns chi, chi', chi''."""
    t = np.clip((rho - r1) / (r0 - r1), 0.0, 1.0)
    inside = (rho > r1) & (rho < r0)
    s = 1.0 - (6 * t ** 5 - 15 * t ** 4 + 10 * t ** 3)
    ds = np.where(inside, -(30 * t ** 4 - 60 * t ** 3 + 30 * t ** 2) / (r0 - r1), 0.0)
    d2s = np.where(inside, -(120 * t ** 3 - 180 * t ** 2 + 60 * t) / (r0 - r1) ** 2, 0.0)
    return s, ds, d2s


def singular_mode(rho: np.ndarray, r1: float = 0.45, r0: float = 0.9, omega: float = OMEGA_45):
    """g = chi / (Omega rho), dg/drho, and f_g = -Lap g = -chi'' / (Omega rho) (radial in rho)."""
    c, dc, d2c = _chi(rho, r1, r0)
    g = c / (omega * rho)
    dg = dc / (omega * rho) - c / (omega * rho ** 2)
    f = -d2c / (omega * rho)
    return g, dg, f


def renormalized_energy(r1: float = 0.45, r0: float = 0.9, omega: float = OMEGA_45, n: int = 400) -> float:
    """kappa_g = lim (int_{rho>eps} |grad g|^2 dV - 1/(Omega eps)), exact up to quadrature.

    For rho < r1, g = 1/(Omega rho) exactly, so int_eps^r1 Omega rho^2 g'^2 = (1/Omega)(1/eps - 1/r1).
    With r1 = 0 (the quintic then has chi'(0) = chi''(0) = 0) the general identity is used:
    kappa_g = (1/Omega) [ int_0^r0 (chi'^2 - 2 chi chi'/rho + (chi^2 - 1)/rho^2) drho - 1/r0 ].
    """
    x, w = leggauss(n)
    if r1 == 0.0:
        rho, w = 0.5 * (x + 1.0) * r0, 0.5 * w * r0
        c, dc, _ = _chi(rho, 0.0, r0)
        return (float(np.sum(w * (dc ** 2 - 2 * c * dc / rho + (c * c - 1.0) / rho ** 2))) - 1.0 / r0) / omega
    rho = r1 + 0.5 * (x + 1.0) * (r0 - r1)
    w = 0.5 * w * (r0 - r1)
    _, dg, _ = singular_mode(rho, r1, r0, omega)
    return -1.0 / (omega * r1) + omega * float(np.sum(w * dg ** 2 * rho ** 2))


def sector_quadrature(n_rho: int = 48, n_polar: int = 24, n_azimuth: int = 96, r0: float = 0.9,
                      half_angle: float = CAP_HALF_ANGLE, r1: float = 0.45):
    """Points and weights on the spherical sector {rho < r0} of the cone below the apex (r0 <= 1).

    Apex at (0, 0, 1); polar angle measured from the downward axis; the sector lies inside the cone because
    h = 1 - rho cos(polar) >= 1 - r0 >= 0 and the cap is exactly the cone's opening. The radial rule is split
    at the cutoff's inner edge r1 (n_rho Gauss nodes on each piece), where chi''' jumps.
    """
    if not 0.0 < r0 <= 1.0:
        raise ValueError("r0 must lie in (0, 1] so the sector stays inside the canonical cone")
    if not 0.0 < r1 < r0:
        raise ValueError("need 0 < r1 < r0")
    xr, wr0 = leggauss(n_rho)
    rho = np.concatenate((0.5 * (xr + 1.0) * r1, r1 + 0.5 * (xr + 1.0) * (r0 - r1)))
    wr = np.concatenate((0.5 * wr0 * r1, 0.5 * wr0 * (r0 - r1)))
    xp, wp = leggauss(n_polar)
    pol, wp = 0.5 * (xp + 1.0) * half_angle, 0.5 * wp * half_angle
    az = 2.0 * math.pi * np.arange(n_azimuth) / n_azimuth
    R, P, Z = np.meshgrid(rho, pol, az, indexing="ij")
    pts = np.stack((R * np.sin(P) * np.cos(Z), R * np.sin(P) * np.sin(Z), 1.0 - R * np.cos(P)), axis=-1)
    wts = (wr[:, None, None] * wp[None, :, None] * R ** 2 * np.sin(P) * (2.0 * math.pi / n_azimuth))
    return pts.reshape(-1, 3), wts.reshape(-1), R.reshape(-1)


@dataclass
class ApexChannel:
    """Cell-to-apex couplings of one ObeliskSystem layout (alpha-independent geometry)."""

    gamma: np.ndarray      # <phi_i, g_hat>   (g_hat = g / ||g||)
    coupling: np.ndarray   # <phi_i, f_g> / ||g||
    kappa: float           # (kappa_g) / ||g||^2
    g_norm: float
    r1: float
    r0: float
    orders: tuple = (48, 24, 96)
    fingerprint: str = ""  # layout + integration settings that produced these overlaps


def layout_fingerprint(system, r1: float, r0: float, orders) -> str:
    """Hash of everything the apex overlaps depend on: cells, weights, masks, norms, cutoff, quadrature."""
    import hashlib
    parts = [repr((r1, r0, tuple(orders)))]
    for c in system.cells:
        parts.append(repr((c.a, c.b, c.theta, c.tangent_width, c.azimuth_width, c.inward_floor, c.inward_ratio)))
    for arr in (system.cell_weights, system.structural_mask, system.ops.norms):
        parts.append(np.asarray(arr, float).round(12).tobytes().hex())
    return hashlib.sha256("|".join(parts).encode()).hexdigest()


def apex_channel(system, r1: float = 0.45, r0: float = 0.9, orders=(48, 24, 96)) -> ApexChannel:
    """Overlaps of the system's actual normalized, weighted, masked cell profiles with the apex mode."""
    pts, wts, rho = sector_quadrature(*orders, r0=r0, r1=r1)
    g, _, f = singular_mode(rho, r1, r0)
    g_norm = math.sqrt(float(np.sum(wts * g * g)))
    m = system.n_cells
    gamma = np.zeros(m)
    coupling = np.zeros(m)
    scale = np.sqrt(system.cell_weights) * system.structural_mask
    for i, cell in enumerate(system.cells):
        if scale[i] == 0.0 or not system.ops.active[i]:
            continue
        phi = profile_and_gradient(pts, cell)[0] / system.ops.norms[i] * scale[i]
        gamma[i] = float(np.sum(wts * phi * g)) / g_norm
        coupling[i] = float(np.sum(wts * phi * f)) / g_norm
    kappa = renormalized_energy(r1, r0) / g_norm ** 2
    return ApexChannel(gamma, coupling, kappa, g_norm, r1, r0, tuple(orders),
                       layout_fingerprint(system, r1, r0, orders))


def validated_spectrum(Ge: np.ndarray, Ae: np.ndarray, tol: float = 1e-10, gram_tol: float = 1e-9):
    """Generalized spectrum of (Ae, Ge). Rejects a materially indefinite Gram matrix instead of silently
    truncating its negative directions; truncates only verified numerical null directions."""
    Ge = 0.5 * (Ge + Ge.T)
    w, U = np.linalg.eigh(Ge)
    scale = max(1.0, float(np.max(np.abs(w))))
    if float(w.min()) < -gram_tol * scale:
        raise ValueError(f"enriched Gram matrix is indefinite (min eigenvalue {w.min():.3e}); not a Gram matrix")
    keep = w > tol * scale
    Wh = U[:, keep] / np.sqrt(w[keep])
    L = Wh.T @ (0.5 * (Ae + Ae.T)) @ Wh
    E, Y = np.linalg.eigh(0.5 * (L + L.T))
    return E, Wh @ Y, int(keep.sum())


def singular_distance(Ge: np.ndarray, k: int) -> float:
    """s = ||g_k - P_rest g_k||^2 (Schur complement of the k-th basis function); equals 1/(Ge^-1)_kk."""
    idx = [i for i in range(Ge.shape[0]) if i != k]
    G0, b = Ge[np.ix_(idx, idx)], Ge[idx, k]
    return float(Ge[k, k] - b @ np.linalg.lstsq(G0, b, rcond=1e-13)[0])


def lifted_projector(Ge: np.ndarray, i: int) -> np.ndarray:
    """Weak matrix of the bounded projector |u_i><u_i| / ||u_i||^2 onto basis function i: Ge e_i e_i^T Ge / Ge_ii.
    Its apex row is generally nonzero although the operator is bounded and leaves alpha unchanged."""
    col = Ge[:, i]
    return np.outer(col, col) / Ge[i, i]


def extended_operators(system, alpha: Optional[float], channel: Optional[ApexChannel] = None,
                       include_constant: bool = False, tol: float = 1e-10) -> Dict[str, object]:
    """Gram and stiffness on span{cells} (+ constant field) (+ apex mode); alpha=None drops the apex mode.

    alpha=None is the engine as built: no apex condition is declared, and the cell span is a compression of
    the Friedrichs form. Every energy here is a Ritz upper bound for the continuum operator. The constant
    field (not a cell) is needed to resolve the A-mode: without it the lowest Ritz value can stay positive
    even though the continuum H_alpha always has one negative eigenvalue. "A_mode" is reported only when the
    lowest Ritz value is negative.
    """
    G, A = np.asarray(system.G, float), np.asarray(system.A, float)
    m = G.shape[0]
    blocks_g, blocks_a = [G], [A]
    extra = []
    if include_constant:
        from .smooth_profiles import cone_quadrature
        cp, cw = cone_quadrature()
        scale = np.sqrt(system.cell_weights) * system.structural_mask
        c_col = np.array([float(np.sum(cw * profile_and_gradient(cp, c)[0])) / system.ops.norms[i] * scale[i]
                          if system.ops.active[i] and scale[i] else 0.0 for i, c in enumerate(system.cells)])
        extra.append(("const", c_col))
    ch = None
    if alpha is not None:
        ch = channel if channel is not None else apex_channel(system)
        if ch.fingerprint != layout_fingerprint(system, ch.r1, ch.r0, ch.orders):
            raise ValueError("stale ApexChannel: cells, weights, masks, norms or quadrature changed since it was "
                             "built; recompute with apex_channel(system)")
    n = m + len(extra) + (0 if ch is None else 1)
    Ge, Ae = np.zeros((n, n)), np.zeros((n, n))
    Ge[:m, :m], Ae[:m, :m] = G, A
    k = m
    if include_constant:
        Ge[:m, k] = Ge[k, :m] = extra[0][1]
        Ge[k, k] = math.pi / 3.0  # vol(C); grad 1 = 0
        k += 1
    if ch is not None:
        Ge[:m, k] = Ge[k, :m] = ch.gamma
        Ge[k, k] = 1.0
        Ae[:m, k] = Ae[k, :m] = ch.coupling
        Ae[k, k] = ch.kappa + float(alpha) / ch.g_norm ** 2
        if include_constant:
            pts, wts, rho = sector_quadrature(r0=ch.r0, r1=ch.r1)
            g, _, _ = singular_mode(rho, ch.r1, ch.r0)
            Ge[k - 1, k] = Ge[k, k - 1] = float(np.sum(wts * g)) / ch.g_norm
            Ae[k - 1, k] = Ae[k, k - 1] = -1.0 / ch.g_norm  # <1, f_g> = -1 (flux through the apex)
    E, V, rank = validated_spectrum(Ge, Ae, tol)       # V: Ge-orthonormal generalized eigenvectors
    out = {"G_ext": Ge, "A_ext": Ae, "E": E, "V": V, "rank": rank, "alpha": alpha,
           "n_negative": int(np.sum(E < -1e-9))}
    if ch is not None:
        s = singular_distance(Ge, k)
        out["singular_distance"] = s
        if s < 1e-8:
            raise ValueError("the apex mode is numerically inside the regular span: singular coordinate lost")
    if alpha is not None and E[0] < -1e-9:
        eA = V[:, 0]
        out["E_A_ritz"] = float(E[0])                 # upper bound for the continuum E_A
        out["A_mode"] = eA
        out["engagement"] = (Ge[:m, :] @ eA) ** 2     # |<phi_i, e_A>|^2 per cell
    return out


# ------------------------------------------------------------------------- resolved continuum reference


def _axisym_basis(r: np.ndarray, h: np.ndarray, N: int):
    from numpy.polynomial.legendre import legder, legval
    X, Y = 2 * r * r - 1, 2 * h - 1
    vals, dr, dh = [], [], []
    for i in range(N + 1):
        ci = np.eye(N + 1)[i]
        Pi, dPi = legval(X, ci), legval(X, legder(ci)) * 4 * r
        for j in range(N + 1 - i):
            cj = np.eye(N + 1)[j]
            Pj, dPj = legval(Y, cj), legval(Y, legder(cj)) * 2
            vals.append(Pi * Pj)
            dr.append(dPi * Pj)
            dh.append(Pi * dPj)
    return np.array(vals), np.array(dr), np.array(dh)


def axisymmetric_parts(N: int = 14, r1: float = 0.45, r0: float = 0.9, nq: int = 80):
    """Full-cone rotation-invariant Galerkin pieces: regular basis = polynomials in (r^2, h) (contains the
    constant, smooth on the axis). Returns M, K (regular Gram/stiffness), Mg = <b, g>, Kg = <b, f_g>, ||g||^2,
    kappa_g. (Adapted from the adversarial referee's independent check.)"""
    x, w = leggauss(nq)
    D, wD = 0.5 * (x + 1), 0.5 * w
    DD, UU = np.meshgrid(D, D, indexing="ij")
    W = (np.outer(wD, wD) * 2 * np.pi * DD ** 2 * UU).ravel()
    B, Br, Bh = _axisym_basis((DD * UU).ravel(), (1 - DD).ravel(), N)
    M = (B * W) @ B.T
    K = (Br * W) @ Br.T + (Bh * W) @ Bh.T
    xr, wr = leggauss(nq)
    rho = np.concatenate((0.5 * (xr + 1) * r1, r1 + 0.5 * (xr + 1) * (r0 - r1)))
    wrho = np.concatenate((0.5 * wr * r1, 0.5 * wr * (r0 - r1)))
    xt, wt = leggauss(nq)
    t, wt = 0.5 * (xt + 1) * CAP_HALF_ANGLE, 0.5 * wt * CAP_HALF_ANGLE
    RR, TT = np.meshgrid(rho, t, indexing="ij")
    WW = (np.outer(wrho, wt) * 2 * np.pi * RR ** 2 * np.sin(TT)).ravel()
    g, _, f = singular_mode(RR.ravel(), r1, r0)
    Bs, _, _ = _axisym_basis((RR * np.sin(TT)).ravel(), (1 - RR * np.cos(TT)).ravel(), N)
    return M, K, (Bs * WW) @ g, (Bs * WW) @ f, float(np.sum(WW * g * g)), renormalized_energy(r1, r0)


def axisymmetric_spectrum(alphas, N: int = 14, r1: float = 0.45, r0: float = 0.9, nq: int = 80):
    """Rotation-invariant spectrum of H_alpha on the full 45-degree cone (no cells): Ritz upper bounds that
    converge slowly in N (alpha = -2: -13.5425, -13.5586, -13.5617 at N = 14, 18, 22). Independent of the cell
    construction. Returns {alpha: energies} and the Friedrichs list."""
    M, K, Mg, Kg, gg, kap = axisymmetric_parts(N, r1, r0, nq)
    n = M.shape[0]
    out = {}
    for a in alphas:
        Me, Ke = np.zeros((n + 1, n + 1)), np.zeros((n + 1, n + 1))
        Me[:n, :n], Ke[:n, :n] = M, K
        Me[:n, n] = Me[n, :n] = Mg
        Me[n, n] = gg
        Ke[:n, n] = Ke[n, :n] = Kg
        Ke[n, n] = kap + a
        out[a] = validated_spectrum(Me, Ke, tol=1e-13)[0]
    return out, validated_spectrum(M, K, tol=1e-13)[0]
