"""The adopted realization of A in the engine: a declared, fixed apex boundary parameter and the interior it needs.

Theory: theory/dynamics/apex-reference-extension.md (adopted realization, claim-to-proof map in §7).
Configuration documentation: engine/coherent_bridge/README_apex.md.

Two objects, kept separate:

* ``ApexReference`` -- the declared reference. ``apex_alpha`` fixes the self-adjoint boundary condition at
  the apex, psi = q / (Omega rho) + p + o(1) with p = apex_alpha * q (Omega = pi (2 - sqrt 2), canon
  units). ``apex_alpha = inf`` is the declared Friedrichs (regular) condition q = 0: a well-defined
  generator in which the apex has no effect. The value comes from the domain's reference specification
  (``provenance``); it is never fitted, learned or changed by any engine operation. It is NOT the
  constitutive coupling of a memory (``memory_coupling`` / ``alpha`` in constitutive_memory.py).

* ``ApexInterior`` -- what installing that reference into the generator requires: the interior field
  resolved beyond the cell span (regular modes r^n {cos, sin}(n theta) P_k(2r^2-1) P_l(2h-1), n <= M,
  k + l <= N, plus the apex singular mode g = chi(rho) / (Omega rho) unless alpha = inf), the principal
  operator H_A (the Galerkin compression of the extension's form), and the state coordinates:

      z = (c, y),  c = the engine's Loewdin cell coordinates (exactly as in the legacy engine),
                   y = interior-only directions, orthonormal in the physical L^2 metric, orthogonal to cells.

  Embedding J = [I; 0] (J^T J = I_n). Every cell-space object lifts as J u, J E J^T, J T J^T. The interior
  directions have no exterior cell; their intensity is reported as Tr(R (Pi - P_c)), never redistributed.

State reduction (declared scope): the interior directions are the cell-orthogonal parts of the ``window``
lowest eigenvectors of the resolved H_A. Errors of this reduction against the full resolved reference are
measured in test_apex_engine.py and reported in the theory note; ``window=None`` keeps the full resolved space.
NumPy required.
"""
from __future__ import annotations

import hashlib
import json
import math
from dataclasses import asdict, dataclass, field
from typing import Dict, Optional, Sequence, Tuple

import numpy as np

from .apex_reference import OMEGA_45
from .apex_resolved import basis_values, resolved_matrices
from .roughness import roughness

REALIZATION = "apex_self_adjoint_extension"
CONVENTION = ("psi(x) = q / (Omega rho) + p + o(1) as rho = |x - apex| -> 0, p = apex_alpha * q; "
              "Omega = pi (2 - sqrt 2); canon units (unit-height 45-degree cone); apex_alpha = inf is q = 0 "
              "(Friedrichs / Neumann)")


@dataclass(frozen=True)
class ApexReference:
    """The declared external reference A as installed in this engine (see module docstring)."""

    apex_alpha: float
    provenance: str
    resolution: Tuple[int, int] = (8, 12)
    cutoff: Tuple[float, float] = (0.45, 0.9)
    window: Optional[int] = 200
    rank_tol: float = 1e-12
    quadrature: Tuple[int, int, int] = (64, 48, 128)
    realization: str = REALIZATION
    convention: str = CONVENTION

    def __post_init__(self) -> None:
        a = float(self.apex_alpha)
        if math.isnan(a) or a == -math.inf:
            raise ValueError("apex_alpha must be a real number or +inf (declared Friedrichs condition)")
        if not (isinstance(self.provenance, str) and self.provenance.strip()):
            raise ValueError("ApexReference needs a non-empty provenance: where the declared value comes from")
        M, N = self.resolution
        if int(M) != M or int(N) != N or M < 0 or N < 0:
            raise ValueError("resolution must be nonnegative integers (M, N)")
        r1, r0 = self.cutoff
        if not (0.0 < r1 < r0 <= 1.0):
            raise ValueError("cutoff must satisfy 0 < r1 < r0 <= 1")
        if self.window is not None and int(self.window) < 0:
            raise ValueError("window must be None or a nonnegative integer")
        if self.realization != REALIZATION:
            raise ValueError(f"only the {REALIZATION!r} realization is implemented")

    @property
    def friedrichs(self) -> bool:
        return math.isinf(float(self.apex_alpha))

    def as_dict(self) -> Dict[str, object]:
        d = asdict(self)
        d["apex_alpha"] = "inf" if self.friedrichs else float(self.apex_alpha)
        return d

    def fingerprint(self) -> str:
        return hashlib.sha256(json.dumps(self.as_dict(), sort_keys=True).encode()).hexdigest()

    def same_interior(self, other: "ApexReference") -> bool:
        """Same declared reference and the same interior representation (provenance text may differ)."""
        a, b = self.as_dict(), other.as_dict()
        a.pop("provenance")
        b.pop("provenance")
        return a == b


@dataclass
class ApexInterior:
    """Installed realization: cell block, interior directions, H_A and every lifted object (see module doc)."""

    reference: ApexReference
    n_cells: int
    n_interior: int
    G_cell: np.ndarray          # n x n Gram of the weighted, masked, unit-normalized cell profiles
    A_cell: np.ndarray          # n x n gradient-energy stiffness of the same
    S: np.ndarray
    S_pinv: np.ndarray
    Pi_cell: np.ndarray
    L_cell: np.ndarray
    H_state: np.ndarray         # dim x dim principal operator H_A (raw canon units)
    Jtheta_state: np.ndarray    # dim x dim compressed azimuthal derivative
    coeff: np.ndarray           # len(u) x dim: state basis function k = sum_a u_a coeff[a, k]
    cell_norms: np.ndarray
    cell_scale: np.ndarray      # sqrt(w_i) * mask_i
    g_norm: float
    flux: float
    full_rank: int
    min_kept_gram: float
    reduction: Dict[str, float] = field(default_factory=dict)
    _cells: Tuple = ()

    @property
    def dim(self) -> int:
        return self.n_cells + self.n_interior

    def values(self, points: np.ndarray) -> np.ndarray:
        """State basis functions at points (N, dim): cell block = Loewdin field basis, then interior directions."""
        M, N = self.reference.resolution
        r1, r0 = self.reference.cutoff
        U = basis_values(self._cells, self.cell_norms, M, N, r1, r0, self.g_norm, points,
                         include_g=not self.reference.friedrichs)
        U[:, : self.n_cells] *= self.cell_scale[None, :]
        return U @ self.coeff

    def singular_coefficient_row(self) -> Optional[np.ndarray]:
        """Row r with q(z) = r @ z: the coefficient of g = chi / (Omega rho) in the field of coordinates z.
        None for the Friedrichs condition (q = 0 identically)."""
        if self.reference.friedrichs:
            return None
        return self.coeff[-1, :] / self.g_norm


def build_apex_interior(cells: Sequence, cell_weights: np.ndarray, structural_mask: np.ndarray,
                        reference: ApexReference, tol: float = 1e-10) -> ApexInterior:
    """Install ``reference``: resolve the interior, build H_A and the engine coordinates z = (c, y)."""
    M, N = reference.resolution
    r1, r0 = reference.cutoff
    mats = resolved_matrices(list(cells), M, N, r1, r0, *reference.quadrature)
    if abs(mats["flux"] + 1.0) > 1e-10:
        raise FloatingPointError(f"apex flux identity failed ({mats['flux']:.3e}); refine the sector quadrature")
    n = len(cells)
    G, A0, Th = mats["G"], mats["A0"].copy(), mats["Jtheta"]
    if reference.friedrichs:
        G, A0, Th = G[:-1, :-1], A0[:-1, :-1], Th[:-1, :-1]
    else:
        A0[-1, -1] += float(reference.apex_alpha) / mats["g_norm"] ** 2
    scale = np.sqrt(np.asarray(cell_weights, float)) * np.asarray(structural_mask, float)
    Dv = np.ones(G.shape[0])
    Dv[:n] = scale
    G = Dv[:, None] * G * Dv[None, :]
    A0 = Dv[:, None] * A0 * Dv[None, :]
    Th = Dv[:, None] * Th * Dv[None, :]
    # cell block: exactly the engine's construction
    rc = roughness(G[:n, :n], A0[:n, :n], tol=tol)
    S, S_pinv, Pi_cell, L_cell = rc["S"], rc["S_pinv"], rc["Pi"], rc["L"]
    # full orthonormal basis of the resolved space (silent cells excluded); eigenvalues tested, not presumed
    live = np.flatnonzero(np.diag(G) > 0.0)
    Gl = G[np.ix_(live, live)]
    sv = 1.0 / np.sqrt(np.diag(Gl))
    lam, U = np.linalg.eigh(sv[:, None] * Gl * sv[None, :])
    if float(lam.min()) < -1e-12 * float(lam.max()):
        raise ValueError(f"resolved Gram matrix is indefinite (min eigenvalue {lam.min():.3e})")
    keep = lam > reference.rank_tol * float(lam.max())
    Q = np.zeros((G.shape[0], int(keep.sum())))
    Q[live, :] = sv[:, None] * U[:, keep] / np.sqrt(lam[keep])[None, :]
    H_full = Q.T @ A0 @ Q
    H_full = 0.5 * (H_full + H_full.T)
    coords = Q.T @ G                              # column a: coordinates of basis function u_a
    Lc = coords[:, :n] @ S_pinv                   # Loewdin cell directions in the full basis (orthonormal on supp)
    P_cells = Lc @ Lc.T
    ev_h, V_h = np.linalg.eigh(H_full)
    K = V_h.shape[1] if reference.window is None else min(int(reference.window), V_h.shape[1])
    E = V_h[:, :K] - P_cells @ V_h[:, :K]
    if K > 0:
        uu, ss, _ = np.linalg.svd(E, full_matrices=False)
        Wint = uu[:, ss > 1e-8 * max(1.0, float(ss[0]))] if ss.size else np.zeros((Q.shape[1], 0))
        Wint = Wint - P_cells @ Wint
        qq, _ = np.linalg.qr(Wint)
        Wint = qq[:, : Wint.shape[1]]
    else:
        Wint = np.zeros((Q.shape[1], 0))
    B = np.hstack([Lc, Wint])
    gram = B.T @ B
    target = np.zeros_like(gram)
    target[:n, :n] = Pi_cell
    target[n:, n:] = np.eye(Wint.shape[1])
    defect = float(np.max(np.abs(gram - target))) if gram.size else 0.0
    if defect > 1e-8:
        raise FloatingPointError(f"engine coordinates are not orthonormal in the physical metric ({defect:.2e})")
    H_state = B.T @ H_full @ B
    H_state = 0.5 * (H_state + H_state.T)
    cell_block_defect = float(np.max(np.abs(H_state[:n, :n] - L_cell))) / max(1.0, float(np.abs(L_cell).max()))
    Jt = B.T @ (Q.T @ Th @ Q) @ B
    Jt = 0.5 * (Jt - Jt.T)
    coeff = Q @ B
    g_ret = float("nan")
    if not reference.friedrichs:
        cg = coords[:, -1]                          # the unit apex mode in the full basis
        g_ret = float(np.sum((B.T @ cg) ** 2))      # how much of g_hat the kept state space holds
    return ApexInterior(
        reference=reference, n_cells=n, n_interior=Wint.shape[1], G_cell=G[:n, :n], A_cell=A0[:n, :n], S=S,
        S_pinv=S_pinv, Pi_cell=Pi_cell, L_cell=L_cell, H_state=H_state, Jtheta_state=Jt, coeff=coeff,
        cell_norms=mats["cell_norms"], cell_scale=scale, g_norm=float(mats["g_norm"]), flux=float(mats["flux"]),
        full_rank=int(keep.sum()), min_kept_gram=float(lam[keep].min()),
        reduction={"window": float(K), "full_dim": float(Q.shape[1]), "orthonormality_defect": defect,
                   "cell_block_defect": cell_block_defect, "g_retained": g_ret,
                   "H_full_lowest": float(ev_h[0]), "H_state_lowest": float(np.linalg.eigvalsh(H_state)[0])},
        _cells=tuple(cells),
    )


def interior_transfer(old: ApexInterior, new: ApexInterior) -> np.ndarray:
    """T = <f_new, f_old> in the physical L^2 metric (dim_new x dim_old), from one joint resolved Gram.

    Both installations must carry the same declared reference and interior representation: A is fixed, so a
    transfer between different apex_alpha values is refused.
    """
    if not old.reference.same_interior(new.reference):
        raise ValueError("transfer between different ApexReference declarations is refused: A is fixed")
    M, N = old.reference.resolution
    r1, r0 = old.reference.cutoff
    cells = list(old._cells) + list(new._cells)
    mats = resolved_matrices(cells, M, N, r1, r0, *old.reference.quadrature)
    G = mats["G"]
    if old.reference.friedrichs:
        G = G[:-1, :-1]
    no, nn = old.n_cells, new.n_cells
    shared = list(range(no + nn, G.shape[0]))
    idx_old = list(range(no)) + shared
    idx_new = list(range(no, no + nn)) + shared
    G_cross = G[np.ix_(idx_new, idx_old)].copy()
    G_cross[:nn, :] *= new.cell_scale[:, None]
    G_cross[:, :no] *= old.cell_scale[None, :]
    return new.coeff.T @ G_cross @ old.coeff
