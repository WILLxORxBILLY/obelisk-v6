"""Legacy-free ApexReference unitary realization on the 3D cone (no `reference=None` path).

Installs an explicit `ApexReference` (finite self-adjoint boundary parameter `apex_alpha`
or Friedrichs `apex_alpha = inf`), resolves the interior field beyond the cell span via
`build_apex_interior`, exposes the principal Hermitian generator `H_A`, bounded Hermitian
and antisymmetric port residuals, azimuthal generator `J_theta`, and normalized Loewdin
native/cell port vectors.
"""
from __future__ import annotations

import math
from typing import Optional, Sequence, Tuple

import numpy as np
from scipy.linalg import expm

from .apex_engine import ApexInterior, ApexReference, build_apex_interior
from .smooth_profiles import SmoothCell, SmoothOperators, smooth_operators

RESIDUAL_MODES = ("hermitian", "antisymmetric")


class ObeliskSystem:
    """Clean, legacy-free `ApexReference`-mandatory unitary realization of `H_A`."""

    def __init__(
        self,
        axiom: str,
        cells: Sequence[SmoothCell],
        *,
        reference: ApexReference,
        orders: Tuple[int, int, int] = (28, 24, 56),
        coalesced_policy: str = "silent",
        tol: float = 1e-10,
        cell_weights: Optional[Sequence[float]] = None,
        roughness_scale: object = "none",
        excitation_capacity: Optional[float] = None,
    ) -> None:
        if not isinstance(reference, ApexReference):
            raise TypeError("ObeliskSystem requires an explicit ApexReference (`reference=None` legacy path is retired)")
        if not isinstance(axiom, str) or not axiom.strip():
            raise ValueError("ObeliskSystem requires a non-empty apex declaration label")
        if len(cells) == 0:
            raise ValueError("ObeliskSystem requires at least one SmoothCell")
        if isinstance(roughness_scale, str):
            if roughness_scale != "none":
                raise ValueError("with ApexReference, roughness_scale must be 'none' or a positive fixed scale")
            scale_val = 1.0
        elif isinstance(roughness_scale, (int, float)) and math.isfinite(roughness_scale) and roughness_scale > 0:
            scale_val = float(roughness_scale)
        else:
            raise ValueError("roughness_scale must be 'none' or a finite positive number")

        if excitation_capacity is not None:
            q_star = float(excitation_capacity)
            if not (math.isfinite(q_star) and q_star > 0.0):
                raise ValueError("excitation_capacity must be a finite positive Q*")
            self.excitation_capacity: Optional[float] = q_star
        else:
            self.excitation_capacity = None

        self.axiom = axiom.strip()
        self.cells: Tuple[SmoothCell, ...] = tuple(cells)
        self.n_cells = len(self.cells)
        self.reference = reference
        self.tol = float(tol)

        if cell_weights is None:
            w = np.ones(self.n_cells, dtype=float)
        else:
            w = np.asarray(cell_weights, dtype=float)
            if w.shape != (self.n_cells,) or not np.all(np.isfinite(w)) or np.any(w <= 0.0):
                raise ValueError(f"cell_weights must be {self.n_cells} finite positive numbers")
        self.cell_weights = w

        self.ops: SmoothOperators = smooth_operators(self.cells, orders=orders, coalesced_policy=coalesced_policy)
        self.structural_mask = np.array([1.0 if flag else 0.0 for flag in self.ops.active], dtype=float)

        self.apex: ApexInterior = build_apex_interior(self.cells, w, self.structural_mask, reference, tol=tol)
        self.dim = self.apex.dim
        self.S = self.apex.S
        self.S_pinv = self.apex.S_pinv
        self.Pi_cell = self.apex.Pi_cell

        self.J = np.zeros((self.dim, self.n_cells), dtype=float)
        self.J[: self.n_cells, : self.n_cells] = np.eye(self.n_cells)

        self.Pi = np.zeros((self.dim, self.dim), dtype=float)
        self.Pi[: self.n_cells, : self.n_cells] = self.Pi_cell
        self.Pi[self.n_cells :, self.n_cells :] = np.eye(self.apex.n_interior)

        self.L_scale = scale_val
        self.H_A = self.apex.H_state
        self.L_norm = self.Pi @ (self.H_A / self.L_scale) @ self.Pi
        self.Jtheta = self.apex.Jtheta_state

    def _port_direction(self, raw: np.ndarray) -> np.ndarray:
        b = self.Pi @ np.asarray(raw, dtype=complex)
        nb = float(np.linalg.norm(b))
        if nb <= 1e-12:
            raise ValueError("port direction has no component on active supp(G)")
        return b / nb

    def native_port(self, j: int) -> np.ndarray:
        """Normalized native footprint direction of cell j in physical L^2 state coordinates."""
        return self._port_direction(self.J @ self.S[:, int(j)])

    def cell_port(self, j: int) -> np.ndarray:
        """Normalized whitened cell direction Pi e_j / |Pi e_j|."""
        return self._port_direction(self.J @ self.Pi_cell[:, int(j)])

    def build_hamiltonian(
        self,
        poly_coeffs: Sequence[float] = (0.0, 1.0),
        residual: Optional[np.ndarray] = None,
        residual_mode: str = "hermitian",
        theta_flow: float = 0.0,
        residual_bound: Optional[float] = None,
    ) -> np.ndarray:
        if residual_mode not in RESIDUAL_MODES:
            raise ValueError(f"residual_mode must be one of {RESIDUAL_MODES}")
        coeffs = [float(c) for c in poly_coeffs]
        if not all(math.isfinite(c) for c in coeffs) or not math.isfinite(float(theta_flow)):
            raise ValueError("poly_coeffs and theta_flow must be finite")
        if residual is not None:
            E = np.asarray(residual, dtype=complex)
            if not np.all(np.isfinite(E)):
                raise ValueError("residual must be finite")
            if residual_bound is None or not (math.isfinite(residual_bound) and residual_bound >= 0.0):
                raise ValueError("with ApexReference a residual needs a declared physical norm bound")
            rnorm = float(np.linalg.norm(E, 2))
            if rnorm > float(residual_bound) * (1.0 + 1e-12):
                raise ValueError(f"residual exceeds declared physical bound ({rnorm:.4g} > {residual_bound:.4g})")

        H = np.zeros((self.dim, self.dim), dtype=complex)
        L_pow = self.Pi.astype(complex)
        for k, c_k in enumerate(coeffs):
            if k == 0:
                H = H + float(c_k) * self.Pi
            else:
                L_pow = L_pow @ self.L_norm
                H = H + float(c_k) * L_pow

        if residual is not None:
            if residual_mode == "hermitian":
                E_herm = 0.5 * (E + E.conj().T)
                H = H + self.Pi @ E_herm @ self.Pi
            else:
                if np.max(np.abs(E.imag)) > 1e-12 or np.max(np.abs(E.real + E.real.T)) > 1e-12:
                    raise ValueError("antisymmetric residual must be real antisymmetric")
                H = H + 1j * (self.Pi @ E.real @ self.Pi)

        if theta_flow != 0.0:
            H = H + 1j * float(theta_flow) * (self.Pi @ self.Jtheta @ self.Pi)
        return 0.5 * (H + H.conj().T)

    def unitary(self, t: float, **ham_kwargs: object) -> np.ndarray:
        """Exact matrix unitary U(t) = exp(-i t H)."""
        H = self.build_hamiltonian(**ham_kwargs)
        return expm(-1j * float(t) * H)
