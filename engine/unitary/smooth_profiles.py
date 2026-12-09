"""Smooth two-anchor native profiles on the 45-degree cone (chatgpt:6b03190c, OBELISK_SPEC section 4).

A second native family beside roughness.py's piecewise-linear lobes, under the same canon peak rule
([R-034], canon/fields_and_state.md 2.10): a cell's two designated highest-density points are P_r and
P_v, the vertical projections of its axle's ends, and the inward reach grows with the partner
displacement |Phi(P) - M| = d / sqrt 2.

Profile, in a Cartesian frame at the setpoint midpoint M on Gamma:

    V_P(x) = (t^2 - delta^2)^2 / (w_t^2 (w_t^2 + 4 delta^2)) + n^2 / w_n^2 + y^2 / w_y^2,
    delta = d / sqrt 2,   w_n^2 = w_n0^2 + (kappa delta)^2,   phi_P = exp(-V_P / 2) / norm.

t runs along the cone generator through both setpoints (toward the apex), n points inward toward
Phi(P) = M + delta e_n, and y is azimuthal. Every term of V_P is nonnegative and V_P vanishes only at
t = +-delta, n = y = 0, i.e. exactly at P_r = M + delta e_t and P_v = M - delta e_t. Those are the only
global maxima, with equal heights. The formula is smooth on all of R^3, so the profile stays
continuous through the centerline. That is why wide-span cells (D_b > 2 D_a), which roughness.py's
family must reject, have native profiles here.

Model choices (not canon): the four widths (defaults are the values of the bundle's recorded run),
equal peak heights, Gaussian-type tails (every pair of nearby cells overlaps a little), and the d = 0
policy.

d = 0 ([R-008]): by default a coalesced cell is silent, exactly as in roughness.py. Its column is zero
and it sits outside supp(G). coalesced_policy="merged" keeps the bundle's alternative (one smooth
peak at P) as an explicitly declared, non-default choice.

Fixed widths set a physical length, so this family is NOT self-similar under the apex contraction
T_c, whereas roughness.py's family is exactly. Near A, cells that differ only in angle lose
distinguishability, and cells that differ in scale span keep it (test_smooth_profiles.py).

Quadrature: genuine cone volume, D = 1 - h, r = D u, dV = D^2 u dD du dtheta, Gauss-Legendre in D and
u, periodic trapezoid in theta. No node sits on the centerline or at the apex. NumPy required.
"""
from __future__ import annotations

import math
from dataclasses import dataclass, field
from typing import List, Sequence, Tuple

import numpy as np
from numpy.polynomial.legendre import leggauss

TAU = 2.0 * math.pi
COALESCED_TOL = 1e-12
DEFAULT_ORDERS = (40, 32, 80)
_CHUNK = 20000


@dataclass(frozen=True)
class SmoothCell:
    """A canon cell by its setpoint heights, (r, h) = (1 - b, a) with 0 <= b <= a < 1, plus widths."""

    a: float
    b: float
    theta: float = 0.0
    tangent_width: float = 0.16
    azimuth_width: float = 0.18
    inward_floor: float = 0.12
    inward_ratio: float = 0.7

    def __post_init__(self) -> None:
        values = (self.a, self.b, self.theta, self.tangent_width, self.azimuth_width,
                  self.inward_floor, self.inward_ratio)
        if not all(math.isfinite(v) for v in values):
            raise ValueError("cell parameters must be finite")
        if not 0.0 <= self.b <= self.a < 1.0:
            raise ValueError("a cell needs 0 <= b <= a < 1")
        if min(self.tangent_width, self.azimuth_width, self.inward_floor) <= 0.0:
            raise ValueError("width floors must be strictly positive")
        if self.inward_ratio < 0.0:
            raise ValueError("inward ratio must be nonnegative")

    @property
    def d_a(self) -> float:
        return 1.0 - self.a

    @property
    def d_b(self) -> float:
        return 1.0 - self.b

    @property
    def departure(self) -> float:
        return self.a - self.b

    @property
    def span(self) -> float:
        """Scale span log(D_b / D_a) = s(a) - s(b) = -log J_3D (canon geometry 4.1, 5.1)."""
        return math.log(self.d_b / self.d_a)

    @property
    def coalesced(self) -> bool:
        return self.departure <= COALESCED_TOL

    @property
    def delta(self) -> float:
        return self.departure / math.sqrt(2.0)

    @property
    def inward_width(self) -> float:
        return math.sqrt(self.inward_floor ** 2 + (self.inward_ratio * self.delta) ** 2)

    def frame(self) -> Tuple[np.ndarray, np.ndarray]:
        """Midpoint M on Gamma and the orthonormal columns (e_t, e_n, e_y)."""
        c, s = math.cos(self.theta), math.sin(self.theta)
        m = 0.5 * (self.a + self.b)
        midpoint = np.array([(1.0 - m) * c, (1.0 - m) * s, m])
        e_t = np.array([-c, -s, 1.0]) / math.sqrt(2.0)
        e_n = np.array([-c, -s, -1.0]) / math.sqrt(2.0)
        e_y = np.array([-s, c, 0.0])
        return midpoint, np.column_stack((e_t, e_n, e_y))

    def anchors(self) -> np.ndarray:
        """Cartesian P_r (row 0) and P_v (row 1)."""
        c, s = math.cos(self.theta), math.sin(self.theta)
        return np.array([[self.d_a * c, self.d_a * s, self.a], [self.d_b * c, self.d_b * s, self.b]])

    def partner(self) -> np.ndarray:
        """Cartesian Phi(P) = (1 - a, theta, b)."""
        c, s = math.cos(self.theta), math.sin(self.theta)
        return np.array([self.d_a * c, self.d_a * s, self.b])


def potential(points: np.ndarray, cell: SmoothCell) -> np.ndarray:
    """V_P at Cartesian points of shape (..., 3); zero exactly at the two anchors."""
    midpoint, frame = cell.frame()
    t, n, y = np.moveaxis((np.asarray(points, dtype=float) - midpoint) @ frame, -1, 0)
    delta2 = cell.delta ** 2
    wt2 = cell.tangent_width ** 2
    return (t * t - delta2) ** 2 / (wt2 * (wt2 + 4.0 * delta2)) + n * n / cell.inward_width ** 2 \
        + y * y / cell.azimuth_width ** 2


def profile_and_gradient(points: np.ndarray, cell: SmoothCell) -> Tuple[np.ndarray, np.ndarray]:
    """Unnormalized phi = exp(-V/2) (value 1 at both anchors) and its Cartesian gradient."""
    xyz = np.asarray(points, dtype=float)
    midpoint, frame = cell.frame()
    t, n, y = np.moveaxis((xyz - midpoint) @ frame, -1, 0)
    delta2 = cell.delta ** 2
    wt2 = cell.tangent_width ** 2
    denom = wt2 * (wt2 + 4.0 * delta2)
    wn2, wy2 = cell.inward_width ** 2, cell.azimuth_width ** 2
    phi = np.exp(-0.5 * ((t * t - delta2) ** 2 / denom + n * n / wn2 + y * y / wy2))
    grad_local = np.stack((4.0 * t * (t * t - delta2) / denom, 2.0 * n / wn2, 2.0 * y / wy2), axis=-1)
    return phi, -0.5 * phi[..., None] * (grad_local @ frame.T)


def cone_quadrature(n_depth: int = DEFAULT_ORDERS[0], n_radius: int = DEFAULT_ORDERS[1],
                    n_angle: int = DEFAULT_ORDERS[2]) -> Tuple[np.ndarray, np.ndarray]:
    """Positive-weight product rule for integrals over the 45-degree cone C (sum of weights = pi/3)."""
    if min(n_depth, n_radius, n_angle) < 1:
        raise ValueError("quadrature orders must be positive")
    qd, wd = leggauss(n_depth)
    qu, wu = leggauss(n_radius)
    depth, wd = 0.5 * (qd + 1.0), 0.5 * wd
    ratio, wu = 0.5 * (qu + 1.0), 0.5 * wu
    angle = TAU * np.arange(n_angle) / n_angle
    dd, uu, tt = np.meshgrid(depth, ratio, angle, indexing="ij")
    rr = dd * uu
    points = np.stack((rr * np.cos(tt), rr * np.sin(tt), 1.0 - dd), axis=-1).reshape(-1, 3)
    weights = (wd[:, None, None] * wu[None, :, None] * dd ** 2 * uu * (TAU / n_angle)).reshape(-1)
    return points, weights


@dataclass
class SmoothOperators:
    cells: List[SmoothCell]
    G: np.ndarray
    A: np.ndarray
    norms: np.ndarray
    active: np.ndarray
    reasons: List[str]
    orders: Tuple[int, int, int]
    volume: float = field(default=float("nan"))

    @property
    def size(self) -> int:
        return len(self.cells)


def smooth_operators(cells: Sequence[SmoothCell], orders: Tuple[int, int, int] = DEFAULT_ORDERS,
                     coalesced_policy: str = "silent") -> SmoothOperators:
    """Bulk Gram G and stiffness A (gradient energy) of the unit-normalized smooth profiles.

    coalesced_policy="silent" (default, [R-008]): d = 0 cells get zero rows and columns.
    coalesced_policy="merged": d = 0 cells keep the single merged peak at P (declared alternative).
    """
    if coalesced_policy not in ("silent", "merged"):
        raise ValueError("coalesced_policy must be 'silent' or 'merged'")
    cells = list(cells)
    if not cells:
        raise ValueError("at least one cell is required")
    reasons = []
    for c in cells:
        if c.coalesced and coalesced_policy == "silent":
            reasons.append("coalesced: d = 0, no native profile, silent by default (R-008)")
        else:
            reasons.append("")
    live = [i for i, r in enumerate(reasons) if not r]
    points, weights = cone_quadrature(*orders)
    m = len(cells)
    mass = np.zeros((m, m))
    grad = np.zeros((m, m))
    for start in range(0, len(weights), _CHUNK):
        pts, w = points[start:start + _CHUNK], weights[start:start + _CHUNK]
        vals = np.zeros((len(w), m))
        grads = np.zeros((len(w), m, 3))
        for i in live:
            vals[:, i], grads[:, i, :] = profile_and_gradient(pts, cells[i])
        mass += vals.T @ (w[:, None] * vals)
        grad += np.einsum("q,qik,qjk->ij", w, grads, grads, optimize=True)
    norms = np.sqrt(np.clip(np.diag(mass), 0.0, None))
    active = norms > 1e-300
    for i in range(m):
        if not active[i] and not reasons[i]:
            reasons[i] = "unresolved: zero numerical mass at this quadrature"
    inv = np.where(active, 1.0 / np.where(active, norms, 1.0), 0.0)
    g = mass * np.outer(inv, inv)
    a = grad * np.outer(inv, inv)
    return SmoothOperators(cells, 0.5 * (g + g.T), 0.5 * (a + a.T), norms, active, reasons,
                           tuple(orders), float(weights.sum()))


def normalized_values(points: np.ndarray, ops: SmoothOperators) -> np.ndarray:
    """Unit-normalized profile values (columns) at the given points; silent cells are zero columns."""
    out = np.zeros((len(points), ops.size))
    for i, c in enumerate(ops.cells):
        if ops.active[i]:
            out[:, i] = profile_and_gradient(points, c)[0] / ops.norms[i]
    return out


def smooth_ring(a: float, b: float, m: int, offset: float = 0.0, **widths: float) -> List[SmoothCell]:
    """m cells sharing setpoint heights (a, b), evenly spaced in theta."""
    return [SmoothCell(a, b, (offset + TAU * j / m) % TAU, **widths) for j in range(m)]


def conditioning(g: np.ndarray) -> dict:
    """Condition number, participation ratio and eigenvalues of a Gram matrix."""
    ev = np.sort(np.clip(np.linalg.eigvalsh(0.5 * (g + g.T)), 0.0, None))[::-1]
    return {"cond": float(ev[0] / ev[-1]) if ev[-1] > 0 else float("inf"),
            "participation": float(ev.sum() ** 2 / (ev ** 2).sum()), "eigvals": ev}
