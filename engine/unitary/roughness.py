"""Native cell profiles ([R-033], [R-034]), their 3D overlap G and stiffness A, roughness
L = S^+ A S^+, the pairing-preserving generator K_H, and the L2 gate B diag(alpha).

Canon (canon/geometry.md 5.2-5.4, canon/fields_and_state.md 2.10): a cell P = (1 - b, theta, a)
has an axle from P to its swap partner Phi(P) = (1 - a, theta, b). The axle's two ends project
vertically onto Gamma at P_v = pi_v(P) and P_r = pi_v(Phi(P)); those are the native profile's two
designated peaks. Phi(P) sets the inward direction and extent (|Phi(P) - M| = d / sqrt 2).

Model choices made here (theory/dynamics/native-cell-profiles.md), the simplest admissible family:

* Meridional amplitude psi = Lambda_r + Lambda_v, one piecewise-linear lobe per peak,
      Lambda_e(r, D) = max(0, 1 - |r - r_e| / (k d) - |D - D_e| / d),
  in the meridional (r, D) plane (D = 1 - h). It is measured along canon's two arm directions
  (radial and vertical) and scaled so each lobe's corners are exactly the axle's ends: from P_r
  the radial step k d reaches P and the vertical step d reaches Phi(P), and the same holds from
  P_v. The two lobes therefore meet along the axle, where psi = 0, and each has value 1 at its
  peak and nowhere else. The inward extent is |Phi(P) - M| = d / sqrt 2 on the 45-degree cone.
  Equal peak strengths (a and b do not fix them). Zero free parameters.
* Angular factor: piecewise-linear hat of half-width w (default) or a Fejer kernel.
* Native profile phi_i = psi_i(r, D) alpha_i(theta - theta_i) / norm, so p_i = phi_i^2 is a
  probability density on the interior; G_ij = <phi_i, phi_j> is the Bhattacharyya affinity.
* A coalesced cell (d = 0) has no profile: its support is the point P on Gamma_0, its column is
  zero, and it is excluded from the active subspace before any inverse-Gram step ([R-008]).

Hosts (rival geometries carrying the same abstract cells (a, b, theta)):
* Host("cone", slope=k): the interior r <= k D (k = 1 is canon's 45-degree cone). Setpoints
  P_r = (k D_a, D_a), P_v = (k D_b, D_b), cell (k D_b, D_a), partner (k D_a, D_b).
* Host("cylinder_twin", radius=R): the 45-degree cone's interior carried onto a solid cylinder
  by the measure-preserving map (r, D) -> (R r / D, D^3 / (3 R^2)). Every overlap is identical
  (same G exactly); only the metric, hence A, differs.

Exactness: each lobe is linear on four triangles. Every integral is taken over exact convex
polygons (triangle intersections clipped to the domain) with a collapsed Gauss rule, exact for the
polynomial integrands (mass, cone gradient) and spectrally accurate for the rational ones.
NumPy required.
"""
from __future__ import annotations

import math
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Sequence, Tuple

import numpy as np

TAU = 2.0 * math.pi

def _polar_from_b_numpy(b_mat: "object", tol: float = 1e-10) -> Dict[str, "object"]:
    """Compute partial-isometry polar decomposition B = Q S via Moore-Penrose pseudo-inverse of G = B^H B."""
    import numpy as np

    b = np.asarray(b_mat, dtype=np.complex128)
    t_dim, m_dim = b.shape
    g = b.conj().T @ b
    g = 0.5 * (g + g.conj().T)
    eigvals, eigvecs = np.linalg.eigh(g)
    active = eigvals > tol
    rank = int(np.sum(active))

    sqrt_vals = np.where(active, np.sqrt(np.maximum(eigvals, 0.0)), 0.0)
    pinv_sqrt_vals = np.where(active, 1.0 / np.where(active, sqrt_vals, 1.0), 0.0)

    s_mat = (eigvecs * sqrt_vals) @ eigvecs.conj().T
    g_pinv_sqrt = (eigvecs * pinv_sqrt_vals) @ eigvecs.conj().T
    q_mat = b @ g_pinv_sqrt

    pi_cell = q_mat.conj().T @ q_mat
    pi_int = q_mat @ q_mat.conj().T

    k_mat = np.zeros((t_dim + m_dim, t_dim + m_dim), dtype=np.complex128)
    k_mat[:t_dim, t_dim:] = b
    k_mat[t_dim:, :t_dim] = b.conj().T

    r_mat = np.zeros_like(k_mat)
    r_mat[:t_dim, t_dim:] = q_mat
    r_mat[t_dim:, :t_dim] = q_mat.conj().T

    pi_full = np.zeros_like(k_mat)
    pi_full[:t_dim, :t_dim] = pi_int
    pi_full[t_dim:, t_dim:] = pi_cell

    w_mat = np.zeros((t_dim + m_dim, m_dim), dtype=np.complex128)
    w_mat[:t_dim, :] = q_mat / math.sqrt(2.0)
    w_mat[t_dim:, :] = pi_cell / math.sqrt(2.0)

    return {
        "B": b,
        "G": g,
        "S": s_mat,
        "Q": q_mat,
        "K": k_mat,
        "R": r_mat,
        "Pi": pi_full,
        "Pi_cell": pi_cell,
        "Pi_int": pi_int,
        "W": w_mat,
        "rank": rank,
        "eigvals": eigvals,
    }


_EPS = 1e-14
COALESCED_TOL = 1e-12


# ------------------------------------------------------------------------------------ cells and hosts


@dataclass(frozen=True)
class NativeCell:
    """A canon cell by its setpoint heights: (r, h) = (1 - b, a), 0 <= b <= a < 1 (fields 3.2)."""

    a: float
    b: float
    theta: float
    half_width: float = TAU / 12.0  # angular hat half-width (model choice)

    def __post_init__(self) -> None:
        if not 0.0 <= self.b <= self.a < 1.0:
            raise ValueError("a cell needs 0 <= b <= a < 1")
        if not 0.0 < self.half_width <= math.pi:
            raise ValueError("angular half-width must be in (0, pi]")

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
    def coalesced(self) -> bool:
        return self.departure <= COALESCED_TOL

    @property
    def native_admissible(self) -> bool:
        """The lobe at P_r stays off the centerline iff D_b <= 2 D_a (r_min = k (D_a - d) >= 0)."""
        return self.coalesced or self.d_b <= 2.0 * self.d_a + 1e-12

    def axle(self, slope: float = 1.0) -> Dict[str, Tuple[float, float]]:
        """(r, D) of the cell, its partner, both setpoints and the midpoint M on a slope-k cone."""
        k = slope
        return {
            "cell": (k * self.d_b, self.d_a),
            "partner": (k * self.d_a, self.d_b),
            "radial_setpoint": (k * self.d_a, self.d_a),
            "vertical_setpoint": (k * self.d_b, self.d_b),
            "midpoint": (0.5 * k * (self.d_a + self.d_b), 0.5 * (self.d_a + self.d_b)),
        }


@dataclass(frozen=True)
class Host:
    kind: str = "cone"
    slope: float = 1.0
    radius: float = 1.0
    label: str = ""

    def __post_init__(self) -> None:
        if self.kind not in ("cone", "cylinder_twin"):
            raise ValueError("kind must be 'cone' or 'cylinder_twin'")
        if self.slope <= 0.0 or self.radius <= 0.0:
            raise ValueError("slope and radius must be positive")
        if self.kind == "cylinder_twin" and abs(self.slope - 1.0) > 1e-15:
            raise ValueError("the cylinder twin carries the 45-degree cone (slope 1)")

    @property
    def name(self) -> str:
        if self.label:
            return self.label
        if self.kind == "cylinder_twin":
            return f"cylinder twin (R={self.radius:g})"
        return f"cone {math.degrees(math.atan(self.slope)):.0f} deg"


CANON = Host("cone", 1.0, label="cone 45 deg (canon)")


def cone_host(half_angle_deg: float) -> Host:
    return Host("cone", math.tan(math.radians(half_angle_deg)), label=f"cone {half_angle_deg:g} deg")


# ------------------------------------------------------------------------------------ polygons


def _clip(poly: List[Tuple[float, float]], hp: Tuple[float, float, float]) -> List[Tuple[float, float]]:
    """Clip a convex polygon by the half-plane alpha r + beta D <= gamma (Sutherland-Hodgman)."""
    al, be, ga = hp
    out: List[Tuple[float, float]] = []
    n = len(poly)
    for i in range(n):
        p, q = poly[i], poly[(i + 1) % n]
        fp = al * p[0] + be * p[1] - ga
        fq = al * q[0] + be * q[1] - ga
        if fp <= _EPS:
            out.append(p)
        if (fp < -_EPS and fq > _EPS) or (fp > _EPS and fq < -_EPS):
            t = fp / (fp - fq)
            out.append((p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1])))
    return out


def _polygon_area(poly: Sequence[Tuple[float, float]]) -> float:
    s = 0.0
    for i in range(len(poly)):
        x0, y0 = poly[i]
        x1, y1 = poly[(i + 1) % len(poly)]
        s += x0 * y1 - x1 * y0
    return 0.5 * s


def _triangle_rule(n: int) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Collapsed (Duffy) Gauss-Legendre rule on the reference triangle (0,0), (1,0), (0,1)."""
    x, w = np.polynomial.legendre.leggauss(n)
    u = 0.5 * (x + 1.0)
    wu = 0.5 * w
    uu, vv = np.meshgrid(u, u, indexing="ij")
    ww = np.outer(wu, wu) * uu
    # point = (u (1 - v), u v)
    return (uu * (1.0 - vv)).ravel(), (uu * vv).ravel(), ww.ravel()


_TRI = _triangle_rule(8)


def _polygon_points(poly: Sequence[Tuple[float, float]]) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Quadrature points (r, D, weight) on a convex polygon by fan triangulation."""
    p0 = poly[0]
    rs, ds, ws = [], [], []
    s, t, w = _TRI
    for i in range(1, len(poly) - 1):
        p1, p2 = poly[i], poly[i + 1]
        e1 = (p1[0] - p0[0], p1[1] - p0[1])
        e2 = (p2[0] - p0[0], p2[1] - p0[1])
        jac = abs(e1[0] * e2[1] - e1[1] * e2[0])
        if jac <= 1e-300:
            continue
        rs.append(p0[0] + s * e1[0] + t * e2[0])
        ds.append(p0[1] + s * e1[1] + t * e2[1])
        ws.append(w * jac)
    if not rs:
        return np.empty(0), np.empty(0), np.empty(0)
    return np.concatenate(rs), np.concatenate(ds), np.concatenate(ws)


# ------------------------------------------------------------------------------------ lobes


@dataclass(frozen=True)
class _Piece:
    """One linear facet of a lobe: Lambda = c0 + cr r + cD D on a triangle."""

    tri: Tuple[Tuple[float, float], ...]
    halfplanes: Tuple[Tuple[float, float, float], ...]
    c0: float
    cr: float
    cd: float


def _lobe_pieces(r_e: float, d_e: float, rad_r: float, rad_d: float) -> List[_Piece]:
    out = []
    for sr in (1.0, -1.0):
        for sd in (1.0, -1.0):
            cr, cd = -sr / rad_r, -sd / rad_d
            c0 = 1.0 + sr * r_e / rad_r + sd * d_e / rad_d
            tri = ((r_e, d_e), (r_e + sr * rad_r, d_e), (r_e, d_e + sd * rad_d))
            hps = (
                (-sr, 0.0, -sr * r_e),
                (0.0, -sd, -sd * d_e),
                (sr / rad_r, sd / rad_d, 1.0 + sr * r_e / rad_r + sd * d_e / rad_d),
            )
            out.append(_Piece(tri, hps, c0, cr, cd))
    return out


def cell_pieces(cell: NativeCell, slope: float = 1.0) -> List[_Piece]:
    """The eight linear facets of psi = Lambda_r + Lambda_v (empty for a coalesced cell)."""
    if cell.coalesced:
        return []
    k, d = slope, cell.departure
    return _lobe_pieces(k * cell.d_a, cell.d_a, k * d, d) + _lobe_pieces(k * cell.d_b, cell.d_b, k * d, d)


def _domain(slope: float) -> Tuple[Tuple[float, float, float], ...]:
    """Interior of the slope-k cone in (r, D): r >= 0, r <= k D, D <= 1."""
    return ((-1.0, 0.0, 0.0), (1.0, -slope, 0.0), (0.0, 1.0, 1.0))


def meridional_amplitude(cell: NativeCell, r: np.ndarray, depth: np.ndarray, slope: float = 1.0,
                         clip: bool = True) -> np.ndarray:
    """psi(r, D) on the interior (zero outside r <= k D, D <= 1 unless clip=False)."""
    r = np.asarray(r, dtype=float)
    depth = np.asarray(depth, dtype=float)
    if cell.coalesced:
        return np.zeros(np.broadcast(r, depth).shape)
    k, d = slope, cell.departure
    out = np.zeros(np.broadcast(r, depth).shape)
    for d_e in (cell.d_a, cell.d_b):
        out = out + np.maximum(0.0, 1.0 - np.abs(r - k * d_e) / (k * d) - np.abs(depth - d_e) / d)
    if not clip:
        return out
    inside = (r >= 0.0) & (r <= k * depth + 1e-12) & (depth <= 1.0 + 1e-12)
    return np.where(inside, out, 0.0)


# ------------------------------------------------------------------------------------ angular factor


def hat(delta: np.ndarray, w: float) -> np.ndarray:
    x = (np.asarray(delta, dtype=float) + math.pi) % TAU - math.pi
    return np.maximum(0.0, 1.0 - np.abs(x) / w)


def _hat_pair(delta: float, w1: float, w2: float) -> Tuple[float, float]:
    """Exact (int h1 h2, int h1' h2') over the circle for hats centred at 0 and delta."""
    m0 = m1 = 0.0
    for k in (-1, 0, 1):
        c = delta + k * TAU
        lo, hi = max(-w1, c - w2), min(w1, c + w2)
        if hi <= lo:
            continue
        pts = sorted({lo, hi} | {p for p in (0.0, c) if lo < p < hi})
        for x0, x1 in zip(pts[:-1], pts[1:]):
            xm = 0.5 * (x0 + x1)
            f = lambda x: max(0.0, 1.0 - abs(x) / w1) * max(0.0, 1.0 - abs(x - c) / w2)
            m0 += (x1 - x0) * (f(x0) + 4.0 * f(xm) + f(x1)) / 6.0  # Simpson: exact for quadratics
            g1 = -math.copysign(1.0, xm) / w1
            g2 = -math.copysign(1.0, xm - c) / w2
            m1 += (x1 - x0) * g1 * g2
    return m0, m1


def angular_matrices(cells: Sequence[NativeCell], angular: str = "hat", fejer_order: Optional[Sequence[int]] = None
                     ) -> Tuple[np.ndarray, np.ndarray]:
    """A0_ij = int alpha_i alpha_j dtheta and A1_ij = int alpha_i' alpha_j' dtheta."""
    n = len(cells)
    a0 = np.zeros((n, n))
    a1 = np.zeros((n, n))
    if angular == "hat":
        cache: Dict[Tuple[int, int, int], Tuple[float, float]] = {}
        for i in range(n):
            for j in range(i, n):
                ci, cj = cells[i], cells[j]
                delta = (cj.theta - ci.theta) % TAU
                key = (int(round(delta * 1e10)), int(round(ci.half_width * 1e10)), int(round(cj.half_width * 1e10)))
                val = cache.get(key)
                if val is None:
                    val = _hat_pair(delta, ci.half_width, cj.half_width)
                    cache[key] = val
                a0[i, j] = a0[j, i] = val[0]
                a1[i, j] = a1[j, i] = val[1]
        return a0, a1
    if angular == "fejer":
        if fejer_order is None:
            raise ValueError("Fejer angular factors need an order per cell")
        for i in range(n):
            for j in range(i, n):
                kmax = min(fejer_order[i], fejer_order[j])
                delta = cells[j].theta - cells[i].theta
                ks = np.arange(-kmax, kmax + 1)
                ci = 1.0 - np.abs(ks) / (fejer_order[i] + 1.0)
                cj = 1.0 - np.abs(ks) / (fejer_order[j] + 1.0)
                cos = np.cos(ks * delta)
                a0[i, j] = a0[j, i] = TAU * float(np.sum(ci * cj * cos))
                a1[i, j] = a1[j, i] = TAU * float(np.sum(ks * ks * ci * cj * cos))
        return a0, a1
    raise ValueError("angular must be 'hat' or 'fejer'")


# ------------------------------------------------------------------------------------ meridional integrals


def _support_box(cell: NativeCell, slope: float) -> Tuple[float, float, float, float]:
    k, d = slope, cell.departure
    return (k * (cell.d_a - d), k * (cell.d_b + d), cell.d_a - d, cell.d_b + d)


def _boxes_meet(b1, b2) -> bool:
    return not (b1[1] < b2[0] or b2[1] < b1[0] or b1[3] < b2[2] or b2[3] < b1[2])


def _pair_integrals(ci: NativeCell, cj: NativeCell, host: Host) -> Dict[str, float]:
    """All meridional integrals of the pair: mass, gradient and 1/r terms in the host metric."""
    slope = host.slope
    dom = _domain(slope)
    out = {"mass": 0.0, "grad": 0.0, "inv": 0.0}
    pi_, pj = cell_pieces(ci, slope), cell_pieces(cj, slope)
    big = host.radius
    for p in pi_:
        for q in pj:
            poly = list(p.tri)
            for hp in q.halfplanes + dom:
                poly = _clip(poly, hp)
                if len(poly) < 3:
                    break
            if len(poly) < 3 or abs(_polygon_area(poly)) < 1e-18:
                continue
            r, dd, w = _polygon_points(poly)
            if r.size == 0:
                continue
            lp = p.c0 + p.cr * r + p.cd * dd
            lq = q.c0 + q.cr * r + q.cd * dd
            prod = lp * lq
            out["mass"] += float(np.sum(w * prod * r))
            if host.kind == "cone":
                out["grad"] += (p.cr * q.cr + p.cd * q.cd) * float(np.sum(w * r))
                out["inv"] += float(np.sum(w * prod / r))
            else:
                # cylinder twin metric pulled back: d_r' = (D/R) d_r, d_z = (R^2/D^2)(d_D + (r/D) d_r),
                # angular 1/r'^2 = D^2 / (R^2 r^2); the volume element is preserved (r dr dD).
                gp_z = p.cd + (r / dd) * p.cr
                gq_z = q.cd + (r / dd) * q.cr
                integrand = (dd * dd / (big * big)) * p.cr * q.cr + (big ** 4 / dd ** 4) * gp_z * gq_z
                out["grad"] += float(np.sum(w * integrand * r))
                out["inv"] += float(np.sum(w * prod * dd * dd / (big * big * r)))
    return out


def meridional_matrices(cells: Sequence[NativeCell], host: Host, need: Optional[np.ndarray] = None
                        ) -> Dict[str, np.ndarray]:
    """M_mass, M_grad, M_inv for every pair (cached by setpoint pair; `need` masks pairs to compute)."""
    n = len(cells)
    mats = {k: np.zeros((n, n)) for k in ("mass", "grad", "inv")}
    boxes = [_support_box(c, host.slope) if not c.coalesced else None for c in cells]
    cache: Dict[Tuple, Dict[str, float]] = {}
    for i in range(n):
        if boxes[i] is None:
            continue
        for j in range(i, n):
            if boxes[j] is None or (need is not None and not need[i, j]):
                continue
            if not _boxes_meet(boxes[i], boxes[j]):
                continue
            key = (round(cells[i].a, 12), round(cells[i].b, 12), round(cells[j].a, 12), round(cells[j].b, 12))
            val = cache.get(key)
            if val is None:
                val = _pair_integrals(cells[i], cells[j], host)
                cache[key] = val
                cache[(key[2], key[3], key[0], key[1])] = val
            for k in mats:
                mats[k][i, j] = mats[k][j, i] = val[k]
    return mats


# ------------------------------------------------------------------------------------ operators


@dataclass
class NativeOperators:
    cells: List[NativeCell]
    host: Host
    G: np.ndarray
    A: np.ndarray
    norms: np.ndarray
    active: np.ndarray
    reasons: List[str]
    mer: Dict[str, np.ndarray] = field(repr=False, default_factory=dict)
    ang: Tuple[np.ndarray, np.ndarray] = field(repr=False, default=(None, None))

    @property
    def size(self) -> int:
        return len(self.cells)


def native_operators(cells: Sequence[NativeCell], host: Host = CANON, angular: str = "hat",
                     fejer_order: Optional[Sequence[int]] = None) -> NativeOperators:
    """Bhattacharyya Gram G and stiffness A of the unit-normalized native profiles on `host`.

    Coalesced cells (d = 0) and cells whose profile would cross the centerline are inactive: their
    rows and columns are zero and `reasons` says why.
    """
    cells = list(cells)
    reasons = []
    for c in cells:
        if c.coalesced:
            reasons.append("coalesced: d = 0, support is the single point P on Gamma_0 (R-008)")
        elif not c.native_admissible:
            raise ValueError(
                f"cell (a={c.a}, b={c.b}) has D_b > 2 D_a: its P_r lobe would cross the centerline, where "
                "theta is undefined (canon geometry 1.3), so the profile would be discontinuous there")
        else:
            reasons.append("")
    a0, a1 = angular_matrices(cells, angular, fejer_order)
    need = (np.abs(a0) > 0.0) | (np.abs(a1) > 0.0)
    mer = meridional_matrices(cells, host, need)
    unnorm_g = mer["mass"] * a0
    unnorm_a = mer["grad"] * a0 + mer["inv"] * a1
    norms = np.sqrt(np.clip(np.diag(unnorm_g), 0.0, None))
    active = norms > 1e-300
    for i, c in enumerate(cells):
        if not active[i] and not reasons[i]:
            reasons[i] = "empty support after clipping to the interior"
    inv = np.where(active, 1.0 / np.where(active, norms, 1.0), 0.0)
    g = unnorm_g * np.outer(inv, inv)
    a = unnorm_a * np.outer(inv, inv)
    return NativeOperators(cells, host, 0.5 * (g + g.T), 0.5 * (a + a.T), norms, active, reasons, mer, (a0, a1))


def roughness(g: np.ndarray, a: np.ndarray, tol: float = 1e-10) -> Dict[str, np.ndarray]:
    """S = sqrt(G), its pseudo-inverse on supp(G), and L = S^+ A S^+ (zero off the active subspace)."""
    g = 0.5 * (np.asarray(g) + np.asarray(g).T)
    w, v = np.linalg.eigh(g)
    keep = w > tol * max(1.0, float(np.max(w)))
    sq = np.where(keep, np.sqrt(np.clip(w, 0.0, None)), 0.0)
    isq = np.where(keep, 1.0 / np.where(keep, sq, 1.0), 0.0)
    s = (v * sq) @ v.T
    s_pinv = (v * isq) @ v.T
    proj = (v * keep) @ v.T
    lmat = s_pinv @ a @ s_pinv
    return {"S": s, "S_pinv": s_pinv, "Pi": proj, "L": 0.5 * (lmat + lmat.T), "rank": int(np.sum(keep)),
            "eigvals_G": w}


# ------------------------------------------------------------------------------------ bridge pieces


def pairing_generator(b: np.ndarray, h: np.ndarray) -> Dict[str, np.ndarray]:
    """K_H = [[Q J Q^H, B], [B^H, J]] with J = H - S: K_H W = W H and [R, K_H] = 0 for Hermitian H on supp(G)."""


    pol = _polar_from_b_numpy(b)
    q, s, w_mat, r_op, pi_cell = pol["Q"], pol["S"], pol["W"], pol["R"], pol["Pi_cell"]
    h = pi_cell @ np.asarray(h, dtype=np.complex128) @ pi_cell
    j = h - s
    t_dim, m_dim = b.shape
    k = np.zeros((t_dim + m_dim, t_dim + m_dim), dtype=np.complex128)
    k[:t_dim, :t_dim] = q @ j @ q.conj().T
    k[:t_dim, t_dim:] = b
    k[t_dim:, :t_dim] = b.conj().T
    k[t_dim:, t_dim:] = j
    return {"K_H": k, "W": w_mat, "R": r_op, "H": h, "Q": q, "S": s,
            "kw_err": float(np.linalg.norm(k @ w_mat - w_mat @ h)),
            "rk_err": float(np.linalg.norm(r_op @ k - k @ r_op))}


def gate(b: np.ndarray, alpha: Sequence[float]) -> np.ndarray:
    """B_alpha = B diag(alpha): an alpha_i = 0 cell has a zero column, so it writes nothing ([R-026])."""
    alpha = np.asarray(alpha, dtype=float)
    if np.any(alpha < 0.0) or np.any(alpha > 1.0):
        raise ValueError("activations must lie in [0, 1]")
    return np.asarray(b) * alpha[None, :]


def footprint_columns(g: np.ndarray, interior_dim: Optional[int] = None, seed: int = 20261122) -> np.ndarray:
    """A real B with B^T B = G: an isometry V (orthonormal interior coordinates) times sqrt(G).

    Only G matters to the bridge and the observer; V fixes coordinates for the interior.
    """
    g = np.asarray(g, dtype=float)
    m = g.shape[0]
    t = m + 8 if interior_dim is None else interior_dim
    rng = np.random.default_rng(seed)
    v, _ = np.linalg.qr(rng.normal(size=(t, m)))
    w, vecs = np.linalg.eigh(0.5 * (g + g.T))
    s = (vecs * np.sqrt(np.clip(w, 0.0, None))) @ vecs.T
    return v @ s


# ------------------------------------------------------------------------------------ layouts and checks


def ring_cells(rings: Sequence[Tuple[float, float, int]], offset_half: bool = True) -> List[NativeCell]:
    """Cells of rings given as (D_a, D_b, m): m cells evenly spaced in theta with hat half-width 2 pi / m."""
    cells = []
    for d_a, d_b, m in rings:
        off = math.pi / m if offset_half else 0.0
        for j in range(m):
            cells.append(NativeCell(1.0 - d_a, 1.0 - d_b, (off + TAU * j / m) % TAU, TAU / m))
    return cells


def peak_report(cell: NativeCell, slope: float = 1.0, n: int = 801) -> Dict[str, float]:
    """Where psi is largest on a fine meridional grid, and its value at P_r, P_v, M and Phi(P)."""
    ax = cell.axle(slope)
    d = cell.departure
    rr = np.linspace(max(0.0, slope * (cell.d_a - d)), slope * min(1.0, cell.d_b + d), n)
    dd = np.linspace(max(1e-9, cell.d_a - d), min(1.0, cell.d_b + d), n)
    rg, dg = np.meshgrid(rr, dd, indexing="ij")
    psi = meridional_amplitude(cell, rg, dg, slope)
    peak = float(psi.max())
    near = psi >= peak - 1e-9
    pts = np.stack([rg[near], dg[near]], axis=1)
    dist = lambda p: np.min(np.hypot(pts[:, 0] - p[0], pts[:, 1] - p[1]))
    val = lambda p: float(meridional_amplitude(cell, np.array(p[0]), np.array(p[1]), slope))
    return {
        "max": peak,
        "at_radial_setpoint": val(ax["radial_setpoint"]),
        "at_vertical_setpoint": val(ax["vertical_setpoint"]),
        "at_midpoint": val(ax["midpoint"]),
        "at_partner": val(ax["partner"]),
        "max_points_far_from_both_setpoints": float(np.sum(
            (np.hypot(pts[:, 0] - ax["radial_setpoint"][0], pts[:, 1] - ax["radial_setpoint"][1]) > 2 * (rr[1] - rr[0]) + 2 * (dd[1] - dd[0]))
            & (np.hypot(pts[:, 0] - ax["vertical_setpoint"][0], pts[:, 1] - ax["vertical_setpoint"][1]) > 2 * (rr[1] - rr[0]) + 2 * (dd[1] - dd[0])))),
        "inward_extent": d / math.sqrt(2.0) if abs(slope - 1.0) < 1e-15 else float("nan"),
    }


def brute_force_pair(ci: NativeCell, cj: NativeCell, host: Host = CANON, n_r: int = 600, n_d: int = 600,
                     n_t: int = 720) -> Dict[str, float]:
    """Independent check of G_ij and A_ij by midpoint sums on a 3D grid with finite differences."""
    k = host.slope
    r = (np.arange(n_r) + 0.5) / n_r * k
    dep = (np.arange(n_d) + 0.5) / n_d
    th = (np.arange(n_t) + 0.5) / n_t * TAU
    dr, dD, dt = k / n_r, 1.0 / n_d, TAU / n_t
    rg, dg = np.meshgrid(r, dep, indexing="ij")
    inside = rg <= k * dg

    def parts(c: NativeCell):
        psi = meridional_amplitude(c, rg, dg, k)
        h = 1e-6
        raw = lambda x, y: meridional_amplitude(c, x, y, k, clip=False)
        pr = (raw(rg + h, dg) - raw(rg - h, dg)) / (2 * h)
        pd = (raw(rg, dg + h) - raw(rg, dg - h)) / (2 * h)
        al = hat(th - c.theta, c.half_width)
        hh = 1e-6
        dal = (hat(th - c.theta + hh, c.half_width) - hat(th - c.theta - hh, c.half_width)) / (2 * hh)
        return psi, pr, pd, al, dal

    pi_, pri, pdi, ali, dali = parts(ci)
    pj_, prj, pdj, alj, dalj = parts(cj)
    wgt = np.where(inside, rg, 0.0) * dr * dD
    if host.kind == "cone":
        mass = float(np.sum(wgt * pi_ * pj_))
        grad = float(np.sum(wgt * (pri * prj + pdi * pdj)))
        inv = float(np.sum(np.where(inside, pi_ * pj_ / rg, 0.0) * dr * dD))
    else:
        big = host.radius
        gzi, gzj = pdi + (rg / dg) * pri, pdj + (rg / dg) * prj
        mass = float(np.sum(wgt * pi_ * pj_))
        grad = float(np.sum(wgt * ((dg ** 2 / big ** 2) * pri * prj + (big ** 4 / dg ** 4) * gzi * gzj)))
        inv = float(np.sum(np.where(inside, pi_ * pj_ * dg ** 2 / (big ** 2 * rg), 0.0) * dr * dD))
    a0 = float(np.sum(ali * alj) * dt)
    a1 = float(np.sum(dali * dalj) * dt)
    return {"mass": mass, "grad": grad, "inv": inv, "a0": a0, "a1": a1}
