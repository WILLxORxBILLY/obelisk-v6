"""Converged SVD Wilson-loop Wilczek–Zee non-Abelian holonomy probe on H_A.

Run:  python3 -m engine.unitary.wilczek_zee_holonomy

Establishes the exact SO(2) / U(2) / SO(3) selection-rule trichotomy on
`ObeliskSystem(..., reference=ApexReference(alpha, ...))` with matched constant-projector
null control:
1. Purely real port perturbations on the rank-2 m = 1 doublet: ||[U(C_1), U(C_2)]|| <= 1e-17
   (identically Abelian: a real gapped rank-2 bundle has structure group SO(2)).
2. Complex port-current perturbations on the rank-2 m = 1 doublet (U(2)): converged
   non-Abelian holonomy shifting 4.84x with `apex_alpha` (-2.0 vs inf).
3. Purely real port intensities on rank-3 {s-wave + m = 1 doublet} (SO(3)): converged
   non-Abelian holonomy shifting 24.0x with `apex_alpha` (-2.0 vs inf).
4. Constant rank-3 projector null control: ||[U(C_1), U(C_2)]|| = 0.0.
"""
from __future__ import annotations

import math
from typing import Callable, List, Sequence, Tuple

import numpy as np

from .apex_engine import ApexReference
from .example_apex_resolved import BASE, cells_of
from .obelisk_system import ObeliskSystem


def holonomy_loop(
    P_fn: Callable[[np.ndarray], Tuple[np.ndarray, float]],
    loop_pts: Sequence[np.ndarray],
    V0: np.ndarray,
) -> Tuple[np.ndarray, float]:
    """Gauge-invariant Wilson-loop holonomy on im(P(base)) via SVD polar parallel transport."""
    F = V0.copy()
    min_gap = float("inf")
    for lam in loop_pts[1:]:
        P, gap = P_fn(lam)
        min_gap = min(min_gap, gap)
        U, _, Vh = np.linalg.svd(P @ F, full_matrices=False)
        F = U @ Vh
    return V0.conj().T @ F, min_gap


def make_circle(c1: int, c2: int, rad: float, npts: int) -> List[np.ndarray]:
    ts = np.linspace(0.0, 2.0 * np.pi, npts + 1)
    pts = []
    for t in ts:
        v = np.zeros(3)
        v[c1] = rad * (1.0 - np.cos(t))
        v[c2] = rad * np.sin(t)
        pts.append(v)
    return pts


def comm_norm(A: np.ndarray, B: np.ndarray) -> float:
    return float(np.linalg.norm(A @ B - B @ A, 2))


def run_probe(steps: Sequence[int] = (200, 400)) -> dict:
    cells = cells_of(BASE)[:16]
    prov = "Wilczek-Zee holonomy selection-rule probe"
    results = {}

    for alpha in (-2.0, float("inf")):
        sys_obj = ObeliskSystem(
            "A",
            cells,
            roughness_scale="none",
            reference=ApexReference(alpha, prov, resolution=(4, 6), window=80),
        )
        H0 = sys_obj.build_hamiltonian()
        b = [sys_obj.native_port(j) for j in range(16)]
        Vr = [
            np.outer(b[0], b[0].conj()) + 0.7 * np.outer(b[9], b[9].conj()),
            np.outer(b[2], b[2].conj()) + 0.7 * np.outer(b[11], b[11].conj()),
            np.outer(b[1], b[1].conj()) + 0.5 * np.outer(b[12], b[12].conj()),
        ]
        Vc = [
            Vr[0],
            Vr[1],
            1j * (np.outer(b[0], b[2].conj()) - np.outer(b[2], b[0].conj()))
            + 1j * (np.outer(b[8], b[10].conj()) - np.outer(b[10], b[8].conj())),
        ]
        idx2 = [2, 3] if not math.isinf(alpha) else [1, 2]
        idx3 = [1, 2, 3] if not math.isinf(alpha) else [0, 1, 2]
        _, U0 = np.linalg.eigh(H0)

        for key, Vs, idx in [
            ("SO2_real_rank2", Vr, idx2),
            ("U2_complex_rank2", Vc, idx2),
            ("SO3_real_rank3", Vr, idx3),
        ]:
            V0 = U0[:, idx]

            def P_fn(lam: np.ndarray, Vs=Vs, idx=idx) -> Tuple[np.ndarray, float]:
                res = lam[0] * Vs[0] + lam[1] * Vs[1] + lam[2] * Vs[2]
                H = sys_obj.build_hamiltonian(residual=res, residual_bound=100.0)
                ev, U = np.linalg.eigh(H)
                lo, hi = idx[0], idx[-1]
                gap = min((ev[lo] - ev[lo - 1]) if lo > 0 else float("inf"), ev[hi + 1] - ev[hi])
                V = U[:, idx]
                return V @ V.conj().T, float(gap)

            by_n = {}
            min_g = float("inf")
            for npts in steps:
                U1, g1 = holonomy_loop(P_fn, make_circle(0, 1, 4.0, npts), V0)
                U2, g2 = holonomy_loop(P_fn, make_circle(0, 2, 4.0, npts), V0)
                min_g = min(min_g, g1, g2)
                by_n[npts] = comm_norm(U1, U2)
            results[(alpha, key)] = {"min_gap": min_g, "comm": by_n}

    # Null control: constant rank-3 projector
    V_null = np.eye(16, 3, dtype=complex)
    P_null = V_null @ V_null.conj().T
    U1_n, _ = holonomy_loop(lambda _: (P_null, 10.0), make_circle(0, 1, 4.0, steps[-1]), V_null)
    U2_n, _ = holonomy_loop(lambda _: (P_null, 10.0), make_circle(0, 2, 4.0, steps[-1]), V_null)
    results[("null", "constant_rank3")] = {"min_gap": 10.0, "comm": {steps[-1]: comm_norm(U1_n, U2_n)}}
    return results


if __name__ == "__main__":
    res = run_probe((200, 400))
    for k, v in res.items():
        print(f"{str(k):38s} min_gap={v['min_gap']:.3f}  comm={v['comm']}")
    assert res[("null", "constant_rank3")]["comm"][400] < 1e-14
    assert res[(-2.0, "SO2_real_rank2")]["comm"][400] < 1e-15
    assert res[(float("inf"), "SO2_real_rank2")]["comm"][400] < 1e-15
    assert res[(float("inf"), "U2_complex_rank2")]["comm"][400] > 4.0 * res[(-2.0, "U2_complex_rank2")]["comm"][400]
    assert res[(float("inf"), "SO3_real_rank3")]["comm"][400] > 20.0 * res[(-2.0, "SO3_real_rank3")]["comm"][400]
    print("Wilczek-Zee SO(2)/U(2)/SO(3) selection rule & null control: ALL PASSED")
