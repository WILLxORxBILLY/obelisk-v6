"""Absolute native predictions under full angular interior resolution (same protocol as example_apex_native).

Run from the repo root: .venv/bin/python -m engine.unitary.example_apex_resolved

Same physical preparation, ports, damping (gamma = 0.5), noise (q = 0.05 over the 32 base cells), bounded
internal term (0.3 sum |phi_j><phi_j| over the base cells) and alpha values (-2, +2) as example_apex_native.
Interior: native cells + regular modes r^n {cos, sin}(n theta) P_k(2r^2-1) P_l(2h-1) (n <= M, k + l <= N,
interior-only) + the apex mode. Retained representation: M = 8, N = 12 (the smallest meeting the demonstrated
accuracy); reference: M = 12, N = 14. Reports, for t = 0.1 .. 0.4, the absolute native mean beta = b^T m at the
read port, its projected covariance v, intensity I = |beta|^2 + v, four constitutive-pair coactivities
Re(b_e^T R b_f), and the alpha-contrasts of all of them, with errors across layout, cutoff, rank tolerance and
resolution. Takes about two minutes.
"""
from __future__ import annotations

import math

import numpy as np

from engine.unitary.apex_resolved import ResolvedNativeSystem, observables, resolved_matrices
from engine.unitary.smooth_profiles import smooth_ring

TAU = 2.0 * math.pi
BASE = [(0.92, 0.80, 0.0), (0.80, 0.55, 0.5), (0.60, 0.30, 0.0), (0.40, 0.15, 0.5)]
EXTRA = [(0.96, 0.90, 0.5), (0.88, 0.70, 0.0), (0.70, 0.42, 0.5)]
TIMES = (0.1, 0.2, 0.3, 0.4)
RETAINED = (8, 12)
REFERENCE = (12, 14)


def cells_of(rings):
    out = []
    for a, b, o in rings:
        out += smooth_ring(a, b, 8, offset=o * TAU / 8)
    return out


def _key(c):
    return (c.a, c.b, round(c.theta, 6))


def protocol(rings, M, N, r1=0.45, r0=0.9, rank_tol=1e-12):
    """Returns absolute observables (alpha = -2 and +2) and contrasts as arrays over TIMES:
    columns [Re beta, Im beta, v, I, coact_1..4]."""
    cells = cells_of(rings)
    idx = {_key(c): i for i, c in enumerate(cells)}
    core = [idx[_key(c)] for c in cells_of(BASE)]
    prep, read = idx[(0.92, 0.80, 0.0)], idx[(0.80, 0.55, round(0.5 * TAU / 8, 6))]
    pairs = [(prep, idx[(0.92, 0.80, round(TAU / 8, 6))]), (read, idx[(0.80, 0.55, round(1.5 * TAU / 8, 6))]),
             (prep, read), (read, idx[(0.60, 0.30, 0.0)])]
    mats = resolved_matrices(cells, M, N, r1, r0)
    rows = {}
    diag = {}
    for alpha in (-2.0, 2.0):
        S = ResolvedNativeSystem(mats, alpha, rank_tol)
        states = S.propagate(prep, 0.5, S.operator(core, 0.3), S.operator(core, 0.05), TIMES)
        obs = [observables(S, s, read, pairs) for s in states]
        rows[alpha] = np.array([np.r_[o["beta"].real, o["beta"].imag, o["v"], o["I"], o["coact"]] for o in obs])
        diag[alpha] = {"rank": S.rank, "min_kept": S.min_kept, "C_min": min(o["C_min_eig"] for o in obs),
                       "noncell": obs[-1]["noncell"], "total": obs[-1]["total"],
                       "noncell_fraction": [o["noncell"] / o["total"] for o in obs], "g_retained": S.g_retained}
    return rows[-2.0], rows[2.0], rows[-2.0] - rows[2.0], diag


GROUPS = (("beta", slice(0, 2)), ("v", slice(2, 3)), ("I", slice(3, 4)), ("coact", slice(4, 8)))


def errors(x, y):
    return {name: float(np.max(np.abs(np.asarray(x)[:, sl] - np.asarray(y)[:, sl]))) for name, sl in GROUPS}


def main():
    ret = {}
    for name, rings in (("base32", BASE), ("refined56", BASE + EXTRA)):
        ret[name] = protocol(rings, *RETAINED)
        a, b, c, diag = ret[name]
        print(f"{name} (M, N) = {RETAINED}: rank {diag[-2.0]['rank']}, smallest kept Gram eigenvalue "
              f"{diag[-2.0]['min_kept']:.1e}, min covariance eigenvalue {min(d['C_min'] for d in diag.values()):.1e}, "
              f"non-cell fraction noncell/total over t = 0.1..0.4: alpha=-2 "
              f"{np.round(diag[-2.0]['noncell_fraction'], 3)}, alpha=+2 {np.round(diag[2.0]['noncell_fraction'], 3)}")
        for label, arr in (("alpha=-2", a), ("alpha=+2", b), ("contrast", c)):
            print(f"  {label}: Re beta {np.round(arr[:, 0], 4)}  Im beta {np.round(arr[:, 1], 4)}  v {np.round(arr[:, 2], 4)}"
                  f"  I {np.round(arr[:, 3], 4)}  coact(t=0.4) {np.round(arr[-1, 4:], 4)}")
    checks = {
        "layout (base32 vs refined56)": (ret["base32"], ret["refined56"]),
        "cutoff (0.2, 0.6) vs (0.45, 0.9)": (protocol(BASE, *RETAINED, r1=0.2, r0=0.6), ret["base32"]),
        "rank tolerance: keep all positive vs 1e-12": (protocol(BASE, *RETAINED, rank_tol=1e-300), ret["base32"]),
        "rank tolerance: 1e-14 vs 1e-12": (protocol(BASE, *RETAINED, rank_tol=1e-14), ret["base32"]),
        f"resolution: retained {RETAINED} vs reference {REFERENCE}": (ret["base32"], protocol(BASE, *REFERENCE)),
    }
    print("\nmax abs error over t = 0.1..0.4 (absolute = both alphas; contrast = alpha difference)")
    for label, (x, y) in checks.items():
        ea = {k: max(errors(x[0], y[0])[k], errors(x[1], y[1])[k]) for k, _ in GROUPS}
        ec = errors(x[2], y[2])
        print(f"  {label:44s} absolute " + " ".join(f"{k}={v:.1e}" for k, v in ea.items())
              + " | contrast " + " ".join(f"{k}={v:.1e}" for k, v in ec.items()))


if __name__ == "__main__":
    main()
