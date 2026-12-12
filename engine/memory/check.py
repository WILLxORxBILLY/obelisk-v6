#!/usr/bin/env python3
"""Gate for engine/memory: the boundary-memory results, exact, standard library only.

1. Replays the vendored BM-009 and BM-010 packages (`bm009/`, `bm010/`) with site packages off and
   asserts their recorded outcomes: every pinned file hash, the 230 (BM-009) and 228 (BM-010)
   rational dual certificates, the 60 parameter slabs and 59 joins, two image orientations.
2. Checks independently, with `Fraction`:
   * the objective, as `ObeliskV6.Analysis.Memory.BoundaryMemory.err` defines it: the uniform model
     with zero readout has error `λ · max(1, a, b) / 2` (null control: `0` at `λ = 0`);
   * response scaling (`dist_scale`): for rational models, scaling the readout by `2λ` multiplies the
     error by exactly `2λ`;
   * the exterior comparison of BM-010's design gap: `ε*_lo − B > (1/50000) max{(a*_hi − c_lo)²,
     (1 − a*_lo)²}` with `c_lo ≤ 1/√3`, and the rival `ε_balanced < ε*` (the balanced design is
     not the optimum);
   * the four rational certificates of `TriangleDiamond` (BM-001's threshold `2/3`): each expands,
     as an exact polynomial, to `λ (2/3 − λ)`; null control: none of them equals `λ (3/4 − λ)`.
"""
import json
import subprocess
import sys
from fractions import Fraction as F
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent


def replay(pkg):
    """Run the package's own replay; it prints its record as JSON."""
    res = subprocess.run([sys.executable, "-I", "-S", "-B", str(HERE / pkg / "checks" / "replay_all.py")],
                         cwd=str(HERE / pkg), check=True, capture_output=True, text=True, timeout=300)
    return json.loads(res.stdout)


# ---- the objective, exactly as in Lean ----
U = [(1, 0), (-1, 0), (0, 1), (0, -1)]


def Ltarget(a, b):
    return [[[1, 0], [0, 1]], [[a, 0], [0, -a]], [[0, b], [b, 0]]]


def err(a, b, l, P, Uq, Vq, Q):
    I3 = [[1 if j == k else 0 for k in range(3)] for j in range(3)]
    gates = [I3, Uq, Vq]
    L = Ltarget(a, b)
    worst = F(0)
    for i, g, c in product(range(4), range(3), range(2)):
        pred = (1 + sum(P[i][j] * gates[g][j][k] * Q[k][c] for j in range(3) for k in range(3))) / F(2)
        tgt = (1 + l * sum(U[i][k] * L[g][k][c] for k in range(2))) / F(2)
        worst = max(worst, abs(pred - tgt))
    return worst


def objective_checks():
    third = F(1, 3)
    Pu = [[third] * 3 for _ in range(4)]
    Tu = [[third] * 3 for _ in range(3)]
    Q0 = [[F(0)] * 2 for _ in range(3)]
    for a, b, l in [(F(3, 4), F(2, 3), F(1, 2)), (F(1), F(1, 5), F(1, 3)), (F(1, 2), F(9, 10), F(0))]:
        assert err(a, b, l, Pu, Tu, Tu, Q0) == l * max(1, a, b) / 2
    # scaling: a fixed rational model
    P = [[F(1, 2), F(1, 4), F(1, 4)], [F(0), F(1, 2), F(1, 2)], [F(1, 3), F(1, 3), F(1, 3)],
         [F(1, 5), F(3, 5), F(1, 5)]]
    Ug = [[F(1, 2), F(1, 2), F(0)], [F(0), F(1, 3), F(2, 3)], [F(1, 4), F(0), F(3, 4)]]
    Vg = [[F(0), F(1), F(0)], [F(1, 2), F(0), F(1, 2)], [F(1, 3), F(1, 3), F(1, 3)]]
    Q = [[F(1), F(-1, 2)], [F(-1, 3), F(1)], [F(1, 2), F(0)]]
    a, b = F(19, 25), F(19, 25)
    base = err(a, b, F(1, 2), P, Ug, Vg, Q)
    for l in [F(0), F(1, 7), F(1, 3), F(1, 2)]:
        Qs = [[2 * l * q for q in row] for row in Q]
        assert err(a, b, l, P, Ug, Vg, Qs) == 2 * l * base
    return True


def design_checks(pkg):
    cert = json.loads((HERE / pkg / "inputs" / "bm7-local-certificate.json").read_text())
    cases = {c["name"]: c for c in cert["cases"]}

    def iv(c, k):
        d = 10 ** c[k]["denominator_power"]
        return F(int(c[k]["lo_numerator"]), d), F(int(c[k]["hi_numerator"]), d)

    r_lo, r_hi = iv(cases["stationary_design"], "r_interval")
    a_lo, a_hi = iv(cases["stationary_design"], "a_interval")
    rb_lo, rb_hi = iv(cases["balanced"], "r_interval")
    eps_lo, eps_hi = r_lo / 4, r_hi / 4
    B = F(1165775747724296819970738526948388924237, 240000000000000000000000000000000000000000)
    # c = 1/sqrt 3: a rational lower bound by bisection with exact squares
    lo, hi = F(0), F(1)
    for _ in range(200):
        m = (lo + hi) / 2
        if m * m * 3 <= 1:
            lo = m
        else:
            hi = m
    c_lo = lo
    assert 3 * c_lo * c_lo <= 1 < 3 * hi * hi
    margin = eps_lo - B - max((a_hi - c_lo) ** 2, (1 - a_lo) ** 2) / 50000
    assert margin > 0
    assert rb_hi / 4 < eps_lo, "rival: the balanced distance should be below the optimum"
    assert B < rb_lo / 4
    return {"eps_star_lo": str(eps_lo), "margin_positive": True, "balanced_below_optimum": True,
            "margin_float": float(margin)}


# ---- exact polynomials, for the triangle certificates ----
VARS = ["a1", "b1", "a2", "b2", "a3", "b3", "l"]


def var(n):
    e = [0] * 7
    e[VARS.index(n)] = 1
    return {tuple(e): F(1)}


def const(c):
    return {(0,) * 7: F(c)}


def add(p, q, s=1):
    r = dict(p)
    for m, c in q.items():
        r[m] = r.get(m, 0) + s * c
        if r[m] == 0:
            del r[m]
    return r


def mul(p, q):
    r = {}
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            m = tuple(x + y for x, y in zip(m1, m2))
            r[m] = r.get(m, 0) + c1 * c2
            if r[m] == 0:
                del r[m]
    return r


def lin(*terms):
    p = {}
    for c, n in terms:
        p = add(p, mul(const(c), var(n) if n else const(1)))
    return p


def det_area(u, w, d):
    # det(u − d, w − d)
    ux, uy = add(u[0], d[0], -1), add(u[1], d[1], -1)
    wx, wy = add(w[0], d[0], -1), add(w[1], d[1], -1)
    return add(mul(ux, wy), mul(uy, wx), -1)


def triangle_checks():
    certs = json.loads((HERE / "certs" / "triangle_certificates.json").read_text())
    a1, b1, a2, b2, a3, b3, l = (var(n) for n in VARS)
    zero = {}
    g = {"p1a1": lin((1, None), (1, "a1")), "p1b1": lin((1, None), (1, "b1")),
         "m1a2": lin((1, None), (-1, "a2")), "p1a2": lin((1, None), (1, "a2")),
         "m1b2": lin((1, None), (-1, "b2")), "p1b2": lin((1, None), (1, "b2")),
         "m1a3": lin((1, None), (-1, "a3")), "p1a3": lin((1, None), (1, "a3")),
         "m1b3": lin((1, None), (-1, "b3")), "p1b3": lin((1, None), (1, "b3")),
         "ga1": lin((-1, "l"), (-1, "a1")), "gb1": lin((-1, "l"), (-1, "b1")), "hl": l,
         "h2l": lin((2, "l"), (-1, None)),
         "xa2": lin((1, "a2"), (-1, "l")), "yb3": lin((1, "b3"), (-1, "l")),
         "xa3": lin((1, "a3"), (-1, "l")), "yb2": lin((1, "b2"), (-1, "l"))}
    V = {"1": (a1, b1), "2": (a2, b2), "3": (a3, b3)}
    D = {"px": (l, zero), "mx": (mul(const(-1), l), zero), "py": (zero, l), "my": (zero, mul(const(-1), l))}
    for dn, d in D.items():
        for t, (i, j) in {"T1": ("2", "3"), "T2": ("3", "1"), "T3": ("1", "2")}.items():
            g[t + dn] = det_area(V[i], V[j], d)
    target = mul(l, lin((F(2, 3), None), (-1, "l")))
    null = mul(l, lin((F(3, 4), None), (-1, "l")))
    sizes = {}
    for case, cert in certs.items():
        s = {}
        for names, c in cert:
            assert F(c) > 0
            term = const(F(c))
            for n in names:
                term = mul(term, g[n])
            s = add(s, term)
        assert s == target, case
        assert s != null, case
        sizes[case] = len(cert)
    return sizes


def four_state_hadamard_checks():
    sys.path.insert(0, str(HERE))
    from four_state_hadamard import run as run_fsh
    stored = json.loads((HERE / "certs" / "four_state_hadamard.json").read_text())
    fresh = json.loads(json.dumps(run_fsh(), sort_keys=True))
    assert fresh == stored
    assert fresh["four_state"]["closure_entries"] == 56
    assert fresh["four_state"]["four_state_realized"] is True
    assert fresh["four_state"]["off_cone_three_state_possible"] is False
    for m in ("2", "4", "8", "12"):
        assert fresh["hadamard_rounding"]["orders"][m]["rounded_is_hadamard"] is True
    assert fresh["hadamard_rounding"]["sub_threshold_rival"]["rounded_is_hadamard"] is False
    assert fresh["hadamard_rounding"]["null_control_lambda_zero"]["rounded_is_hadamard"] is False
    return fresh


def four_state_sixty_checks():
    sys.path.insert(0, str(HERE))
    from four_state_sixty import run as run_fss
    stored = json.loads((HERE / "certs" / "four_state_sixty.json").read_text())
    fresh = json.loads(json.dumps(run_fss(), sort_keys=True))
    assert fresh == stored
    assert fresh["rotated_triangle_cutoff"]["attained"] is True
    assert fresh["rotated_triangle_cutoff"]["fails_at_four_state_cutoff_3a2_2"] is True
    assert fresh["rotated_square_cutoff"]["attained"] is True
    assert fresh["rotated_square_cutoff"]["short_word_probabilities"] == 56
    assert fresh["singular_operational_bridge"]["globally_intertwining_before_replacement"] is False
    assert fresh["singular_operational_bridge"]["globally_intertwining_after_replacement"] is True
    assert fresh["singular_operational_bridge"]["simplex_section_vertices"] == 4
    assert fresh["controls"]["null_control_a_zero_passes"] is True
    assert fresh["controls"]["above_cutoff_3a2_9_4_stochastic"] is False
    assert fresh["hadamard_six_state"]["all_10_endpoints_prepared"] is True
    assert fresh["hadamard_six_state"]["off_diagonal_dot_equals_neg_c0"] is True
    return fresh


def main():
    r9 = replay("bm009")
    assert r9["status"].startswith("PASS")
    r10 = replay("bm010")
    assert r10["status"].startswith("PASS")
    assert r10["rational_dual_certificates"] == 228 and r10["parameter_slabs"] == 60
    assert r10["verified_branch_joins"] == 59 and r10["image_orientations"] == 2
    assert objective_checks()
    d = design_checks("bm010")
    t = triangle_checks()
    fsh = four_state_hadamard_checks()
    fss = four_state_sixty_checks()
    print(f"engine/memory: OK (BM-009 and BM-010 replayed; objective, scaling, design-gap margin "
          f"{d['margin_float']:.3e}, balanced rival; triangle certificates {t}; "
          f"four-state closure {fsh['four_state']['closure_entries']}, 60-deg cutoff "
          f"3a^2<={fss['rotated_square_cutoff']['threshold_3a2']} & Hadamard m=2,4,8,12 + 6-state)")


if __name__ == "__main__":
    main()
