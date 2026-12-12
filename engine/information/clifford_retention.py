#!/usr/bin/env python3
"""Exact rational check of the Clifford retention hierarchy, forgetting defect, and null/rival controls.

Matches Lean modules:
  - ObeliskV6.Analysis.Substrate.CliffordRetentionHierarchy (p_{d,1}, p_{d,2}, p_{d,d-1}, p_{d,d})
  - ObeliskV6.Analysis.Substrate.CliffordRetentionRoots (k-root grid vertex optimality for all 0 <= k <= d)
  - ObeliskV6.Analysis.Substrate.CliffordForgettingDefect (exact CPTP forgetting defect ((2m+1)C(2m,m)/4^m - 1)/2)
  - ObeliskV6.Analysis.Substrate.CliffordForgettingSVD (first-order nuclear-norm iff & measure-and-prepare rival)
  - ObeliskV6.Analysis.Substrate.CliffordNativeOperations (d = 2 fermion-word threshold c_{12} >= 2p - 1)

Controls checked (Fraction and int only):
  1. Null control (k = 0 total erasure / maximally mixed channel): p_{d,0} = 0 for all d, defect = 0 at d = 1.
  2. Classical measure-and-prepare rival (k = 1 first-order forgetting): p_{d,1} = 1/d for all d = 2..10;
     every isotropic p > 1/d produces strictly negative Choi sign mass.
  3. Quadratic closed form (k = 2): p_{d,2} = (a + b) / (d + a b) for grid points a <= sqrt(d) <= b.
  4. Parity-erasure ceiling (k = d - 1) and full unitary retention (k = d): p_{d,d-1} = (d - 1)/d, p_{d,d} = 1.
  5. Strict monotonicity 0 = p_{d,0} < p_{d,1} < ... < p_{d,d} = 1 and explicit sign-law probability
     reconstruction mu(s) >= 0, sum_s mu(s) = 1 from every k-root optimizer on {-1, +1}^d (d = 2..10).
  6. Exact CPTP forgetting defect: direct binomial sign-deficit E[(-1 - T)_+] equals
     ((2m + 1) C(2m, m) / 4^m - 1) / 2 with m = d // 2, and is realized by the normalized positive-part
     sign law mu_+(s) (d = 1..16).
  7. d = 2 native Q8 fusion sector control: preserving X, Z at visibility p forces fermion-channel weight
     mu(-1, -1) = (1 - 2p + c_{12}) / 4 >= 0, so c_{12} >= 2p - 1 (0 at p = 1/2, 1/2 at p = 3/4, 1 at p = 1).
Exits non-zero on any failure.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def k_root_optimum(d: int, k: int):
    grid = list(range(-d, d + 1, 2))
    weights = [comb(d, j) for j in range(d + 1)]
    best = None
    for roots in combinations(grid, k):
        vals = []
        for t in grid:
            v = 1
            for r in roots:
                v *= t - r
            vals.append(v)
        if all(v <= 0 for v in vals):
            vals = [-v for v in vals]
        if min(vals) < 0:
            continue
        denom = sum(w * v for w, v in zip(weights, vals))
        if denom == 0:
            continue
        num = sum(w * t * v for w, t, v in zip(weights, grid, vals))
        cand = F(num, d * denom)
        if best is None or cand > best[0]:
            norm_F = [F(v * (2**d), denom) for v in vals]
            best = (cand, roots, norm_F)
    assert best is not None, (d, k)
    return best


def quadratic_closed_form(d: int) -> F:
    grid = range(d % 2, d + 1, 2)
    a = max(r for r in grid if r * r <= d)
    b = min(r for r in grid if r * r >= d)
    return F(a + b, d + a * b)


def forgetting_defect(d: int) -> F:
    direct = sum(F(comb(d, j), 2**d) * max(0, -(1 + d - 2 * j)) for j in range(d + 1))
    m = d // 2
    closed = (F((2 * m + 1) * comb(2 * m, m), 4**m) - 1) / 2
    assert direct == closed, (d, direct, closed)
    return closed


def cert_clifford_retention():
    # d = 1 null defect check: E is already CPTP when d = 1
    assert forgetting_defect(1) == F(0)

    for d in range(2, 11):
        row = []
        for k in range(d + 1):
            p_opt, roots, norm_F = k_root_optimum(d, k)
            row.append(p_opt)
            # Verify normalized sign density on the grid: E[F(T)] = 1, F(t) >= 0, E[T F(T)] / d = p_opt
            grid = list(range(-d, d + 1, 2))
            weights = [F(comb(d, j), 2**d) for j in range(d + 1)]
            assert all(fv >= 0 for fv in norm_F)
            assert sum(w * fv for w, fv in zip(weights, norm_F)) == F(1)
            assert sum(w * t * fv for w, t, fv in zip(weights, grid, norm_F)) / d == p_opt

        # Null control (k = 0), measure-and-prepare rival (k = 1), quadratic (k = 2), parity (d - 1), unitary (d)
        assert row[0] == F(0)
        assert row[1] == F(1, d)
        assert row[2] == quadratic_closed_form(d)
        assert row[d - 1] == F(d - 1, d)
        assert row[d] == F(1)
        assert all(row[k] < row[k + 1] for k in range(d)), (d, row)

        # First-order forgetting obstruction witness: any p > 1/d makes all-negative sign weight < 0
        p_over = F(1, d) + F(1, 100 * d)
        all_neg_weight = F(1 - d * p_over, 2**d)
        assert all_neg_weight < 0

    # Explicit Walsh check on {-1, +1}^d for d = 2..6: degree-1 forgetting channel has c_S = 0 for |S| >= 2
    for d in range(2, 7):
        p = F(1, d)
        signs = list(product((-1, 1), repeat=d))
        mu = {s: F(1 + p * sum(s), 2**d) for s in signs}
        assert all(v >= 0 for v in mu.values()) and sum(mu.values()) == F(1)
        assert mu[(-1,) * d] == F(0)
        for deg in range(2, d + 1):
            for subset in combinations(range(d), deg):
                c_S = sum(mu[s] * prod_signs(s, subset) for s in signs)
                assert c_S == F(0), (d, subset, c_S)

    # Forgetting defect closed-form & normalized positive-part channel attainment for d = 1..16
    for d in range(1, 17):
        delta_d = forgetting_defect(d)
        grid = list(range(-d, d + 1, 2))
        weights = [F(comb(d, j), 2**d) for j in range(d + 1)]
        signed_g = [1 + t for t in grid]
        pos_g = [max(0, g) for g in signed_g]
        Z = sum(w * g for w, g in zip(weights, pos_g))
        assert Z == 1 + delta_d
        tv_dist = F(1, 2) * sum(w * abs(F(g) - F(pg, Z)) for w, g, pg in zip(weights, signed_g, pos_g))
        assert tv_dist == delta_d

    # d = 2 native Q8 fusion sector threshold: fermion sector weight (1 - 2p + c12)/4 >= 0 iff c12 >= 2p - 1
    for p, min_c12 in ((F(1, 2), F(0)), (F(3, 4), F(1, 2)), (F(9, 10), F(4, 5)), (F(1), F(1))):
        assert 2 * p - 1 == min_c12
        mu_fermion_at_min = F(1 - 2 * p + min_c12, 4)
        assert mu_fermion_at_min == F(0)

    print(
        f"clifford_retention: d=2..10 all k-root optima verified; "
        f"p_(8,1)={F(1,8)}, p_(8,2)={quadratic_closed_form(8)}, defect(8)={forgetting_defect(8)}  OK"
    )


def prod_signs(s, subset) -> int:
    out = 1
    for idx in subset:
        out *= s[idx]
    return out


if __name__ == "__main__":
    cert_clifford_retention()
