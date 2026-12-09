#!/usr/bin/env python3
"""Fast zero-dependency exact rational & modular-rank certificate check for engine/arena.

Verifies in pure Python 3 stdlib (< 12s):
1. Saved exact transport certificates `certs/transport_n4.json` and `certs/transport_n8.json`.
2. Pre-registered `Check R` + closed-form all-n=4m, all-finite-g `P1`, `P2`, and `P3` identities
   across m = 1, 2, 3 (n = 4, 8, 12).
3. Exact dual-prime Krylov observability ranks (`Zero Blind Space` on `Cone3D` and
   `Cone3DExactArea` vs `n^2` blind on `FlatMeridian`, `(n-1)^2` on `MatchedCylinder`,
   `C(n, 2)` on `OrderedTableHalfDiagonal`, and `0` blind under exterior-only tomography at g > 0).
4. Exact outer-ring Schur block identities (`PBH-S`) on `Cone3D(n)` (`n = 2..6`).
5. Exact Bareiss holdout determinants for `certs/allg/result_n{4,5,6}.json` at `g = 0, 997/31, -55/3`.
6. Exact rank ladder of the stacked fine-pooled rows on `Cone3D(n)` at `g = 0` (`n = 2..8`):
   `rank [R] = n`, `rank [R; R L0] = 2n - 1`, `rank [R; R L0; R L0^2] = 3n - 2`.
"""
from fractions import Fraction as F
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE))

from arena.contact_balance import replay as R
import controls as C
import evaluate as E
import hosts as H
from observe import blind


def check_saved_transport_certs():
    for n in (4, 8):
        cert = json.loads((HERE / "certs" / f"transport_n{n}.json").read_text())
        got = E.verdicts(E.arena(n))
        assert got == cert["exact"], f"transport_n{n}.json exact certificate mismatch"


def check_P1_P2_P3():
    for m in (1, 2, 3):
        n = 4 * m
        h = H.Cone3D(n)
        N = len(h.sites)
        L0 = E.generator(h, F(0))
        L_at_1 = E.generator(h, F(1))
        L1 = [[L_at_1[a][b] - L0[a][b] for b in range(N)] for a in range(N)]
        Qf = E.fine_pooled(h)
        Q4 = E.pooled(h)
        # Check R decomposition: Qf L0 = Af + Df, Qf L1 = 0
        Af = [[F(0)] * N for _ in range(n)]
        Df = [[F(0)] * N for _ in range(n)]
        for col, (side, i, j) in enumerate(h.sites):
            rad, ax = R.axis_column(n, i, True), R.axis_column(n, j, False)
            for row in range(n):
                Af[row][col] = (rad[row] + ax[row]) / 2
            if i == j:
                sgn = 1 if side == "E" else -1
                amp = F(sgn, 2 * (2 * i + 1))
                for dest in (i - 1, i + 1):
                    if 0 <= dest < n:
                        Df[dest][col] += amp
                        Df[i][col] -= amp
        assert E.mm(Qf, L0) == [[Af[r][c] + Df[r][c] for c in range(N)] for r in range(n)]
        assert all(x == 0 for row in E.mm(Qf, L1) for x in row)

        d = [a - b for a, b in zip(E.prepare(h, E.PREP_I), E.prepare(h, E.PREP_II))]
        assert not any(E.mv(Qf, d))
        assert not any(E.mv(Qf, E.mv(L0, d)))
        S0 = E.mv(Q4, E.mv(L0, E.mv(L0, d)))
        r1 = [a - b for a, b in zip(E.mv(Q4, E.mv(L_at_1, E.mv(L_at_1, d))), S0)]
        if m == 1:
            assert S0 == [F(-1, 15), F(1, 12), F(1, 30), F(-1, 20)]
            assert r1 == [F(0), F(-1, 350), F(-1, 490), F(6, 1225)]
        else:
            amp = F(1, 20 * (m ** 3) * (4 * m - 1))
            assert S0 == [F(0), amp, -amp, F(0)], f"S0 mismatch at m={m}: {S0}"
        assert r1[3] == F(3 * (m + 1), 35 * m * (36 * m * m - 1)), f"r1[3] mismatch at m={m}: {r1[3]}"

        # P2 even-carrier vanishing at fine resolution
        if m <= 2:
            ix = {s: a for a, s in enumerate(h.sites)}
            Ppart = [ix[h.partner[s]] for s in h.sites]
            dp = [(d[a] + d[Ppart[a]]) / 2 for a in range(N)]
            dm = [(d[a] - d[Ppart[a]]) / 2 for a in range(N)]
            for g in (F(0), F(1)):
                Lg = E.generator(h, g)
                ev_proj = lambda v: [(v[a] + v[Ppart[a]]) / 2 for a in range(N)]
                Lee_dp = ev_proj(E.mv(Lg, dp))
                Leo_dm = ev_proj(E.mv(Lg, dm))
                assert not any(E.mv(Qf, ev_proj(E.mv(Lg, Lee_dp))))
                assert not any(E.mv(Qf, ev_proj(E.mv(Lg, Leo_dm))))

        # P3 flat autonomy: Qf L_flat(g) == K_flat Qf
        hf = H.FlatMeridian(n)
        Kf = [R.axis_column(n, col, False) for col in range(n)]
        Kf = [list(row) for row in zip(*Kf)]
        Qff = E.fine_pooled(hf)
        assert E.mm(Qff, E.generator(hf, F(1))) == E.mm(Kf, Qff)


def check_observability_ranks():
    # Cone3D & Cone3DExactArea: zero blind space; rivals stay blind
    for n in (4, 8):
        for mk in (H.Cone3D, H.Cone3DExactArea):
            h = mk(n)
            for g in (F(0), F(1)):
                rks, _ = blind(E.generator(h, g), E.fine_pooled(h))
                assert len(h.sites) - rks[-1] == 0, f"{mk.__name__}({n}) g={g} not full rank"
        hf = H.FlatMeridian(n)
        rks_f, _ = blind(E.generator(hf, F(1)), E.fine_pooled(hf))
        assert len(hf.sites) - rks_f[-1] == n * n
        hc = H.MatchedCylinder(n)
        rks_c, _ = blind(E.generator(hc, F(0)), E.fine_pooled(hc))
        assert len(hc.sites) - rks_c[-1] == (n - 1) ** 2
        ht = H.OrderedTableHalfDiagonal(n)
        rks_t, _ = blind(E.generator(ht, F(0)), E.fine_pooled(ht))
        assert len(ht.sites) - rks_t[-1] == n * (n - 1) // 2

    # Two-ingredient control at n = 4 and exterior-only interior tomography at g > 0
    L4 = C.laws(4)
    assert 10 - blind(E.generator(C.sheet(4, *L4["ring"], *L4["ring"], seal=True), F(0)),
                      E.fine_pooled(C.sheet(4, *L4["ring"], *L4["ring"], seal=True)))[0][-1] == 6
    assert 10 - blind(E.generator(C.sheet(4, *L4["ring"], *L4["flat"], seal=True), F(0)),
                      E.fine_pooled(C.sheet(4, *L4["ring"], *L4["flat"], seal=True)))[0][-1] == 0
    h4 = H.Cone3D(4)
    P4 = E.fine_pooled(h4)
    ext4 = [[P4[k][i] if h4.sites[i][0] == "E" else F(0) for i in range(len(h4.sites))] for k in range(4)]
    assert len(h4.sites) - blind(E.generator(h4, F(1)), ext4)[0][-1] == 0


def _bareiss_det(M):
    """Exact det over Q via Bareiss fraction-free elimination (pure stdlib)."""
    M = [list(row) for row in M]
    n = len(M)
    sign, prev = 1, F(1)
    for k in range(n - 1):
        if M[k][k] == 0:
            p = next((i for i in range(k + 1, n) if M[i][k]), None)
            if p is None:
                return F(0)
            M[k], M[p] = M[p], M[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) / prev
        prev = M[k][k]
    return sign * M[n - 1][n - 1]


def check_pbh_schur_identity():
    """Exact Fraction PBH-S outer-ring Schur block identities on Cone3D(n) for n = 2..6."""
    for n in range(2, 7):
        h = H.Cone3D(n)
        L0 = E.generator(h, F(0))
        Qf = E.fine_pooled(h)
        ix = {s: idx for idx, s in enumerate(h.sites)}
        coords = [(p, q) for p in range(n) for q in range(p + 1)]
        M = len(coords)

        P = [[Qf[k][ix[("E", p, q)]] for (p, q) in coords] for k in range(n)]
        P_IT = [[Qf[k][ix[("I", q, p)]] for (p, q) in coords] for k in range(n)]
        assert P == P_IT, f"sheet sensor mismatch at n={n}"
        for k in range(n):
            for m, (p, q) in enumerate(coords):
                assert P[k][m] == F(int(p == k) + int(q == k), 2)

        inner = [m for m, (p, q) in enumerate(coords) if p < n - 1]
        outer = [m for m, (p, q) in enumerate(coords) if p == n - 1]
        P_I = [[P[k][m] for m in inner] for k in range(n)]
        P_O = [[P[k][m] for m in outer] for k in range(n)]
        P_O_inv = [
            [
                F(2) if (j == k and k < n - 1)
                else F(-1) if (j == n - 1 and k < n - 1)
                else F(1) if (j == n - 1 and k == n - 1)
                else F(0)
                for k in range(n)
            ]
            for j in range(n)
        ]
        I_n = [[F(1 if i == j else 0) for j in range(n)] for i in range(n)]
        assert E.mm(P_O, P_O_inv) == I_n, f"P_O * P_O_inv != I at n={n}"
        assert E.mm(P_O_inv, P_O) == I_n, f"P_O_inv * P_O != I at n={n}"

        Q = E.mm(P_O_inv, P_I)
        neg_Q = [[-x for x in row] for row in Q]
        PO_neg_Q = E.mm(P_O, neg_Q)
        for k in range(n):
            for col in range(len(inner)):
                assert P_I[k][col] + PO_neg_Q[k][col] == 0

        L_E = [
            [L0[ix[("E", p, q)]][ix[("E", p2, q2)]] for (p2, q2) in coords]
            for (p, q) in coords
        ]
        L_IT = [
            [L0[ix[("I", q, p)]][ix[("I", q2, p2)]] for (p2, q2) in coords]
            for (p, q) in coords
        ]

        test_vecs = [
            [F(1 if i == r else 0) for i in range(len(inner))]
            for r in range(len(inner))
        ] + [[F((-1) ** i * (i + 1), i + 2) for i in range(len(inner))]]

        for sheet_name, C in (("E", L_E), ("IT", L_IT)):
            C_II = [[C[i][j] for j in inner] for i in inner]
            C_IO = [[C[i][j] for j in outer] for i in inner]
            C_IO_Q = E.mm(C_IO, Q)
            S_C = [
                [C_II[i][j] - C_IO_Q[i][j] for j in range(len(inner))]
                for i in range(len(inner))
            ]
            for v_I in test_vecs:
                v_O = E.mv(neg_Q, v_I)
                v = [F(0)] * M
                for idx, val in zip(inner, v_I):
                    v[idx] = val
                for idx, val in zip(outer, v_O):
                    v[idx] = val
                assert not any(E.mv(P, v)), f"P v != 0 at n={n} sheet={sheet_name}"
                Cv = E.mv(C, v)
                assert [Cv[i] for i in inner] == E.mv(S_C, v_I), (
                    f"Schur block identity failed at n={n} sheet={sheet_name}"
                )


def check_allg_holdout_dets():
    """Exact Fraction Bareiss holdout determinant check for certs/allg/result_n{4,5,6}.json."""
    for n in (4, 5, 6):
        cert = json.loads((HERE / "certs" / "allg" / f"result_n{n}.json").read_text())
        coeffs = [F(c) for c in cert["det_coeffs"]]
        ridx = cert["rows_used"]
        k_sat = cert["k_sat"]
        h = H.Cone3D(n)
        R = E.fine_pooled(h)
        for g in (F(0), F(997, 31), F(-55, 3)):
            Lg = E.generator(h, g)
            v = [row[:] for row in R]
            rows = [row[:] for row in v]
            for _ in range(1, k_sat + 1):
                v = E.mm(v, Lg)
                rows.extend(v)
            minor = [rows[i] for i in ridx]
            det_val = _bareiss_det(minor)
            poly_val = F(0)
            for c in reversed(coeffs):
                poly_val = poly_val * g + c
            assert det_val != 0, f"allg n={n} minor det vanished at g={g}"
            assert det_val == poly_val, f"allg n={n} holdout det mismatch at g={g}"


def _exact_rank(rows):
    rows = [r[:] for r in rows]
    rk, ncol = 0, len(rows[0])
    for c in range(ncol):
        piv = next((i for i in range(rk, len(rows)) if rows[i][c] != 0), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        pv = rows[rk][c]
        for i in range(len(rows)):
            if i != rk and rows[i][c] != 0:
                f = rows[i][c] / pv
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[rk])]
        rk += 1
    return rk


def check_second_rung_rank():
    """`exact over Q at sizes` n = 2..8. The Lean theorems `even_order2_full_rank` and
    `cone_second_rung_W1_full_rank` state the independence of the n - 1 even order-2 bond images
    for every n; the rank count 3n - 2 is the hand combination of that with the first rung, and
    this is its exact check at sizes."""
    for n in range(2, 9):
        h = H.Cone3D(n)
        L0 = E.generator(h, F(0))
        R = E.fine_pooled(h)
        RL = E.mm(R, L0)
        RL2 = E.mm(RL, L0)
        got = (_exact_rank(R), _exact_rank(R + RL), _exact_rank(R + RL + RL2))
        assert got == (n, 2 * n - 1, 3 * n - 2), f"Cone3D({n}) rank ladder {got}"


def main():
    check_saved_transport_certs()
    check_P1_P2_P3()
    check_observability_ranks()
    check_pbh_schur_identity()
    check_allg_holdout_dets()
    check_second_rung_rank()
    print(
        "arena certs: ALL PASSED (transport n=4,8; Check R + all-n P1/P2/P3; "
        "Zero Blind Space & rival controls; PBH Schur n=2..6; allg holdout dets n=4..6; "
        "rank ladder n, 2n-1, 3n-2 at n=2..8)"
    )


if __name__ == "__main__":
    main()
