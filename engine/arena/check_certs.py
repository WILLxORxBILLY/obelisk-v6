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
7. Detailed balance of the generator against the cell volumes on `Cone3D(n)` (`n = 2..8`).
8. Negative certificates for two refuted proof routes (`OPEN.md`, Track T obstructions 4 and 5):
   outer-layer deletion is not an induction step (`n = 4, 5, 6`); the free radial chain's modes are
   not eigenvectors of `Cone3D(4)` (`g = 0, 1, 4`).
9. Negative certificate for the Bertrand-prime route to the two-sheet condition (S2) (`OPEN.md`,
   Track T obstruction 6), `n = 3, 4, 5`: at every prime `p` in `(n, 2n-1]` the two sheets'
   nonzero spectra share a `p`-adic valuation and share a residue at valuation 0.
10. Gate for the Lean theorem "no blind eigenvector implies no blind vector over time"
    (`ObeliskV6/Analysis/KrylovPBH.lean`): Lean's `L0` and `finePooled`, transcribed, are the
    arena generator and sensor on `Cone3D(n)` and `FlatMeridian(n)` (`n = 2..6`); on `Cone3D`
    hypothesis and conclusion both hold at sizes; on `FlatMeridian` both fail.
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


def _inv(M):
    n = len(M)
    A = [row[:] + [F(int(i == j)) for j in range(n)] for i, row in enumerate(M)]
    for c in range(n):
        p = next(i for i in range(c, n) if A[i][c] != 0)
        A[c], A[p] = A[p], A[c]
        pv = A[c][c]
        A[c] = [x / pv for x in A[c]]
        for i in range(n):
            if i != c and A[i][c] != 0:
                f = A[i][c]
                A[i] = [a - f * b for a, b in zip(A[i], A[c])]
    return [row[n:] for row in A]


def check_detailed_balance():
    """`exact over Q at sizes`: the generator is reversible against the cell volumes,
    L[a][b] vol[b] = L[b][a] vol[a], on Cone3D(n), n = 2..8, at g = 0, 1/4, 1."""
    for n in range(2, 9):
        h = H.Cone3D(n)
        V = [h.vol[s] for s in h.sites]
        assert all(v > 0 for v in V)
        for g in (F(0), F(1, 4), F(1)):
            L = E.generator(h, g)
            N = len(V)
            assert all(L[a][b] * V[b] == L[b][a] * V[a] for a in range(N) for b in range(a)), \
                f"detailed balance fails on Cone3D({n}) at g={g}"


def check_outer_layer_deletion_fails():
    """Negative certificate (`exact over Q at sizes`, n = 4, 5, 6, g = 0): deleting the outer
    layer of Cone3D(n) does not leave Cone3D(n - 1), neither as a principal block nor as a
    Schur complement, and the inner sensor bins still read outer sites."""
    expect = {4: (F(-9, 5), ("I", 0, 2), ("I", 2, 2), F(16, 159)),
              5: (F(-13, 7), ("I", 0, 3), ("I", 2, 3), F(104, 3033)),
              6: (F(-17, 9), ("I", 0, 4), ("I", 2, 4), F(2344, 72945))}
    for n, (small_diag, into, frm, fill) in expect.items():
        h, hs = H.Cone3D(n), H.Cone3D(n - 1)
        L, Ls = E.generator(h, F(0)), E.generator(hs, F(0))
        ix = {s: a for a, s in enumerate(h.sites)}
        inner = [s for s in h.sites if s[1] <= n - 2 and s[2] <= n - 2]
        outer = [s for s in h.sites if s not in inner]
        assert inner == list(hs.sites)
        I, O = [ix[s] for s in inner], [ix[s] for s in outer]
        LII = [[L[a][b] for b in I] for a in I]
        m = len(I)
        # off the diagonal the inner block IS the smaller generator, so no scalar can repair it
        assert all(LII[a][b] == Ls[a][b] for a in range(m) for b in range(m) if a != b)
        a = inner.index(("E", n - 2, 0))
        assert LII[a][a] == F(-3) and Ls[a][a] == small_diag
        # the Schur complement of the outer block adds return paths between non-neighbours
        LIO = [[L[x][y] for y in O] for x in I]
        LOI = [[L[x][y] for y in I] for x in O]
        LOO = [[L[x][y] for y in O] for x in O]
        X = E.mm(E.mm(LIO, _inv(LOO)), LOI)
        i, j = inner.index(into), inner.index(frm)
        assert Ls[i][j] == 0 and LII[i][j] - X[i][j] == fill
        # an inner sensor bin still reads outer sites
        R = E.fine_pooled(h)
        assert R[0][ix[("I", 0, n - 1)]] == F(1, 2) and R[0][ix[("E", n - 1, 0)]] == F(1, 2)


def check_legendre_not_eigenbasis():
    """Negative certificate (exact, n = 4, g = 0, 1, 4; symbolic in the eigenvalue): a
    non-constant mode of the free radial chain, lifted to Cone3D as a density of radius alone,
    is not an eigenvector of the generator. Arithmetic is in Q[lam]/(35 lam^3 + 240 lam^2 +
    480 lam + 256), the minimal polynomial of the nonzero free-chain eigenvalues at n = 4."""
    def red(p):
        p = list(p) + [F(0)] * (5 - len(p))
        for d in (4, 3):
            c = p[d]
            if c != 0:
                p[d] = F(0)
                p[d - 1] -= c * F(240, 35); p[d - 2] -= c * F(480, 35); p[d - 3] -= c * F(256, 35)
        return p[:3]

    def add(a, b): return [x + y for x, y in zip(a, b)]
    def scal(c, a): return [c * x for x in a]

    def mul(a, b):
        r = [F(0)] * 5
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                r[i + j] += x * y
        return red(r)

    zero, lam = [F(0)] * 3, [F(0), F(1), F(0)]
    n = 4
    h = H.Cone3D(n)
    ring = [F(2 * k + 1, 2 * n) for k in range(n)]
    free = [[F(-2), F(2, 3), F(0), F(0)], [F(2), F(-2), F(4, 5), F(0)],
            [F(0), F(4, 3), F(-2), F(6, 7)], [F(0), F(0), F(6, 5), F(-6, 7)]]
    psi = [[F(1), F(0), F(0)], [F(3), F(3, 2), F(0)],
           [F(5), F(15, 2), F(15, 8)], [F(-9), F(-9), F(-15, 8)]]
    for a in range(n):  # psi is an eigenvector of the free chain
        lhs = zero
        for b in range(n):
            lhs = add(lhs, scal(free[a][b], psi[b]))
        assert lhs == mul(lam, psi[a])
    ix = {s: a for a, s in enumerate(h.sites)}
    u = [scal(h.vol[s] / ring[s[1]], psi[s[1]]) for s in h.sites]
    for g in (F(0), F(1), F(4)):
        L = E.generator(h, g)

        def Lu(site):
            out = zero
            for b in range(len(h.sites)):
                if L[ix[site]][b] != 0:
                    out = add(out, scal(L[ix[site]][b], u[b]))
            return out

        assert u[ix[("I", 0, 0)]] == [F(1, 2), F(0), F(0)]      # nonzero at the interior apex half
        assert Lu(("I", 0, 0)) == zero                          # ... and it does not move there
        assert Lu(("E", 0, 0)) == lam                           # while the same radius moves at rate lam
        assert Lu(("I", 0, 1)) == scal(1 + g, lam)              # and one step in depth at (1 + g) lam
    # where the free rates do and do not match: twice the free rate on a diagonal half
    L0 = E.generator(h, F(0))
    assert L0[ix[("E", 2, 1)]][ix[("E", 1, 1)]] == F(8, 3)      # free upward rate from radius 1 is 4/3
    assert L0[ix[("E", 2, 0)]][ix[("E", 1, 0)]] == F(4, 3)      # off the diagonal it matches


def check_s2_bertrand_prime_route_fails():
    """Negative certificate (`exact over Q at sizes`, n = 3, 4, 5, g = 0). f_E = chi(L_E)/x and
    f_I = chi(L_I^T)/x are the two sheets' nonzero characteristic polynomials. At every prime p
    in (n, 2n-1] some p-adic valuation occurs among the roots of both (so Newton-polygon slopes
    do not separate them), and at valuation 0 their residual polynomials have a common factor
    over F_p (so the residues do not either). Characteristic polynomials by Faddeev-LeVerrier
    over Q; `certs/s2/newton_probe.py` reaches the same numbers by a second method and runs
    n = 3..25."""
    sys.path.insert(0, str(HERE / "certs" / "s2"))
    import newton_probe as S2
    expect = {  # n: {p: (valuation: count on f_E, valuation: count on f_I)}
        3: {5: ({-1: 2, 0: 2, 1: 1}, {-1: 1, 0: 4})},
        4: {5: ({-1: 1, F(-1, 2): 2, F(-1, 3): 3, 0: 2, 1: 1}, {-1: 1, F(-1, 2): 2, 0: 6}),
            7: ({-1: 3, 0: 5, 1: 1}, {-1: 1, 0: 8})},
        5: {7: ({-1: 1, F(-1, 2): 2, F(-1, 3): 6, 0: 4, 1: 1}, {-1: 1, F(-1, 2): 2, 0: 11})},
    }
    for n, per_prime in expect.items():
        got = S2.replay_small(n)
        assert sorted(got) == sorted(per_prime) == S2.primes_in(n, 2 * n - 1)
        for p, (vE, vI) in per_prime.items():
            gE, gI, shared, bad = got[p]
            assert gE == vE and gI == vI, f"root valuations changed at n={n}, p={p}"
            assert sum(gE.values()) == sum(gI.values()) == n * (n + 1) // 2 - 1
            assert shared, f"n={n}, p={p}: slopes separate the sheets"
            assert bad == [0], f"n={n}, p={p}: residues at valuation 0 separate the sheets"


def _lean_L0(ring, n):
    """`L0 ring n` and `finePooled n` of core/Obelisk/Readings/ProductChannel.lean, transcribed term
    by term from `colL0`, as matrices on the valid sites: M[x'][x] = colL0 ring n x x'."""
    radUp = lambda i: F(2 * (i + 1), 2 * i + 1) if ring else F(1)
    radDn = lambda i: F(2 * i, 2 * i + 1) if ring else F(1)
    sites = ([("E", i, j) for i in range(n) for j in range(i + 1)]
             + [("I", i, j) for j in range(n) for i in range(j + 1)])
    ix = {x: a for a, x in enumerate(sites)}
    M = [[F(0)] * len(sites) for _ in sites]
    for (sd, i, j) in sites:
        dm = 2 if i == j else 1
        mv = []
        if sd == "E":
            if i + 1 < n:  mv.append((("E", i + 1, j), dm * radUp(i)))
            if j < i:      mv.append((("E", i - 1, j), dm * radDn(i)))
            if j + 1 <= i: mv.append((("E", i, j + 1), F(dm)))
            if 0 < j:      mv.append((("E", i, j - 1), F(dm)))
        else:
            if i + 1 <= j: mv.append((("I", i + 1, j), dm * radUp(i)))
            if 0 < i:      mv.append((("I", i - 1, j), dm * radDn(i)))
            if j + 1 < n:  mv.append((("I", i, j + 1), F(dm)))
            if i < j:      mv.append((("I", i, j - 1), F(dm)))
        for tgt, rate in mv:
            M[ix[tgt]][ix[(sd, i, j)]] += rate
            M[ix[(sd, i, j)]][ix[(sd, i, j)]] -= rate
    R = [[F(0)] * len(sites) for _ in range(n)]
    for a, (sd, i, j) in enumerate(sites):
        R[i][a] += F(1, 2); R[j][a] += F(1, 2)
    return sites, M, R


def _nullspace(rows, ncols):
    """A basis of {x : rows x = 0} over Q, by exact row reduction."""
    A, piv, r = [list(row) for row in rows], [], 0
    for c in range(ncols):
        k = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if k is None:
            continue
        A[r], A[k] = A[k], A[r]
        A[r] = [a / A[r][c] for a in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [a - f * b for a, b in zip(A[i], A[r])]
        piv.append(c); r += 1
    out = []
    for c in range(ncols):
        if c not in piv:
            x = [F(0)] * ncols
            x[c] = F(1)
            for i, pc in enumerate(piv):
                x[pc] = -A[i][c]
            out.append(x)
    return out


def check_pbh_krylov_gate():
    """Gate for `ObeliskV6/Analysis/KrylovPBH.lean` (run before the Lean was written).
    The theorem: if no eigenvector of L0 (over C) is blind to the pooled sensor R, then no
    nonzero vector v has R L0^k v = 0 for every k.
    (a) Lean's operators are the arena's, not their transposes (`exact`, n = 2..6, both hosts).
    (b) Cone3D(n), n = 2..5: ker L0 and ker R meet in 0 (`exact over Q at sizes`), and no vector
        is blind over time (`modular-exact at sizes`, two primes).
    (c) FlatMeridian(n), n = 2, 3, 4, the matched rival: ker R is carried into itself by L0 and
        has dimension n^2 (`exact over Q at sizes`), so it holds blind eigenvectors and every
        vector of it is blind over time; at n = 2 a rational one at eigenvalue -2 is exhibited.
        The hypothesis and the conclusion both fail there, as they must."""
    for ring, mk in ((True, H.Cone3D), (False, H.FlatMeridian)):
        for n in range(2, 7):
            sites, M, R = _lean_L0(ring, n)
            h = mk(n)
            L, P = E.generator(h, F(0)), E.fine_pooled(h)
            hx = {x: a for a, x in enumerate(h.sites)}
            assert sorted(sites) == sorted(h.sites)
            assert all(M[a][b] == L[hx[x]][hx[y]] for a, x in enumerate(sites) for b, y in enumerate(sites)), \
                f"Lean L0 differs from the arena generator on {mk.__name__}({n})"
            assert all(R[k][a] == P[k][hx[x]] for k in range(n) for a, x in enumerate(sites))
    for n in range(2, 6):
        sites, M, R = _lean_L0(True, n)
        N = len(sites)
        assert _nullspace(M + R, N) == [], f"Cone3D({n}): a stationary vector is blind"
        assert N - blind(M, R)[0][-1] == 0, f"Cone3D({n}): a vector is blind over time"
    for n in (2, 3, 4):
        sites, M, R = _lean_L0(False, n)
        N = len(sites)
        ker = _nullspace(R, N)
        assert len(ker) == n * n
        MK = [E.mv(M, x) for x in ker]
        assert all(v == 0 for x in MK for v in E.mv(R, x)), f"FlatMeridian({n}): L0 moves ker R out of ker R"
        assert N - blind(M, R)[0][-1] == n * n
    sites, M, R = _lean_L0(False, 2)
    shifted = [[M[a][b] + (2 if a == b else 0) for b in range(6)] for a in range(6)]
    assert len(_nullspace(shifted + R, 6)) >= 1, "FlatMeridian(2): no blind eigenvector at -2"


def main():
    check_saved_transport_certs()
    check_P1_P2_P3()
    check_observability_ranks()
    check_pbh_schur_identity()
    check_allg_holdout_dets()
    check_second_rung_rank()
    check_detailed_balance()
    check_outer_layer_deletion_fails()
    check_legendre_not_eigenbasis()
    check_s2_bertrand_prime_route_fails()
    check_pbh_krylov_gate()
    print(
        "arena certs: ALL PASSED (transport n=4,8; Check R + all-n P1/P2/P3; "
        "Zero Blind Space & rival controls; PBH Schur n=2..6; allg holdout dets n=4..6; "
        "rank ladder n, 2n-1, 3n-2 at n=2..8; detailed balance n=2..8; "
        "negative certs: outer-layer deletion n=4..6, Legendre lift n=4, "
        "Bertrand-prime route to (S2) n=3..5; "
        "PBH-to-Krylov gate: Lean L0 = arena generator n=2..6, Cone3D holds n=2..5, FlatMeridian fails n=2..4)"
    )


if __name__ == "__main__":
    main()
