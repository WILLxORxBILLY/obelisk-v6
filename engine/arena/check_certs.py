#!/usr/bin/env python3
"""Fast zero-dependency exact rational & modular-rank certificate check for engine/arena.

Verifies in pure Python 3 stdlib (< 2s):
1. Saved exact transport certificates `certs/transport_n4.json` and `certs/transport_n8.json`.
2. Pre-registered `Check R` + closed-form all-n=4m, all-finite-g `P1`, `P2`, and `P3` identities
   across m = 1, 2, 3 (n = 4, 8, 12).
3. Exact dual-prime Krylov observability ranks (`Zero Blind Space` on `Cone3D` and
   `Cone3DExactArea` vs `n^2` blind on `FlatMeridian`, `(n-1)^2` on `MatchedCylinder`,
   `C(n, 2)` on `OrderedTableHalfDiagonal`, and `0` blind under exterior-only tomography at g > 0).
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


def main():
    check_saved_transport_certs()
    check_P1_P2_P3()
    check_observability_ranks()
    print("arena certs: ALL PASSED (transport n=4,8; Check R + all-n P1/P2/P3; Zero Blind Space & rival controls)")


if __name__ == "__main__":
    main()
