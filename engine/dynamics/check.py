#!/usr/bin/env python3
"""Gate for engine/dynamics: recompute the exact divider certificate and compare it with the saved one.

Asserts, exactly over the rationals:
  * the flat rival `FlatMeridian` is divisible on every tested pair, for the pooled reading and the fold
    (n = 4, and the pooled reading at n = 8);
  * the grid `Cone3D` is indivisible for both readings (a negative entry in the only candidate divider),
    at n = 4 and for the pooled reading at n = 8;
  * on `Cone3D` the partners of fibre (0, 1) escape at rates 4 and 3 for n = 3..8 (3 and 5/3 at n = 2),
    while on `FlatMeridian` every fibre's partners escape at equal rates;
  * the character transforms of Fibonacci, Ising, Rep(S3) and Rep(D4) cast indivisible shadows
    (`fusion_shadow.py`; Fibonacci's only divider back is [[1 - phi, phi], [phi, 1 - phi]]);
  * the flow of A_c = [[0, 1], [c, 0]] has a divisible shadow for c >= 0 and an indivisible one for
    c < 0 (`flow_shadow.py`), with the zero element as null control;
  * the parity process of n = 2..6 agents keeps one bit of predictive state (none at lam = 0, the
    null control), and every proper coalition's next value is uniform and independent of the next
    parity, while the whole's is not (`parity.py`);
  * a closed loop of anticommuting port readings applies a quarter-turn to an internal qubit with
    chance 1/8, two such loops satisfy the braid relation, and discarding the record dephases instead,
    with the constant-projector loop as null control (`port_loops.py`);
  * the transport between cells sharing a port has determinant 1, stars are flat, a triangle's
    holonomy squares to -I (a quarter turn), a square's trace is -(x + 1/x) with x a cross-ratio,
    the harmonic square is flat, and the constant loop is the identity (`cell_holonomy.py`).
"""
import json
import sys
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import divider as D  # noqa: E402


def verdict(cases, host, n, reading):
    c = next(c for c in cases if (c["host"], c["n"], c["reading"]) == (host, n, reading))
    return all(p["divider_stochastic"] for p in c["pairs"])


def main():
    cert = D.certificate()
    saved = json.loads(D.CERT.read_text())
    assert cert == saved, "engine/dynamics: recomputed divider certificate differs from certs/divider.json"
    cases = cert["cases"]
    for reading in ("pooled", "fold"):
        assert verdict(cases, "FlatMeridian", 4, reading), f"flat {reading} should be divisible"
        assert not verdict(cases, "Cone3D", 4, reading), f"grid {reading} should be indivisible"
    assert verdict(cases, "FlatMeridian", 8, "pooled") and not verdict(cases, "Cone3D", 8, "pooled")
    rates = {(r["host"], r["n"]): r for r in cert["escape_rates"]}
    for n in (3, 4, 5, 6, 8):
        assert rates[("Cone3D", n)]["fibre01"] == ["4", "3"]
    assert rates[("Cone3D", 2)]["fibre01"] == ["3", "5/3"]
    for n in (4, 8):
        r = rates[("FlatMeridian", n)]
        assert r["equal_fibres"] == r["fibres"]
    import fusion_shadow as FS
    fs = {r["ring"]: r for r in FS.certificate()}
    for r in fs.values():
        assert r["characters"] and r["stochastic"] and r["orthogonal"], r["ring"]
        assert r["verdict"].startswith("indivisible"), r["ring"]
    assert fs["Fibonacci"]["divider"] == [["1/2 + -1/2*sqrt5", "1/2 + 1/2*sqrt5"],
                                          ["1/2 + 1/2*sqrt5", "1/2 + -1/2*sqrt5"]]
    assert all(fs[k]["singular"] for k in ("Ising", "Rep(S3)", "Rep(D4)"))
    import flow_shadow as FL
    fl = FL.certificate()
    assert fl == json.loads((HERE / "certs" / "flow_shadow.json").read_text()), "flow_shadow certificate differs"
    for c, r in fl["line"].items():
        assert (r["indivisible_pairs"] == 0) == (F(c) >= 0), f"flow shadow on A_c, c = {c}"
    assert fl["null"]["indivisible_pairs"] == 0 and fl["conjugated"]["-1"]["indivisible_pairs"] > 0
    import reading_shadow as RS
    rs = RS.certificate()
    assert rs == json.loads((HERE / "certs" / "reading_shadow.json").read_text()), "reading_shadow differs"
    for r in rs:
        assert r["divisible"] == (F(r["FF"]) <= 0), r
        if not r["divisible"]:
            assert F(r["first_fail_q2"]) > F(r["collapse_q2"]), r
        if r["part"] == "exterior" and r["chi"] is not None:
            assert (F(r["chi"]) > 0) == (F(r["FF"]) > 0), r
    import unitary_shadow as US
    us = US.certificate()
    assert us == json.loads((HERE / "certs" / "unitary_shadow.json").read_text()), "unitary_shadow differs"
    for r in us:
        assert r["divisible"] == (F(r["w"]) ** 2 == 1), r
    import shared_port_shadow as SP
    sp = SP.certificate()
    assert sp == json.loads((HERE / "certs" / "shared_port_shadow.json").read_text()), "shared_port differs"
    assert all(r["divisible"] == r["x_nondecreasing"] for r in sp)
    assert any(r["divisible"] for r in sp) and any(not r["divisible"] for r in sp)
    import memory as MEM
    mem = MEM.certificate()
    assert mem == json.loads((HERE / "certs" / "memory.json").read_text()), "memory certificate differs"
    assert mem["triangle_at_2_3"] and mem["grid_triangles_above"] == 0
    for r in mem["quarter_turn"]:
        assert r["four_state_stochastic"] and r["eigenvalue_ir"]
        assert r["three_states_possible"] == (F(r["r"]) ** 2 <= F(1, 3))
    for r in mem["three_state_turn"]:
        assert r["stochastic"] and r["carries_turn"] and F(r["trace"]) == 1
        assert F(r["trace_sq"]) == 1 - 2 * F(r["r"]) ** 2 >= F(1, 3)
    for r in mem["wide_turn"]:
        ok = r["stochastic"] and r["carries_turn"] and r["in_square"]
        assert ok == (F(r["r"]) ** 2 * 3 <= 1), r
    import consolidation as CO
    co = CO.certificate()
    assert co == json.loads(CO.CERT.read_text()), "consolidation certificate differs"
    assert (co["pair_rails"], co["pair_twist"], co["pair_braid"]) == (9, 9, 13) and co["holonomy"]
    assert [co["twists_any_pair"][str(n)] for n in range(2, 8)] == [9, 56, 233, 972, 3981, 16144]
    assert all(co["identity_null"][str(n)] == (n + 1) ** 2 for n in range(2, 8))
    import parity as PA
    pa = PA.certificate()
    assert pa == json.loads(PA.CERT.read_text()), "parity certificate differs"
    for r in pa["cases"]:
        assert r["stochastic"] and r["parity_chain"] and r["proper_coalitions_independent"]
        assert r["predictive_classes"] == (1 if F(r["lam"]) == 0 else 2)
        assert not r["whole_independent"]
    import port_loops as PL
    pl = PL.certificate()
    assert pl == json.loads(PL.CERT.read_text()), "port_loops certificate differs"
    for k in ("anticommute_pairwise", "Kz_is_half_sqrt8_Rz", "Kx_is_half_sqrt8_Rx", "chance_one_eighth",
              "commutator_iY", "braid_relation", "branches_complete", "null_constant_projector_identity"):
        assert pl[k], k
    deph = pl["dephasing"]
    assert deph["X"] == deph["Y"] == {"I": "0", "X": "0", "Y": "0", "Z": "0"} and deph["Z"]["Z"] == "1"
    import cell_holonomy as CH
    ch = CH.certificate()
    assert ch == json.loads(CH.CERT.read_text()), "cell_holonomy certificate differs"
    for fam in ch.values():
        assert fam["transports_det_one"] and all(fam["star_flat"].values())
        assert fam["triangle_H_sq_minus_I"] and fam["triangle_trace_zero"] and fam["triangle_sends_a_to_line_b"]
        assert fam["square_not_flat"] and not fam["square_is_quarter_turn"]
        assert fam["square_trace_is_minus_x_plus_inverse"] and fam["harmonic_square_minus_I"]
        assert fam["null_constant_loop_identity"]
    print(f"engine/dynamics: OK ({len(cases)} divider cases, {len(rates)} escape-rate rows, exact)")


if __name__ == "__main__":
    main()
    import importlib.util
    _spec = importlib.util.spec_from_file_location("memory_check", HERE.parent / "memory" / "check.py")
    _mem = importlib.util.module_from_spec(_spec)
    _spec.loader.exec_module(_mem)
    _mem.main()
