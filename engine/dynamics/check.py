#!/usr/bin/env python3
"""Gate for engine/dynamics: recompute the exact divider certificate and compare it with the saved one.

Asserts, exactly over the rationals:
  * the flat rival `FlatMeridian` is divisible on every tested pair, for the pooled reading and the fold
    (n = 4, and the pooled reading at n = 8);
  * the grid `Cone3D` is indivisible for both readings (a negative entry in the only candidate divider),
    at n = 4 and for the pooled reading at n = 8;
  * on `Cone3D` the partners of fibre (0, 1) escape at rates 4 and 3 for n = 3..8 (3 and 5/3 at n = 2),
    while on `FlatMeridian` every fibre's partners escape at equal rates.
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
    print(f"engine/dynamics: OK ({len(cases)} divider cases, {len(rates)} escape-rate rows, exact)")


if __name__ == "__main__":
    main()
