#!/usr/bin/env python3
"""Exact divisibility certificates for readings of the arena heat law (Barandes's sense).

Everything is `fractions.Fraction`; no float enters a result.

The law. `L` is the arena transport generator (`engine/arena/evaluate.py: generator`, g = 0):
mass-conserving rates between sites. In place of `e^{tL}` (whose entries are not rational) the
process uses the rational step `P = I + hL`, a stochastic table whenever `h <= hmax` (checked).
Kind of map: `P^k` is a semigroup of stochastic tables on the sites (time-homogeneous Markov),
so the site process is divisible.

The readings, each with a lift `J` (a stochastic table from readings to sites, `R J = I`):
  * pooled: `R = fine_pooled` (each site counts half to its depth bin, half to its radius bin);
    `J` puts a bin's mass on its diagonal sites in proportion to volume.
  * fold: `R` forgets which field a site is in (sites -> unordered pairs {i, j});
    `J` splits a pair's mass between its partner sites in proportion to volume.
The read process is `G(k) = R P^k J`, a stochastic table on readings with `G(0) = I`.

Divisible means: for every s < t some stochastic table `X` has `G(t) = X G(s)`. When `G(s)` is
invertible the only candidate is `X = G(t) G(s)^{-1}`; one negative entry of it is an exact
certificate that the read process is indivisible. Columns of `X` always sum to one (checked).

Run: `python3 engine/dynamics/divider.py` prints the table; `--write` also writes
`engine/dynamics/certs/divider.json`; `check.py` recomputes and compares.
"""
from fractions import Fraction as F
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "arena"))
import evaluate as E  # noqa: E402
import hosts as H  # noqa: E402

CERT = HERE / "certs" / "divider.json"


def mm(A, B):
    Bt = list(zip(*B))
    return [[sum(a * b for a, b in zip(r, c) if a and b) for c in Bt] for r in A]


def inverse(A):
    """Exact Gauss–Jordan inverse; raises if singular."""
    n = len(A)
    M = [list(r) + [F(int(i == j)) for j in range(n)] for i, r in enumerate(A)]
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            raise ZeroDivisionError("singular")
        M[c], M[p] = M[p], M[c]
        pv = M[c][c]
        M[c] = [x / pv for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [r[n:] for r in M]


def is_stochastic(A):
    cols = list(zip(*A))
    return all(x >= 0 for r in A for x in r) and all(sum(c) == 1 for c in cols)


def hmax(L):
    return min(-1 / L[a][a] for a in range(len(L)) if L[a][a] != 0)


def step_table(L, h):
    N = len(L)
    return [[F(int(a == b)) + h * L[a][b] for b in range(N)] for a in range(N)]


def pooled_reading(host):
    n = host.n
    R = E.fine_pooled(host)
    ix = {s: a for a, s in enumerate(host.sites)}
    J = [[F(0)] * n for _ in host.sites]
    for k in range(n):
        diag = [s for s in host.sites if host.x[s] == k and host.y[s] == k]
        tv = sum(host.vol[s] for s in diag)
        for s in diag:
            J[ix[s]][k] = host.vol[s] / tv
    return R, J, [str(k) for k in range(n)]


def fold_reading(host):
    def pair(s):
        return (min(host.x[s], host.y[s]), max(host.x[s], host.y[s]))
    pairs = sorted({pair(s) for s in host.sites})
    pi = {p: a for a, p in enumerate(pairs)}
    R = [[F(0)] * len(host.sites) for _ in pairs]
    for a, s in enumerate(host.sites):
        R[pi[pair(s)]][a] = F(1)
    tot = {p: F(0) for p in pairs}
    for s in host.sites:
        tot[pair(s)] += host.vol[s]
    J = [[F(0)] * len(pairs) for _ in host.sites]
    for a, s in enumerate(host.sites):
        J[a][pi[pair(s)]] = host.vol[s] / tot[pair(s)]
    return R, J, [f"{i}{j}" for i, j in pairs]


READINGS = {"pooled": pooled_reading, "fold": fold_reading}
HOSTS = {"FlatMeridian": H.FlatMeridian, "Cone3D": H.Cone3D, "Cone3DExactArea": H.Cone3DExactArea,
         "MatchedCylinder": H.MatchedCylinder,
         "OrderedTableHalfDiagonal": H.OrderedTableHalfDiagonal, "WeightedTable": H.WeightedTable}


def read_process(host, reading, h, times):
    """G(k) = R P^k J for k in `times` (sorted), all exact."""
    L = E.generator(host, F(0))
    assert h <= hmax(L), "the step is not a stochastic table"
    P = step_table(L, h)
    assert is_stochastic(P)
    R, J, labels = READINGS[reading](host)
    assert is_stochastic(R) and is_stochastic(J) and mm(R, J) == [[F(int(i == j)) for j in range(len(J[0]))]
                                                                  for i in range(len(J[0]))]
    G, cur, k = {}, J, 0
    for t in sorted(times):
        while k < t:
            cur = mm(P, cur)
            k += 1
        G[t] = mm(R, cur)
    return G, labels


def divider(G, s, t):
    X = mm(G[t], inverse(G[s]))
    assert all(sum(c) == 1 for c in zip(*X)), "divider columns must sum to one"
    return X


def case(host_name, n, reading, h, pairs):
    """For each (s, t-s) pair: the exact smallest entry of the divider and where it sits."""
    host = HOSTS[host_name](n)
    times = sorted({s for s, d in pairs} | {s + d for s, d in pairs})
    G, labels = read_process(host, reading, h, times)
    out = []
    for s, d in pairs:
        assert is_stochastic(G[s]) and is_stochastic(G[s + d])
        X = divider(G, s, s + d)
        m, i, j = min((X[i][j], i, j) for i in range(len(X)) for j in range(len(X)))
        out.append({"s": s, "t": s + d, "min_entry": str(m), "at": [labels[i], labels[j]],
                    "divider_stochastic": m >= 0})
    return {"host": host_name, "n": n, "reading": reading, "h": str(h), "pairs": out}


def escape_rates(host_name, n):
    """Escape rate -L[s][s] at the two partner sites of fibre (0, 1), and how many fibres agree."""
    host = HOSTS[host_name](n)
    L = E.generator(host, F(0))
    ix = {s: a for a, s in enumerate(host.sites)}
    rate = lambda s: -L[ix[s]][ix[s]]
    fibres = [(s, host.partner[s]) for s in host.sites if s[0] == "E" and s[1] != s[2]]
    equal = sum(rate(a) == rate(b) for a, b in fibres)
    return {"host": host_name, "n": n, "fibre01": [str(rate(("I", 0, 1))), str(rate(("E", 1, 0)))],
            "equal_fibres": equal, "fibres": len(fibres)}


H4 = F(1, 8)
PAIRS4 = [(1, 1), (2, 2), (4, 4), (8, 8), (8, 2), (4, 1)]
H8 = F(1, 32)
PAIRS8 = [(4, 4), (16, 16), (32, 4), (32, 32)]


def certificate():
    cases = []
    for reading in ("pooled", "fold"):
        for name in HOSTS:
            cases.append(case(name, 4, reading, H4, PAIRS4))
    for name in ("FlatMeridian", "Cone3D"):
        cases.append(case(name, 8, "pooled", H8, PAIRS8))
    rates = [escape_rates("Cone3D", n) for n in (2, 3, 4, 5, 6, 8)]
    rates += [escape_rates("FlatMeridian", n) for n in (4, 8)]
    return {"cases": cases, "escape_rates": rates}


def show(cert):
    for c in cert["cases"]:
        worst = min(c["pairs"], key=lambda p: F(p["min_entry"]))
        verdict = "divisible on every pair" if all(p["divider_stochastic"] for p in c["pairs"]) \
            else f"INDIVISIBLE: divider entry {worst['min_entry']} (~{float(F(worst['min_entry'])):+.4g}) " \
                 f"at s={worst['s']}, t={worst['t']}, entry {worst['at']}"
        print(f"{c['reading']:6s} {c['host']:25s} n={c['n']} h={c['h']:5s} {verdict}")
    for r in cert["escape_rates"]:
        print(f"escape rates {r['host']:13s} n={r['n']}: fibre (0,1) I={r['fibre01'][0]}, "
              f"E={r['fibre01'][1]}; equal at {r['equal_fibres']} of {r['fibres']} fibres")


if __name__ == "__main__":
    cert = certificate()
    show(cert)
    if "--write" in sys.argv:
        CERT.parent.mkdir(exist_ok=True)
        CERT.write_text(json.dumps(cert, indent=1) + "\n")
        print(f"wrote {CERT.relative_to(HERE.parent.parent)}")
