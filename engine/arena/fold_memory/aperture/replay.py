"""Replay the frozen aperture experiment. --record writes the compact float reference."""
import argparse
from fractions import Fraction as F
import json
import math
from pathlib import Path
import sys

import numpy as np
from scipy.sparse import csr_matrix

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from hosts import HOSTS
from fold_memory.cut import cut_cylinder


SIZES = (16, 32, 64)
REFERENCE = Path(__file__).with_name("returns.json")
EPS = 0.001
ALLOWANCE = 1e-8


def aperture(host, site):
    i, j = sorted((host.x[site], host.y[site]))
    return 4*i < host.n and 4*j >= 3*host.n


def equilibrium(host):
    """Exact projection onto constants separately in every connected component."""
    neighbors = {s: [] for s in host.sites}
    for a, b in host.links:
        neighbors[a].append(b)
        neighbors[b].append(a)
    remaining = set(host.sites)
    share = pulse = F(0)
    while remaining:
        todo = [remaining.pop()]
        volume = pad = F(0)
        while todo:
            s = todo.pop()
            volume += host.vol[s]
            if aperture(host, s):
                pad += host.vol[s]
            for t in neighbors[s]:
                if t in remaining:
                    remaining.remove(t)
                    todo.append(t)
        share += pad**2 / volume
        pulse += pad
    return share / pulse


def forecast_equilibrium(name, n):
    if name in ("Cone3D", "SealedCylinder"):
        ext = F(1, 3) - F(1, 12*n*n)
        return (F(7, 128)**2 / ext + F(1, 128)**2 / (F(1, 2)-ext)) * 16
    if name in ("Cone3DExactArea", "SealedCylinderExactArea"):
        return F(153, 1024)
    if name == "OrderedTable":
        return F(n, 8*(n+1))
    if name == "MonotoneNull":
        return F(1)
    if name in ("FlatMeridian", "MatchedCylinder", "WeightedTable", "OrderedTableHalfDiagonal"):
        return F(1, 8)
    raise ValueError(f"Missing frozen equilibrium for {name}")


def returns(host):
    """Positive Poisson expansion of exp(tL), in temperature coordinates."""
    n = host.n
    ids = {s: k for k, s in enumerate(host.sites)}
    exits = [F(0)] * len(ids)
    rows, cols, rates = [], [], []
    for (a, b), c in host.links.items():
        for s, t in ((a, b), (b, a)):
            rate = n*n*c/host.vol[s]
            rows.append(ids[s])
            cols.append(ids[t])
            rates.append(rate)
            exits[ids[s]] += rate
    if not rates:
        return [1.0] * 8
    rate_bound = 1
    max_exit = max(exits)
    while rate_bound < max_exit:
        rate_bound *= 2
    transition = [float(q/rate_bound) for q in rates]
    for i, q in enumerate(exits):
        rows.append(i)
        cols.append(i)
        transition.append(float(1-q/rate_bound))
    p = csr_matrix((transition, (rows, cols)), shape=(len(ids), len(ids)))
    pieces = max(1, rate_bound // 1024)
    mean = rate_bound / (32*pieces)
    weights = [math.exp(-mean)]
    while True:
        k = len(weights)
        following = weights[-1]*mean/k
        if k > mean and following/(1-mean/(k+1)) < 1e-16:
            break
        weights.append(following)
    u = np.array([float(aperture(host, s)) for s in host.sites])
    measure = u * np.array([float(host.vol[s]) for s in host.sites])
    launch = measure.sum()
    observations = []
    for _ in range(8):
        for _ in range(pieces):
            term = u
            u = weights[0]*term
            for w in weights[1:]:
                term = p @ term
                u += w*term
        observations.append(float((measure @ u)/launch))
    return observations


def row_gaps(runs, rival, j):
    def gap(n, tick):
        r = runs[str(n)]
        return r["Cone3D"]["return"][tick] - r[rival]["return"][tick]

    def above(tick):
        return all(runs[str(n)][s]["return"][tick] - float(F(runs[str(n)][s]["equilibrium"])) >= .01
                   for n in (32, 64) for s in ("Cone3D", rival))

    def resolved(a, b, threshold):
        return a*b > 0 and abs(b) > threshold + abs(a-b) + ALLOWANCE

    a, b = (gap(n, j) for n in (32, 64))
    raw = above(j) and resolved(a, b, 2*EPS)
    if j == 0:
        return raw, False
    ca, cb = a-gap(32, j-1), b-gap(64, j-1)
    return raw, raw and above(j-1) and resolved(ca, cb, 4*EPS)


def conductances(host):
    return {frozenset(edge): value for edge, value in host.links.items()}


def calculate():
    runs = {}
    for n in SIZES:
        hosts = {h.name: h for h in (factory(n) for factory in HOSTS)}
        for exact, cone in ((False, "Cone3D"), (True, "Cone3DExactArea")):
            cut = cut_cylinder(hosts["MatchedCylinder"], exact)
            native = hosts[cone]
            assert cut.x == native.x and cut.y == native.y
            assert cut.vol == native.vol and conductances(cut) == conductances(native)
            hosts[cut.name] = cut
        results = {}
        for name, h in hosts.items():
            share = equilibrium(h)
            assert share == forecast_equilibrium(name, n), (name, n, share)
            results[name] = {"equilibrium": str(share), "return": returns(h)}
        runs[str(n)] = results
    return runs


def decisions(runs):
    out = {}
    for name in ("FlatMeridian", "MatchedCylinder", "SealedCylinder"):
        scores = [row_gaps(runs, name, j) for j in range(8)]
        out[name] = [next((j+1 for j, pair in enumerate(scores) if pair[k]), None)
                     for k in (0, 1)]
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    runs = calculate()
    summary = decisions(runs)
    if args.record:
        REFERENCE.write_text(json.dumps({"meshes": runs, "first_ticks_raw_and_joint": summary},
                                        indent=2, sort_keys=True) + "\n")
    saved = json.loads(REFERENCE.read_text())
    assert summary == saved["first_ticks_raw_and_joint"]
    assert runs.keys() == saved["meshes"].keys()
    for n, hosts in runs.items():
        assert hosts.keys() == saved["meshes"][n].keys()
        for name, row in hosts.items():
            ref = saved["meshes"][n][name]
            assert row["equilibrium"] == ref["equilibrium"]
            np.testing.assert_allclose(row["return"], ref["return"], atol=1e-11, rtol=0)
    print("Eight intermediate reads, ten hosts on each mesh, first ticks", summary)
