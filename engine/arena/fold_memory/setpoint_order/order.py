"""Verified rational lower bounds on the order of a collocated two-setpoint heat return."""
import argparse
from fractions import Fraction as F
import json
import re
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from hosts import HOSTS
from fold_memory.cut import cut_cylinder

SIZES = (4, 8, 16)
PRIME = 65537
REFERENCE = Path(__file__).with_name("order.json")


def edges(h):
    return {frozenset(e): c for e, c in h.links.items()}


def fixtures(n):
    hosts = {h.name: h for h in (make(n) for make in HOSTS)}
    for integrated, name in ((False, "Cone3D"), (True, "Cone3DExactArea")):
        cut = cut_cylinder(hosts["MatchedCylinder"], integrated)
        cone = hosts[name]
        assert cut.vol == cone.vol and cut.x == cone.x and cut.y == cone.y
        assert edges(cut) == edges(cone)
        hosts[cut.name] = cut
    return hosts.values()


def input_vector(host):
    """Riesz vector for the mean of the two volume-averaged diagonal pad readings."""
    f = dict.fromkeys(host.sites, F(0))
    pads = (3*host.n//8, host.n//2)
    assert pads[0] != pads[1]
    for k in pads:
        sites = [s for s in host.sites if host.x[s] == host.y[s] == k]
        mass = sum(host.vol[s] for s in sites)
        for s in sites:
            f[s] = 1/(2*mass)
    assert sum(host.vol[s]*f[s] for s in host.sites) == 1
    return f


def equilibrium(host, f):
    neighbors = {s: [] for s in host.sites}
    for a, b in host.links:
        neighbors[a].append(b)
        neighbors[b].append(a)
    unseen = set(host.sites)
    signal = F(0)
    while unseen:
        todo = [unseen.pop()]
        heat = mass = F(0)
        while todo:
            s = todo.pop()
            mass += host.vol[s]
            heat += host.vol[s]*f[s]
            for t in neighbors[s]:
                if t in unseen:
                    unseen.remove(t)
                    todo.append(t)
        signal += heat**2/mass
    return signal/sum(host.vol[s]*f[s]**2 for s in host.sites)


def residue(x):
    return x.numerator * pow(x.denominator, -1, PRIME) % PRIME


def certificate(host):
    """Pivot columns of [f,Lf,...] mod p. The same minor is nonzero over Q."""
    f = input_vector(host)
    index = {s: i for i, s in enumerate(host.sites)}
    rows = [[] for _ in host.sites]
    for (a, b), c in host.links.items():
        for s, t in ((a, b), (b, a)):
            rate = host.n**2 * c / host.vol[s]
            rows[index[s]].append((index[t], residue(rate)))
    v = [residue(f[s]) for s in host.sites]
    basis = []
    pivots = []
    minor = 1
    while len(basis) < len(v):
        reduced = v.copy()
        for k, previous in zip(pivots, basis):
            factor = reduced[k]
            if factor:
                reduced = [(a-factor*b) % PRIME for a, b in zip(reduced, previous)]
        k = next((i for i, value in enumerate(reduced) if value), None)
        if k is None:
            break
        minor = minor * reduced[k] % PRIME
        inv = pow(reduced[k], -1, PRIME)
        basis.append([(x*inv) % PRIME for x in reduced])
        pivots.append(k)
        v = [sum(c*(v[j]-v[i]) for j,c in neighbors) % PRIME
             for i, neighbors in enumerate(rows)]
    return {"order_at_least": len(pivots), "pivot_rows": pivots,
            "minor_mod_65537": minor, "equilibrium": str(equilibrium(host, f))}


def write_certificate(path, rows):
    # Keep each pivot list and each pair of interval endpoints on one line.
    formatted = json.dumps(rows, indent=2, sort_keys=True)
    formatted = re.sub(r"\[\s*(\d+(?:,\s*\d+)*)\s*\]",
                       lambda match: "[" + ", ".join(re.findall(r"\d+", match.group(1))) + "]",
                       formatted)
    path.write_text(formatted + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    # The first r columns and listed rows specify a square minor, in elimination order.
    result = {str(n): {h.name: certificate(h) for h in fixtures(n)} for n in SIZES}
    if args.record:
        write_certificate(REFERENCE, result)
    assert json.loads(REFERENCE.read_text()) == result
    for n, hosts in result.items():
        print(n, {h: r["order_at_least"] for h,r in hosts.items()})


if __name__ == "__main__":
    main()
