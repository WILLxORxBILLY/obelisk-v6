#!/usr/bin/env python3
"""Exact consolidation counts (Lean: `Obelisk.Readings.Dynamics.Consolidation`).

The four distinctions 0 is, 1 neither, 2 is not, 3 both, with marks is = (1, 0), is not = (0, 1),
both = (1, 1), neither = (0, 0). The braiding on a pair is B(x, y) = (2x - y mod 4, x); the full
twist is B^2(x, y) = (2y - x mod 4, 2x - y mod 4). For n distinctions the observed consolidation is
the rail counts (how many carry each mark, (n + 1)^2 values). The minimal exact state count is the
number of classes of the coarsest partition finer than the rail counts that every allowed step
descends to (partition refinement to a fixed point).

  * n = 2: under B^2, 9 (the rail counts themselves); under B, 13.
  * n = 2..7 under the full twist of any pair: 9, 56, 233, 972, 3981, 16144.
  * Null control: the identity step needs only the rail counts, (n + 1)^2.
  * Holonomy: the gauge walk on the triangle's three edge signs keeps the product of the signs, and
    the gauge orbits are exactly the two holonomy classes.
"""
import itertools
from pathlib import Path

CERT = Path(__file__).resolve().parent / "certs" / "consolidation.json"
MARK = {0: (1, 0), 1: (0, 0), 2: (0, 1), 3: (1, 1)}


def rails(t):
    return tuple(sum(MARK[a][r] for a in t) for r in (0, 1))


def coarsest(states, obs, ops):
    cls = {t: obs(t) for t in states}
    while True:
        sig = {t: (cls[t],) + tuple(cls[op(t)] for op in ops) for t in states}
        ids = {}
        new = {t: ids.setdefault(sig[t], len(ids)) for t in states}
        if len(ids) == len(set(cls.values())):
            return len(ids)
        cls = new


def braid(i, j):
    def f(t):
        t = list(t)
        x, y = t[i], t[j]
        t[i], t[j] = (2 * x - y) % 4, x
        return tuple(t)
    return f


def twist(i, j):
    def f(t):
        t = list(t)
        x, y = t[i], t[j]
        t[i], t[j] = (2 * y - x) % 4, (2 * x - y) % 4
        return tuple(t)
    return f


def holonomy_check():
    masks = (5, 3, 6)
    hol = lambda j: bin(j).count("1") % 2
    keeps = all(hol(j ^ m) == hol(j) for j in range(8) for m in masks)
    orbits = all((hol(j) == hol(k)) == (j == k or any(k == j ^ m for m in masks))
                 for j in range(8) for k in range(8))
    return keeps and orbits


def certificate():
    pair = list(itertools.product(range(4), repeat=2))
    out = {
        "pair_twist": coarsest(pair, rails, [twist(0, 1)]),
        "pair_braid": coarsest(pair, rails, [braid(0, 1)]),
        "pair_rails": len({rails(t) for t in pair}),
        "twists_any_pair": {},
        "identity_null": {},
        "holonomy": holonomy_check(),
    }
    for n in range(2, 8):
        st = list(itertools.product(range(4), repeat=n))
        ops = [twist(i, j) for i in range(n) for j in range(i + 1, n)]
        out["twists_any_pair"][str(n)] = coarsest(st, rails, ops)
        out["identity_null"][str(n)] = coarsest(st, rails, [lambda t: t])
    return out


if __name__ == "__main__":
    import json
    c = certificate()
    CERT.write_text(json.dumps(c, indent=1) + "\n")
    print(json.dumps(c, indent=1))
