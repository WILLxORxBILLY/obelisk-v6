"""The parity relation from a shared port, and its realisation on three cells, exactly.

Checks, for n = 2..6 answers and contrasts rho in {-1, -1/2, 0, 1/3, 1}:
1. Every marginal on fewer than n answers of P_rho(s) = 2^-n (1 + rho prod s) is uniform.
2. The shared port (fair bits u for n-1 agents, port answer e xor par(u), e of mean rho) delivers
   exactly P_rho.
3. The entropy is (n - 1) log 2 + h((1 + rho)/2) (floating point, to 1e-12), and the divergence
   from uniform is log 2 - h((1 + rho)/2).
4. Null control: the law 2^-n (1 + rho s1 s2), carried by a pair, has a non-uniform pair marginal
   for rho != 0 (a lower-order relation is seen by a lower-order marginal; the parity one is not).
5. Three cells: reading X on each cell of psi = (-1, 1, 1, 1, 1, 1, 1, -1) gives P_1; mixing psi and
   psi' = Z1 psi in weights (1 +- rho)/2 gives P_rho.
"""
from fractions import Fraction as F
from itertools import product
from math import log
import json, os, sys

RHOS = [F(-1), F(-1, 2), F(0), F(1, 3), F(1)]


def sgn(b): return -1 if b else 1
def prod_s(s):
    p = 1
    for b in s: p *= sgn(b)
    return p
def law(rho, s): return (1 + rho * prod_s(s)) / F(2 ** len(s))
def h(a): return -sum(x * log(x) for x in (a, 1 - a) if x > 0)


def marginal(P, n, keep):
    M = {}
    for s in product([0, 1], repeat=n):
        k = tuple(s[i] for i in keep)
        M[k] = M.get(k, 0) + P(s)
    return M


def run():
    marg_fail = port_fail = ent_fail = null_seen = null_total = 0
    for n in range(2, 7):
        for rho in RHOS:
            P = lambda s: law(rho, s)
            for drop in range(n):
                keep = [i for i in range(n) if i != drop]
                if any(v != F(1, 2 ** (n - 1)) for v in marginal(P, n, keep).values()):
                    marg_fail += 1
            pe = {0: (1 + rho) / 2, 1: (1 - rho) / 2}
            D = {}
            for u in product([0, 1], repeat=n - 1):
                for e in (0, 1):
                    out = u + ((e + sum(u)) % 2,)
                    D[out] = D.get(out, 0) + F(1, 2 ** (n - 1)) * pe[e]
            if any(D.get(s, 0) != P(s) for s in product([0, 1], repeat=n)):
                port_fail += 1
            H = -sum(float(P(s)) * log(float(P(s))) for s in product([0, 1], repeat=n) if P(s) > 0)
            gap = n * log(2) - H
            a = float((1 + rho) / 2)
            if abs(H - ((n - 1) * log(2) + h(a))) > 1e-12 or abs(gap - (log(2) - h(a))) > 1e-12:
                ent_fail += 1
            if rho != 0:
                null_total += 1
                Q = lambda s: (1 + rho * sgn(s[0]) * sgn(s[1])) / F(2 ** n)
                if any(v != F(1, 4) for v in marginal(Q, n, [0, 1]).values()):
                    null_seen += 1
    psi = [-1, 1, 1, 1, 1, 1, 1, -1]
    psi2 = [-1, 1, 1, 1, -1, -1, -1, 1]
    cells_fail = 0
    for rho in RHOS:
        for s in product([0, 1], repeat=3):
            hs = [sgn(s[0]) ** (i >> 2 & 1) * sgn(s[1]) ** (i >> 1 & 1) * sgn(s[2]) ** (i & 1) for i in range(8)]
            o1 = sum(a * b for a, b in zip(hs, psi)) ** 2
            o2 = sum(a * b for a, b in zip(hs, psi2)) ** 2
            p = (1 + rho) / 2 * F(o1, 64) + (1 - rho) / 2 * F(o2, 64)
            if p != law(rho, s):
                cells_fail += 1
    return {"marginal_failures": marg_fail, "port_failures": port_fail, "entropy_failures": ent_fail,
            "null_pair_law_seen_by_pair_marginal": null_seen, "null_cases": null_total,
            "cells_failures": cells_fail, "sizes": [2, 6], "rhos": [str(r) for r in RHOS]}


if __name__ == "__main__":
    here = os.path.dirname(os.path.abspath(__file__))
    out = run()
    json.dump(out, open(os.path.join(here, "certs", "shared_parity.json"), "w"), indent=2, sort_keys=True)
    print(json.dumps(out, indent=2, sort_keys=True))
