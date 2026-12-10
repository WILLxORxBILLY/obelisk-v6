#!/usr/bin/env python3
"""Exact certificate for the parity process of `Readings.Dynamics.ParityProcess`, for n = 2..6 agents.

n agents hold signs; a shared port hands agent a the sign s_a with law (1 + lam * prod s)/2^n, and
each agent multiplies its own sign by its own input. The step is
K(i, j) = (1 + lam * par(i) * par(j)) / 2^n. For each n and each lam in LAMS, over Fractions:
  * K is stochastic;
  * the parity is lumpable, with the chain keeping the parity with chance (1 + lam)/2;
  * the number of distinct next laws (columns of K) is 2 for lam != 0 and 1 for lam = 0 (null control);
  * for every proper nonempty coalition A and every present state j, the next value of A and the
    next parity are independent, the value of A uniform: P(y_A = c, par = b | j) = 2^-|A| P(b | j).
The whole coalition (A = all agents) is the rival: its next value fixes the parity, so the
factorisation fails there at every lam.
"""
import json
from fractions import Fraction as F
from pathlib import Path

CERT = Path(__file__).resolve().parent / "certs" / "parity.json"
LAMS = [F(0), F(1, 2), F(-1, 3), F(1)]


def par(j, n):
    return -1 if bin(j & ((1 << n) - 1)).count("1") % 2 else 1


def step(n, lam):
    N = 1 << n
    return [[(1 + lam * par(i, n) * par(j, n)) / F(N) for j in range(N)] for i in range(N)]


def factorises(n, lam, mask):
    N = 1 << n
    K = step(n, lam)
    k = bin(mask).count("1")
    for j in range(N):
        pb = {b: sum(K[i][j] for i in range(N) if par(i, n) == b) for b in (1, -1)}
        for c in range(N):
            if c & ~mask:
                continue
            for b in (1, -1):
                joint = sum(K[i][j] for i in range(N) if (i & mask) == c and par(i, n) == b)
                if joint != pb[b] / F(2 ** k):
                    return False
    return True


def case(n, lam):
    N = 1 << n
    K = step(n, lam)
    stochastic = all(K[i][j] >= 0 for i in range(N) for j in range(N)) and all(
        sum(K[i][j] for i in range(N)) == 1 for j in range(N))
    chain_ok = all(
        sum(K[i][j] for i in range(N) if par(i, n) == par(j, n)) == (1 + lam) / 2 for j in range(N))
    classes = len({tuple(K[i][j] for i in range(N)) for j in range(N)})
    proper = [m for m in range(1, N - 1)]
    return {
        "n": n,
        "lam": str(lam),
        "stochastic": stochastic,
        "parity_chain": chain_ok,
        "predictive_classes": classes,
        "proper_coalitions_independent": all(factorises(n, lam, m) for m in proper),
        "whole_independent": factorises(n, lam, N - 1),
    }


def certificate():
    return {"cases": [case(n, lam) for n in range(2, 7) for lam in LAMS]}


if __name__ == "__main__":
    c = certificate()
    CERT.write_text(json.dumps(c, indent=1) + "\n")
    print(json.dumps(c, indent=1))
