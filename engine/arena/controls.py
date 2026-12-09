"""Which ingredient does which job?

One sealed sheet: triangle i >= j (i radius bin, j depth bin), half-weight
diagonal, site volume u(i) v(j), radial link uh(i) v(j), vertical link u(i) vh(j).
So radius obeys the chain of u, depth the chain of v.
Standard library only; exact rational entries, ranks modulo two primes.
"""
from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import evaluate as E
import hosts as H
from observe import blind


def sheet(n, u, uh, v, vh, seal=True):
    h = H.Host("sheet", n, "", False)
    for i in range(n):
        for j in range(n):
            if i > j or (not seal and i != j):
                h.add((i, j), u[i] * v[j], i, j)
        h.add((i, i), u[i] * v[i] * (F(1, 2) if seal else 1), i, i)
    for (i, j) in list(h.sites):
        if (i + 1, j) in h.vol:
            h.link((i, j), (i + 1, j), uh[i] * v[j])
        if (i, j + 1) in h.vol:
            h.link((i, j), (i, j + 1), u[i] * vh[j])
    return h


def laws(n):
    r, rh = H.rings(n)
    one, oneh = [F(1)] * n, [F(1)] * (n - 1)
    sq, sqh = [x * x for x in r], [x * x for x in rh]
    return {"flat": (one, oneh), "ring": (r, rh), "r^2": (sq, sqh), "2 x flat": (one, [F(2)] * (n - 1))}


if __name__ == "__main__":
    print("radius law / depth law      n   sealed triangle: undetermined of sites     open rectangle: undetermined of sites")
    for n in (4, 8, 12):
        L_ = laws(n)
        for a, b in (("flat", "flat"), ("ring", "ring"), ("r^2", "r^2"), ("ring", "flat"),
                     ("flat", "ring"), ("2 x flat", "flat"), ("r^2", "ring")):
            out = []
            for seal in (True, False):
                h = sheet(n, *L_[a], *L_[b], seal=seal)
                ranks, _ = blind(E.generator(h, F(0)), E.fine_pooled(h))
                out.append(f"{len(h.sites) - ranks[-1]:4d} of {len(h.sites):4d}")
            print(f"{a:>9s} / {b:<9s}        {n:3d}        {out[0]}                           {out[1]}")
        print()

    print("Two fields with exchange: does the exterior field's pooled reading alone determine both fields?  (Cone3D)")
    for n in (4, 8, 12):
        h = H.Cone3D(n)
        P = E.fine_pooled(h)
        ext = [[P[k][i] if h.sites[i][0] == "E" else F(0) for i in range(len(h.sites))] for k in range(n)]
        for g in (F(0), F(1, 100), F(1), F(5)):
            ranks, _ = blind(E.generator(h, g), ext)
            print(f"   n={n:2d} g={str(g):>5s}: undetermined {len(h.sites) - ranks[-1]} of {len(h.sites)}")
