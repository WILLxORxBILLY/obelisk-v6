"""Mode-by-mode visibility of the pooled reading (the spectral form of 'nothing is hidden').
A mode phi of the generator is invisible exactly when R phi = 0.  visibility = sum|R phi| / sum|phi|  in [0,1].
If the slow modes keep a visibility bounded away from 0 as n grows, the continuum reading is not blind to them.
One sealed sheet (the exterior), g = 0.  float64.  Read-only on obelisk-v5/arena."""
import sys
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
import hosts as H, evaluate as E
import numpy as np

def exterior(mk, n):
    h = mk(n)
    keep = [s for s in h.sites if (len(s) == 2 or s[0] == "E")]
    ix = {s: a for a, s in enumerate(keep)}; N = len(keep)
    V = np.array([float(h.vol[s]) for s in keep]); C = np.zeros((N, N))
    for (a, b), w in h.links.items():
        if a in ix and b in ix: C[ix[a], ix[b]] += float(w); C[ix[b], ix[a]] += float(w)
    Lsym = (C - np.diag(C.sum(0))) / np.sqrt(np.outer(V, V)) * (n / 4) ** 2
    R = np.zeros((n, N))
    for s, a in ix.items(): R[h.y[s], a] += 0.5; R[h.x[s], a] += 0.5
    return Lsym, V, R

def vis(mk, n, K):
    Lsym, V, R = exterior(mk, n); ev, U = np.linalg.eigh(Lsym); o = np.argsort(-ev)[1:K + 1]
    phi = U[:, o] * np.sqrt(V)[:, None]
    return -ev[o], np.abs(R @ phi).sum(0) / np.abs(phi).sum(0)

if __name__ == "__main__":
    K = 12
    for mk in (H.Cone3D, H.Cone3DExactArea, H.OrderedTable, H.OrderedTableHalfDiagonal):
        print(f"\n{mk.__name__}: visibility of the {K} slowest non-constant modes (decay rate in brackets at the largest n)")
        rows = {}
        for n in (8, 16, 32, 64):
            ev, v = vis(mk, n, K); rows[n] = v; last = ev
        print("  mode  rate     " + "  ".join(f"n={n:<6d}" for n in rows))
        for k in range(K):
            print(f"  {k+1:3d}  {last[k]:7.2f}   " + "  ".join(f"{rows[n][k]:8.5f}" for n in rows))
        allmin = {n: vis(mk, n, n * (n + 1) // 2 - 1)[1].min() for n in (8, 16, 32)}
        print("  least visible mode over the whole spectrum: " + ", ".join(f"n={n}: {m:.2e}" for n, m in allmin.items()))
