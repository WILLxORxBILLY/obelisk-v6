"""Does the pooled gap between the two pairings survive refinement, and does the limit depend on the
diagonal convention?  Read-only on obelisk-v5/arena.  float64, sparse; physical time 1 = (n/4)^2 generator units.
Gap = total variation of the four-bin pooled reading of (prep I - prep II), as in arena/evaluate.run."""
import sys
from fractions import Fraction as F
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
import hosts as H, evaluate as E
import numpy as np, scipy.sparse as sp
from scipy.sparse.linalg import expm_multiply

def gap(mk, n, t=1.0):
    h = mk(n); ix = {s: a for a, s in enumerate(h.sites)}; N = len(ix)
    V = np.array([float(h.vol[s]) for s in h.sites])
    r, c, v = [], [], []
    for (a, b), w in h.links.items():
        i, j, w = ix[a], ix[b], float(w)
        r += [i, j]; c += [j, i]; v += [w, w]
    C = sp.csr_matrix((v, (r, c)), shape=(N, N)); col = np.asarray(C.sum(0)).ravel()
    L = (C - sp.diags(col)) @ sp.diags(1.0 / V)
    d = np.array([float(a - b) for a, b in zip(E.prepare(h, E.PREP_I), E.prepare(h, E.PREP_II))])
    m = n // 4; Q = np.zeros((4, N))
    for a, s in enumerate(h.sites): Q[h.y[s] // m, a] += 0.5; Q[h.x[s] // m, a] += 0.5
    out = Q @ expm_multiply(L.tocsc() * (t * (n / 4) ** 2), d)
    return 0.5 * np.abs(out).sum(), out

if __name__ == "__main__":
    sizes = [int(a) for a in sys.argv[1:]] or [4, 8, 16, 32, 64]
    hosts = [H.Cone3D, H.Cone3DExactArea, H.WeightedTable, H.OrderedTable, H.OrderedTableHalfDiagonal, H.FlatMeridian, H.MatchedCylinder]
    print("pooled gap between the two pairings at physical time 1 (g = 0)")
    print("n     " + "  ".join(f"{m.__name__:>24s}" for m in hosts))
    for n in sizes:
        print(f"{n:<5d} " + "  ".join(f"{gap(m, n)[0]:24.10f}" for m in hosts), flush=True)
