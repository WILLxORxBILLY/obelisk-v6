"""More alignment checks on the arena hosts (read-only on arena/). float64 time evolution, exact starts."""
import sys, math
from fractions import Fraction as F
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
import hosts as H, evaluate as E
import numpy as np
from scipy.linalg import expm

def setup(mk, n, g):
    h = mk(n); L = np.array([[float(x) for x in r] for r in E.generator(h, g)])
    V = np.array([float(h.vol[s]) for s in h.sites]); pi = V/V.sum()
    R = np.array([[float(x) for x in r] for r in E.fine_pooled(h)])
    uI = np.array([float(x) for x in E.prepare(h, E.PREP_I)]); uII = np.array([float(x) for x in E.prepare(h, E.PREP_II)])
    return h, L, pi, R, uI, uII

def D(u, pi): 
    m = u > 1e-300; return float(np.sum(u[m]*np.log(u[m]/pi[m])))
def MI(h, u, bins=4):
    m = h.n//bins; T = np.zeros((bins,bins))
    for a,s in enumerate(h.sites): T[h.x[s]//m, h.y[s]//m] += u[a]
    r = T.sum(1, keepdims=True); c = T.sum(0, keepdims=True); mk = T > 1e-300
    return float(np.sum(T[mk]*np.log(T[mk]/(r@c)[mk])))

print("A. Do entropy readings tell the two pairings apart?  (pooled gap = total variation of R(u_I - u_II))")
print("host          g    t   | pooled gap  | D(u_I||eq)-D(u_II||eq) | I_I(depth:radius)-I_II | I_I, I_II (nats)")
for mk in (H.FlatMeridian, H.Cone3D):
    for g in (F(0), F(1)):
        h, L, pi, R, uI, uII = setup(mk, 4, g)
        # with the interior empty and sealed, compare against the equilibrium of the exterior sheet alone
        if g == 0:
            ext = np.array([s[0]=="E" for s in h.sites]); pi = np.where(ext, pi, 0); pi = pi/pi.sum()
        for t in (0.0, 0.25, 1.0, 4.0):
            P = expm(t*L); a, b = P@uI, P@uII
            print(f"{mk.__name__:13s} {str(g):>2s} {t:5.2f} | {0.5*np.abs(R@(a-b)).sum():.3e}   | {D(a,pi)-D(b,pi):+.6e}          | {MI(h,a)-MI(h,b):+.6e}          | {MI(h,a):.5f} {MI(h,b):.5f}")

print()
print("B. Is the pooled reading a process that can be cut at an intermediate step?")
print("   Lift J: pooled bin k -> the two diagonal halves at k, in proportion to volume (so R J = identity).")
print("   G(t) = R exp(tL) J.  Cut test: G(t) G(s)^-1 should have no negative entry and G(t) = G(t-s) G(s) should hold.")
for mk in (H.FlatMeridian, H.Cone3D):
    for g in (F(0), F(1)):
        h, L, pi, R, uI, uII = setup(mk, 4, g); n = h.n; ix = {s:a for a,s in enumerate(h.sites)}
        J = np.zeros((len(h.sites), n))
        for k in range(n):
            ve, vi = float(h.vol[("E",k,k)]), float(h.vol[("I",k,k)])
            J[ix[("E",k,k)],k] = ve/(ve+vi); J[ix[("I",k,k)],k] = vi/(ve+vi)
        assert np.allclose(R@J, np.eye(n))
        G = lambda t: R@expm(t*L)@J
        auto = np.linalg.matrix_rank(np.vstack([R, R@L]), tol=1e-10) == np.linalg.matrix_rank(R, tol=1e-10)
        res = []
        for (s,t) in ((0.25,0.5),(0.5,1.0),(1.0,2.0)):
            Gts = G(t)@np.linalg.inv(G(s))
            res.append((Gts.min(), np.abs(G(t)-G(t-s)@G(s)).max()))
        print(f"{mk.__name__:13s} g={str(g):>2s} | reading evolves on its own: {str(auto):5s} | min entry of G(t)G(s)^-1: " + ", ".join(f"{a:+.2e}" for a,_ in res) + " | max |G(t)-G(t-s)G(s)|: " + ", ".join(f"{b:.2e}" for _,b in res))
