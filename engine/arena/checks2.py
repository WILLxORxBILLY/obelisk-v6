"""Four follow-up checks. Read-only on obelisk-v5/arena. Exact entries, ranks modulo two primes."""
import sys
from fractions import Fraction as F
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
import hosts as H, evaluate as E
from observe import blind, in_blind

# (a) the radial chain of the ring hosts is the Legendre recurrence
print("(a) Radial ring chain vs Legendre recurrence  (2k+1) x P_k = (k+1) P_{k+1} + k P_{k-1}")
for n in (4, 8, 16):
    r, rh = H.rings(n); ok = True
    for k in range(n):
        up = rh[k] / r[k] if k + 1 < n else None; dn = rh[k - 1] / r[k] if k else F(0)
        if up is not None: ok &= (up == F(2 * (k + 1), 2 * k + 1))
        ok &= (dn == F(2 * k, 2 * k + 1))
    # so on densities f:  (K f)(k) = 2[ ((k+1) f(k+1) + k f(k-1)) / (2k+1) - f(k) ];  f(k) = P_k(x) gives 2(x-1) P_k(x)
    x = F(3, 7); P = [F(1), x]
    for k in range(1, n): P.append((F(2 * k + 1) * x * P[k] - k * P[k - 1]) / (k + 1))
    eig = all(2 * ((k + 1) * P[k + 1] + k * (P[k - 1] if k else 0)) / (2 * k + 1) - 2 * P[k] == 2 * (x - 1) * P[k] for k in range(n - 1))
    print(f"   n={n}: rates out of ring k are 2(k+1)/(2k+1) up, 2k/(2k+1) down: {ok};  P_k(3/7) is an eigenfunction away from the wall with rate 2(x-1): {eig}")

# (b) other sensors
def sensors(h):
    N, n = len(h.sites), h.n
    a = [[F(0)] * N for _ in range(n)]; b = [[F(0)] * N for _ in range(n)]
    for i, s in enumerate(h.sites): a[h.x[s]][i] += 1; b[h.y[s]][i] += 1
    pooled = E.fine_pooled(h); m = n // 4
    coarse = [[sum(pooled[k][i] for k in range(c * m, (c + 1) * m)) for i in range(N)] for c in range(4)]
    ext = [[pooled[k][i] if (len(h.sites[i]) == 2 or h.sites[i][0] == "E") else F(0) for i in range(N)] for k in range(n)]
    return {"pooled, fine": pooled, "pooled, 4 bins": coarse, "depth totals only": a, "radius totals only": b, "both totals, separately": a + b, "pooled, exterior only": ext}
print("\n(b) Dimension left undetermined by each reading followed over time  (sites in brackets)")
for n in (4, 8):
    for mk in (H.FlatMeridian, H.Cone3D, H.MatchedCylinder):
        h = mk(n)
        for g in ((F(0), F(1)) if h.has_partner else (F(0),)):
            L = E.generator(h, g); out = []
            for name, R in sensors(h).items():
                ranks, W = blind(L, R); out.append(f"{name}: {len(h.sites) - ranks[-1]}")
            print(f"   {h.name:15s} n={n} g={g} [{len(h.sites)}]  " + ";  ".join(out))

# (f) which ingredient opens the reading: the volumes, the conductances, or either?
def mixed(n, vol_ring, cond_ring):
    r, rh = H.rings(n); h = H.Host("mixed", n, "", True)
    wv = (lambda k: r[k]) if vol_ring else (lambda k: F(1)); 
    for i in range(n):
        for j in range(n):
            if i > j: h.add(("E", i, j), wv(i), i, j)
            if i < j: h.add(("I", i, j), wv(i), i, j)
    for k in range(n):
        h.add(("E", k, k), wv(k) / 2, k, k); h.add(("I", k, k), wv(k) / 2, k, k)
    side = lambda i, j: "I" if i < j else "E"
    for i in range(n):
        for j in range(n):
            if i + 1 < n:
                a = side(i, j) if i != j else "E"; h.link((a, i, j), (a, i + 1, j), rh[i] if cond_ring else 1)
            if j + 1 < n:
                a = side(i, j) if i != j else "I"; h.link((a, i, j), (a, i, j + 1), r[i] if cond_ring else 1)
    for s in h.sites: h.partner[s] = ("I" if s[0] == "E" else "E", s[2], s[1])
    return h
print("\n(f) Two-sided host with ring or flat volumes and ring or flat conductances, g = 0: dimension left undetermined (pooled, fine)")
for n in (4, 8):
    for vr in (False, True):
        for cr in (False, True):
            h = mixed(n, vr, cr); ranks, W = blind(E.generator(h, F(0)), E.fine_pooled(h))
            print(f"   n={n}  volumes {'ring' if vr else 'flat'}, conductances {'ring' if cr else 'flat'}: {len(h.sites) - ranks[-1]} of {len(h.sites)}")

# (c) larger sizes for the cone
print("\n(c) Cone3D, pooled fine reading, larger sizes")
for n in (12, 16):
    for mk in (H.Cone3D, H.Cone3DExactArea, H.FlatMeridian):
        h = mk(n)
        for g in (F(0), F(1)):
            ranks, W = blind(E.generator(h, g), E.fine_pooled(h))
            print(f"   {h.name:16s} n={n} g={g}: undetermined {len(h.sites) - ranks[-1]} of {len(h.sites)}; steps {len(ranks)}; growth per step {sorted(set(b - a for a, b in zip(ranks, ranks[1:])))}", flush=True)
