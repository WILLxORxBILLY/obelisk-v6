"""Alignment checks between the seam study and the arena hosts. Read-only on arena/. Exact Fractions where possible."""
import sys, math
from fractions import Fraction as F
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
import hosts as H, evaluate as E

def info(h, g=F(0)):
    L = E.generator(h, g); N = len(h.sites); ix = {s:a for a,s in enumerate(h.sites)}
    V = [h.vol[s] for s in h.sites]
    # 1. detailed balance w.r.t. volumes: L[a][b] V[b] == L[b][a] V[a]
    db = all(L[a][b]*V[b] == L[b][a]*V[a] for a in range(N) for b in range(N))
    stat = not any(E.mv(L, V))                      # amounts proportional to volume are stationary
    # 2. partner swap S: does it preserve the stationary amounts? does L commute with S?
    P = [ix[h.partner[s]] for s in h.sites]
    SV = [V[P[a]] for a in range(N)]
    comm = all(L[P[a]][P[b]] == L[a][b] for a in range(N) for b in range(N))
    tot = sum(V); pi = [float(v/tot) for v in V]; spi = [float(v/tot) for v in SV]
    jeff = sum((p-q)*math.log(p/q) for p,q in zip(pi,spi))
    return db, stat, comm, SV == V, jeff

print("host            n  g | detailed balance | vol stationary | [L,S]=0 | S vol = vol | Jeffreys(pi, S pi)")
for mk in (H.FlatMeridian, H.Cone3D, H.Cone3DExactArea):
    for n in (4, 8):
        for g in (F(0), F(1)):
            db, stat, comm, sv, j = info(mk(n), g)
            print(f"{mk.__name__:16s}{n:2d} {str(g):>2s} | {str(db):16s} | {str(stat):14s} | {str(comm):7s} | {str(sv):11s} | {j:.6f}")

# 3. the two preparations as a table (depth bin, radius bin), four bins
print()
for mk in (H.FlatMeridian, H.Cone3D):
    for n in (4, 8):
        h = mk(n); m = n//4; V=[h.vol[s] for s in h.sites]; tot=sum(V)
        out=[]
        for cells in (E.PREP_I, E.PREP_II):
            u = E.prepare(h, cells); T=[[F(0)]*4 for _ in range(4)]
            for a,s in enumerate(h.sites): T[h.x[s]//m][h.y[s]//m] += u[a]
            row=[sum(r) for r in T]; col=[sum(T[i][j] for i in range(4)) for j in range(4)]
            mi=sum(float(T[i][j])*math.log(float(T[i][j])/float(row[i]*col[j])) for i in range(4) for j in range(4) if T[i][j])
            D=sum(float(x)*math.log(float(x)/float(v/tot)) for x,v in zip(u,V) if x)
            out.append((T,row,col,mi,D))
        d=[[out[0][0][i][j]-out[1][0][i][j] for j in range(4)] for i in range(4)]
        hidden = all(sum(r)==0 for r in d) and all(sum(d[i][j] for i in range(4))==0 for j in range(4))
        print(f"{mk.__name__} n={n}: block table of delta nonzero entries {[(i,j,str(d[i][j])) for i in range(4) for j in range(4) if d[i][j]]}; hidden (zero margins): {hidden}")
        print(f"    mutual information depth:radius  I={out[0][3]:.6f}  II={out[1][3]:.6f} (ln 2 = {math.log(2):.6f});  D(u||equilibrium) I={out[0][4]:.6f} II={out[1][4]:.6f}")

# 4. Q (sum of 2x2 permanents) on hidden tables vs second-order mutual information at uniform margins
import random
random.seed(1)
def Qperm(t):
    n=len(t); return sum(t[i][j]*t[k][l]+t[i][l]*t[k][j] for i in range(n) for k in range(i+1,n) for j in range(n) for l in range(j+1,n))
print()
print("constant table n=3: Q =", Qperm([[1]*3]*3), "(module says 18)")
for n in (3,4,6):
    inner=[[random.randint(-3,3) for _ in range(n-1)] for _ in range(n-1)]
    t=[r+[-sum(r)] for r in inner]; t.append([-sum(t[i][j] for i in range(n-1)) for j in range(n)])
    Q=Qperm(t); ss=sum(x*x for r in t for x in r)
    eps=1e-6; p=[[1/n**2+eps*t[i][j] for j in range(n)] for i in range(n)]
    mi=sum(p[i][j]*math.log(p[i][j]*n*n) for i in range(n) for j in range(n))
    print(f"n={n}: 2Q={2*Q}  sum t^2={ss}  | mutual information of (uniform + eps t) / eps^2 = {mi/eps**2:.4f}   n^2 Q = {n*n*Q}")
# non-uniform margins: the second-order mutual information is sum t^2/(p_i q_j)/2, no longer a multiple of Q
n=4; pr=[(2*k+1)/(n*n) for k in range(n)]; qc=[1/n]*n
inner=[[random.randint(-3,3) for _ in range(n-1)] for _ in range(n-1)]
t=[r+[-sum(r)] for r in inner]; t.append([-sum(t[i][j] for i in range(n-1)) for j in range(n)])
t2=[row[::-1] for row in t[::-1]]   # same entries, rows and columns reversed: same Q
for tt in (t,t2):
    eps=1e-5; mi=sum((pr[i]*qc[j]+eps*tt[i][j])*math.log((pr[i]*qc[j]+eps*tt[i][j])/(pr[i]*qc[j])) for i in range(n) for j in range(n))
    print(f"ring-weighted rows: Q={Qperm(tt)}  second-order mutual information/eps^2 = {mi/eps**2:.4f}")

# 5. entropy production on the host = sum over links of conductance x symmetrized divergence of the two densities
h=H.Cone3D(4); L=E.generator(h); V=[float(h.vol[s]) for s in h.sites]; tot=sum(V); ix={s:a for a,s in enumerate(h.sites)}
u=E.expm_apply(L, E.prepare(h, E.PREP_I), 0.7)
D=lambda w: sum(x*math.log(x/(v/tot)) for x,v in zip(w,V) if x>0)
dt=1e-6; up=E.expm_apply(L,u,dt); um=E.expm_apply(L,u,-dt)
lhs=-(D(up)-D(um))/(2*dt)
rhs=sum(float(c)*(u[ix[a]]/V[ix[a]]-u[ix[b]]/V[ix[b]])*math.log((u[ix[a]]/V[ix[a]])/(u[ix[b]]/V[ix[b]])) for (a,b),c in h.links.items() if u[ix[a]]>0 and u[ix[b]]>0)
print(f"\nCone3D(4), prep I at t=0.7:  -dD/dt = {lhs:.10f}   sum_links C (th_a - th_b) ln(th_a/th_b) = {rhs:.10f}")
# 6. fermion seam: entropy production per mode = transmission x Jeffreys divergence of the two occupations
for (fl,fr,T) in [(0.7,0.2,0.3),(0.55,0.5,0.9),(0.99,0.01,0.05)]:
    logit=lambda p: math.log(p/(1-p)); kl=lambda p,q: p*math.log(p/q)+(1-p)*math.log((1-p)/(1-q))
    e=T*(fl-fr)*(logit(fl)-logit(fr)); J=kl(fl,fr)+kl(fr,fl)
    a=T*fl+(1-T)*fr; b=(1-T)*fl+T*fr; s=lambda p: -p*math.log(p)-(1-p)*math.log(1-p)
    m=s(a)+s(b)-s(fl)-s(fr)
    print(f"fL={fl} fR={fr} T={T}:  e={e:.12f}  T*Jeffreys={T*J:.12f}  m+D(b||fL)+D(a||fR)={m+kl(b,fl)+kl(a,fr):.12f}")
