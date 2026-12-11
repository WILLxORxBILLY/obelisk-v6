"""Certificate data for `ObeliskV6.Bridges.QuaternionResolution`.

Builds the free resolution P = (periodic Q8 resolution) (x) (Z/2 resolution) of Z over Z[Q8 x Z/2]
(ranks 1, 3, 5, 6, 7, 9 in degrees 0..5), a Z-linear contracting homotopy sigma through P_4 (by
integer Smith solves), and the chain map phi : P -> bar resolution, phi(e_j) = s(phi(d e_j)) with
the bar contraction s(g[g1|...]) = [g|g1|...]. Checks d phi = phi d through degree 5, prints the
cochain coboundaries C^3 -> C^4 -> C^5 of P and the pullbacks of omega, xa3/2, ya3/2 to P_4, and
writes the Lean tables (`Dtab`, `S0tab`..`S3tab`) to data.lean in the working directory.

Group: G = Q8 x Z/2 on 0..15, g = 8a + q, as in `QuaternionFourClass.gmul`.
Run: python3 research/abelian-blind-twist/comparison/certificate.py
"""
import sys, json, itertools
from collections import defaultdict
from fractions import Fraction as F
sys.setrecursionlimit(10000)
def umul(u,v):
    if u==0: return (0,v)
    if v==0: return (0,u)
    return {(1,1):(1,0),(2,2):(1,0),(3,3):(1,0),(1,2):(0,3),(2,3):(0,1),(3,1):(0,2),(2,1):(1,3),(3,2):(1,1),(1,3):(1,2)}[(u,v)]
def qmul(a,b):
    p=umul(a%4,b%4); return (((a//4+b//4+p[0])%2)*4+p[1])%8
def mul(g,h): return 8*((g//8+h//8)%2)+qmul(g%8,h%8)
N=16
# ZG element: list of 16 ints. product
def zmul(a,b):
    c=[0]*N
    for g in range(N):
        if a[g]:
            for h in range(N):
                if b[h]: c[mul(g,h)]+=a[g]*b[h]
    return c
def basisvec(g): v=[0]*N; v[g]=1; return v
# Z-module of F_r = ZG^r: vector length 16 r, index 16*i+g  (coefficient of g*e_i)
def act(h,vec):  # left mult by group element h
    r=len(vec)//N; out=[0]*len(vec)
    for i in range(r):
        for g in range(N):
            c=vec[N*i+g]
            if c: out[N*i+mul(h,g)]+=c
    return out
# ---- integer linear algebra (column-style lattices as lists of vectors) ----
def hnf_rows(rows):
    """Row-reduce integer rows to echelon form (HNF-like), returns nonzero rows."""
    rows=[r[:] for r in rows if any(r)]
    if not rows: return []
    m=len(rows[0]); out=[]; col=0
    while rows and col<m:
        nz=[r for r in rows if r[col]]
        if not nz: col+=1; continue
        while len([r for r in rows if r[col]])>1:
            nz=[r for r in rows if r[col]]
            p=min(nz,key=lambda r:abs(r[col]))
            for r in rows:
                if r is not p and r[col]:
                    q=r[col]//p[col]
                    if q:
                        for k in range(col,m): r[k]-=q*p[k]
            rows=[r for r in rows if any(r)]
        p=[r for r in rows if r[col]][0]
        if p[col]<0: p=[-x for x in p]
        out.append(p); rows=[r for r in rows if r[col]==0 and any(r)]
        col+=1
    return out
def smith(A):
    """A: list of rows (m x n). Returns U (m x m), V (n x n), D (m x n) with U A V = D diagonal-ish (Smith)."""
    m=len(A); n=len(A[0]) if m else 0
    D=[r[:] for r in A]
    U=[[int(i==j) for j in range(m)] for i in range(m)]
    V=[[int(i==j) for j in range(n)] for i in range(n)]
    def swaprows(M,i,j): M[i],M[j]=M[j],M[i]
    def swapcols(M,i,j):
        for r in M: r[i],r[j]=r[j],r[i]
    t=0
    while t<min(m,n):
        # find pivot with smallest nonzero abs in submatrix
        best=None
        for i in range(t,m):
            row=D[i]
            for j in range(t,n):
                if row[j] and (best is None or abs(row[j])<best[0]): best=(abs(row[j]),i,j)
                if best and best[0]==1: break
            if best and best[0]==1: break
        if best is None: break
        _,i,j=best
        swaprows(D,t,i); swaprows(U,t,i); swapcols(D,t,j); swapcols(V,t,j)
        done=False
        while not done:
            done=True
            p=D[t][t]
            for i in range(t+1,m):
                if D[i][t]:
                    q=D[i][t]//p
                    if q:
                        Di=D[i]; Dt=D[t]
                        for k in range(t,n): Di[k]-=q*Dt[k]
                        Ui=U[i]; Ut=U[t]
                        for k in range(m): Ui[k]-=q*Ut[k]
                    if D[i][t]:
                        swaprows(D,t,i); swaprows(U,t,i); done=False; break
            if not done: continue
            p=D[t][t]
            for j in range(t+1,n):
                if D[t][j]:
                    q=D[t][j]//p
                    if q:
                        for r in D: 
                            if r[t]: r[j]-=q*r[t]
                        for r in V: r[j]-=q*r[t]
                    if D[t][j]:
                        swapcols(D,t,j); swapcols(V,t,j); done=False; break
        if D[t][t]<0:
            D[t]=[-x for x in D[t]]; U[t]=[-x for x in U[t]]
        t+=1
    # (divisibility normalization not needed for kernels/solves)
    return U,V,D
def matvec(M,v): return [sum(a*b for a,b in zip(r,v)) for r in M]
def transpose(M): return [list(c) for c in zip(*M)] if M else []
class Map:
    """Z-linear map given by matrix A (m x n): columns = images of basis."""
    def __init__(self,A):
        self.A=A; self.U,self.V,self.D=smith(A)
        self.m=len(A); self.n=len(A[0])
        self.rank=sum(1 for i in range(min(self.m,self.n)) if self.D[i][i])
    def kernel(self):
        VT=transpose(self.V)
        return [VT[j] for j in range(self.rank,self.n)]
    def solve(self,y):
        z=matvec(self.U,y)
        x=[0]*self.n
        for i in range(self.m):
            if i<self.rank:
                if z[i]%self.D[i][i]: return None
                x[i]=z[i]//self.D[i][i]
            elif z[i]: return None
        return matvec(self.V,x)
def zmatrix(dgens, r_prev):
    """dgens: list (length r) of vectors in F_{r_prev} (images of basis e_j). Returns Z-matrix of d: F_r -> F_prev
    with column index N*j+h = h * d(e_j)."""
    cols=[]
    for j,v in enumerate(dgens):
        for h in range(N): cols.append(act(h,v))
    return transpose(cols)
def zspan_contains(vecs, targets):
    if not vecs: return all(not any(t) for t in targets)
    M=Map(transpose(vecs))
    return all(M.solve(t) is not None for t in targets)
def build(maxdeg):
    # F_0 = ZG, augmentation eps: F_0 -> Z
    gens=[]  # gens[n] = list of images d(e_j) in F_{n-1}, for n>=1
    ranks=[1]
    prevZ=[[1]*N]   # augmentation matrix 1 x 16
    for n in range(1,maxdeg+1):
        K=Map(prevZ).kernel()
        chosen=[]; span=[]
        for v in K:
            if zspan_contains(span,[v]): continue
            chosen.append(v); span+= [act(h,v) for h in range(N)]
            if zspan_contains(span,K): break
        assert zspan_contains(span,K)
        gens.append(chosen); ranks.append(len(chosen))
        prevZ=zmatrix(chosen, ranks[-2])
        print("degree",n,"rank",len(chosen),flush=True)
    return gens,ranks

def el(g,c=1): v=[0]*N; v[g]+=c; return v
def add(*vs): return [sum(x) for x in zip(*vs)]
def neg(v): return [-x for x in v]
one=el(0); X=el(1); Y=el(2); T=el(8)
XY=zmul(X,Y); YX=zmul(Y,X)
NQ=[1 if g<8 else 0 for g in range(N)]  # norm of Q8 (inside ZG)
# Q8 complex: modules Q_i with ranks [1,2,2,1] periodic; dQ[i] = matrix (rank_{i-1} x rank_i) of ZG elements
d1=[[add(X,neg(one)), add(Y,neg(one))]]
d2=[[add(one,XY), add(Y,neg(one))],[add(X,neg(one)), add(one,YX)]]
# check d1 d2 = 0 (left modules: composition = product of entry matrices in order d1*d2? with right action convention)
def mmul(A,B):  # matrices of ZG elems; (A B)_{ik} = sum_j A_ij * B_jk  -- for d(e_k)=sum_j B_jk e_j, d(e_j)=sum_i A_ij e_i:
    # d(d(e_k)) = sum_j B_jk d(e_j) = sum_j B_jk sum_i A_ij e_i  => coefficient B_jk * A_ij (left module: scalar B times vector)
    m=len(A); n=len(B[0])
    return [[add(*[zmul(B[j][k],A[i][j]) for j in range(len(B))]) for k in range(n)] for i in range(m)]
NQ8=8
def actQ(h,vec):
    r=len(vec)//8; out=[0]*len(vec)
    for i in range(r):
        for g in range(8):
            c=vec[8*i+g]
            if c: out[8*i+qmul(h,g)]+=c
    return out
def zmatQ(dm):  # dm: matrix of ZG elems supported in Q8; returns Z matrix over ZQ8 basis (8*i+g)
    m=len(dm); n=len(dm[0]); cols=[]
    for j in range(n):
        for h in range(8):
            col=[0]*(8*m)
            for i in range(m):
                # h * (entry_ij e_i): coefficient vector entry*? left module: h * (a e_i) = (h a) e_i
                a=dm[i][j]
                for g in range(8):
                    if a[g]: col[8*i+qmul(h,g)]+=a[g]
            cols.append(col)
    return transpose(cols)
d3=[[add(Y,neg(one))],[add(X,neg(one))]]
d4=[[NQ]]
dQ={1:d1,2:d2,3:d3,4:d4}
def dQi(i): return dQ[((i-1)%4)+1]
rq=lambda i: [1,2,2,1][i%4]
def dR(j): return add(T,neg(one)) if j%2==1 else add(T,one)
def basis(n): return [(i,a) for i in range(n+1) for a in range(rq(i))]
def dmat(n):  # matrix rows=basis(n-1), cols=basis(n), entries ZG
    B0=basis(n-1); B1=basis(n); idx={b:k for k,b in enumerate(B0)}
    M=[[[0]*N for _ in B1] for _ in B0]
    for c,(i,a) in enumerate(B1):
        j=n-i
        if i>=1:
            D=dQi(i)
            for a2 in range(rq(i-1)):
                M[idx[(i-1,a2)]][c]=add(M[idx[(i-1,a2)]][c], D[a2][a])
        if j>=1:
            e=dR(j); s=(-1)**i
            M[idx[(i,a)]][c]=add(M[idx[(i,a)]][c],[s*x for x in e])
    return M
def zmatG(dm):
    m=len(dm); n=len(dm[0]); cols=[]
    for jj in range(n):
        for h in range(N):
            col=[0]*(N*m)
            for i in range(m):
                a=dm[i][jj]
                for g in range(N):
                    if a[g]: col[N*i+mul(h,g)]+=a[g]
            cols.append(col)
    return transpose(cols)
MAXD=6
Dm={n:dmat(n) for n in range(1,MAXD+1)}
r=[len(basis(n)) for n in range(MAXD+1)]
# sparse D: Dl[k][j] = list of (c,g,i): d(e_j in P_{k+1}) = sum c g e_i
Dl={}
for k in range(MAXD):
    M=Dm[k+1]; Dl[k]=[]
    for j in range(r[k+1]):
        L=[]
        for i in range(r[k]):
            for g in range(N):
                if M[i][j][g]: L.append((M[i][j][g],g,i))
        Dl[k].append(L)
def normP(x):
    acc=defaultdict(int)
    for c,g,i in x: acc[(i,g)]+=c
    return [(c,g,i) for (i,g),c in sorted(acc.items()) if c]
def dP(k,x):  # x in P_{k+1}
    return normP([(c*c2,mul(g,g2),i) for c,g,j in x for c2,g2,i in Dl[k][j]])
def vecP(rk,x):
    v=[0]*(N*rk)
    for c,g,i in x: v[N*i+g]+=c
    return v
def fromvec(v):
    return [(c,idx%N,idx//N) for idx,c in enumerate(v) if c]
# sigma
SIG={}
maps={k:Map(zmatG(Dm[k+1])) for k in range(5)}
def sig(k,x):
    out=[]
    for c,g,j in x: out+= [(c*c2,g2,i2) for c2,g2,i2 in SIG[(k,g,j)]]
    return normP(out)
for k in range(5):
    for j in range(r[k]):
        for g in range(N):
            b=[(1,g,j)]
            if k==0: rhs=normP(b+[(-1,0,0)])
            else: rhs=normP(b+[(-c,g2,i2) for c,g2,i2 in sig(k-1,dP(k-1,b))])
            y=maps[k].solve(vecP(r[k],rhs))
            assert y is not None,(k,j,g)
            SIG[(k,g,j)]=fromvec(y)
print("ranks",r)
print("sigma sizes", {k:sum(len(SIG[(k,g,j)]) for j in range(r[k]) for g in range(N)) for k in range(5)})
# phi
def normB(x):
    acc=defaultdict(int)
    for c,g,t in x: acc[(g,t)]+=c
    return [(c,g,t) for (g,t),c in sorted(acc.items()) if c]
PHI={0:[[(1,0,())]]}
def phiApply(k,x):  # x in P_k
    return normB([(c*c2,mul(g,g2),t) for c,g,i in x for c2,g2,t in PHI[k][i]])
def s(x): return normB([(c,0,(g,)+t) for c,g,t in x])
def dB(x):
    out=[]
    for c,g,t in x:
        k=len(t)
        out.append((c,mul(g,t[0]),t[1:]))
        for i in range(k-1):
            out.append(((-1)**(i+1)*c,g,t[:i]+(mul(t[i],t[i+1]),)+t[i+2:]))
        out.append(((-1)**k*c,g,t[:-1]))
    return normB(out)
for k in range(1,6):
    PHI[k]=[s(phiApply(k-1,Dl[k-1][j])) for j in range(r[k])]
    for j in range(r[k]):
        assert dB(PHI[k][j])==phiApply(k-1,Dl[k-1][j]),(k,j)
    print("phi",k,[len(p) for p in PHI[k]])


def lst(L): return "[" + ", ".join("(%d, %d, %d)"%(c,g,i) for c,g,i in L) + "]"
out=[]
out.append("/-- The differentials: `Dtab[k][j]` is `d(e_j)` for the `j`-th generator of `P_{k+1}`, as terms\n`(c, g, i)` standing for `c · g · e_i` in `P_k`. -/")
out.append("def Dtab : List (List (List (Int × G × Nat))) := [")
blocks=[]
for k in range(5):
    blocks.append("  [" + ",\n   ".join(lst(Dl[k][j]) for j in range(r[k+1])) + "]")
out.append(",\n".join(blocks)+"]")
out.append("")
for k in range(4):
    out.append("/-- The contracting homotopy on `P_%d`: `S%dtab[j][g]` is `σ(g · e_j)` in `P_%d`. -/"%(k,k,k+1))
    out.append("def S%dtab : List (List (List (Int × G × Nat))) := ["%k)
    rows=[]
    for j in range(r[k]):
        rows.append("  [" + ",\n   ".join(lst(SIG[(k,g,j)]) for g in range(16)) + "]")
    out.append(",\n".join(rows)+"]")
    out.append("")
open('data.lean','w').write("\n".join(out))
print(sum(len(x) for x in out))

def cob(k): # (delta alpha)_j for j<r[k+1], alpha on P_k : matrix r[k+1] x r[k]
    M=[[0]*r[k] for _ in range(r[k+1])]
    for j in range(r[k+1]):
        for c,g,i in Dl[k][j]: M[j][i]+=c
    return M
M5=cob(4); M4=cob(3)
print("M5",M5); print("M4",M4)
m=Map(M5); print("D diag",[m.D[i][i] for i in range(min(len(M5),7))])
x=lambda g: 1 if (g%8)%4 in (1,3) else 0
y=lambda g: 1 if (g%8)%4 in (2,3) else 0
a=lambda g: g//8
from fractions import Fraction as F
def c3(g,h,k): return x(g)*x(h)*y(k)
fs={'om':lambda t: c3(t[0],t[1],t[2])*a(t[3]),'xa3':lambda t:x(t[0])*a(t[1])*a(t[2])*a(t[3]),'ya3':lambda t:y(t[0])*a(t[1])*a(t[2])*a(t[3])}
U={k:[sum(F(c*f(t),2) for c,g,t in PHI[4][j]) for j in range(7)] for k,f in fs.items()}
print(U)
