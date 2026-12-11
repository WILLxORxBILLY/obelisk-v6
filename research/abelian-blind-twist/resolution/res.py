import sys, json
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
if __name__=="__main__":
    import pickle
    gens,ranks=build(int(sys.argv[1]))
    pickle.dump((gens,ranks),open("res.pkl","wb"))
