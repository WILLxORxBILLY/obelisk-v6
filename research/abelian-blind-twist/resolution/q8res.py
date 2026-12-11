exec(open('res.py').read().split('if __name__')[0])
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
print("d1d2 zero:", all(not any(e) for r in mmul(d1,d2) for e in r))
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
M2=Map(zmatQ(d2)); K=M2.kernel(); print("ker d2 rank",len(K), "rank d2",M2.rank, "rank d1",Map(zmatQ(d1)).rank)
def spanQ(v): return [actQ(h,v) for h in range(8)]
import itertools
found=None
cands=list(K)+[add(a,b) for a,b in itertools.combinations(K,2)]+[add(a,neg(b)) for a,b in itertools.combinations(K,2)]
for v in cands:
    if zspan_contains(spanQ(v),K): found=v; break
print("generator",found)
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
MAXD=7
D={n:dmat(n) for n in range(1,MAXD+1)}
for n in range(2,MAXD+1):
    assert all(not any(e) for r in mmul(D[n-1],D[n]) for e in r), n
print("d^2=0 ok; ranks", [len(basis(n)) for n in range(MAXD+1)])
# exactness: rank check over Z with SNF units
for n in range(1,MAXD):
    A=Map(zmatG(D[n])); B=Map(zmatG(D[n+1]))
    ker=N*len(basis(n))-A.rank
    units=all(abs(B.D[i][i])==1 for i in range(B.rank))
    print("deg",n,"ker",ker,"im",B.rank,"exact-free-ok", ker==B.rank and units, flush=True)
# augmentation exactness at P0
A1=Map(zmatG(D[1])); print("rank d1",A1.rank,"(need 15)", all(abs(A1.D[i][i])==1 for i in range(A1.rank)))
eps=lambda v: sum(v)
def delta(n):  # Hom(P_{n-1},Z) -> Hom(P_n,Z): f -> f∘d_n ; matrix rows basis(n), cols basis(n-1)
    M=D[n]; return [[eps(M[i][j]) for i in range(len(M))] for j in range(len(M[0]))]
def coh(n):  # H^n(G;Z) = ker delta_{n+1} / im delta_n
    Kn=Map(delta(n+1)); dimker=len(basis(n))-Kn.rank
    if n==0: return dimker, []
    Im=Map(delta(n)); tors=[abs(Im.D[i][i]) for i in range(Im.rank) if abs(Im.D[i][i])>1]
    return dimker-Im.rank, sorted(tors)
for n in range(1,MAXD):
    print("H^%d(G;Z): free rank %d, torsion %s"%((n,)+coh(n)))
