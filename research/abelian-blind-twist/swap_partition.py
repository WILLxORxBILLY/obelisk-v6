import re
from fractions import Fraction as F
from collections import Counter
src=open('/Users/will/Developer/obelisk-v6/.claude/worktrees/sandwich-mirror-cohomology-2ea0c1/core/ObeliskV6/Bridges/OmegaExtension.lean').read()
T=int(re.search(r"def cbarTable : Nat :=\s*(\d+)",src).group(1))
exec(open(__import__('os').path.join(__import__('os').path.dirname(__file__),'q8xz2.py')).read().split("N=16")[0])  # qmul, umul
sQ=[0,2,1,7,4,6,5,3]
def gmul(g,h): return 8*((g//8+h//8)%2)+qmul(g%8,h%8)   # Q8 x Z2 (nappe)
def sigma(g): return 8*(g//8)+sQ[g%8]
def tmul(u,v):
    g=u%16; h=v%16
    if u//16==1: h=sigma(h)
    return 16*((u//16+v//16)%2)+gmul(g,h)
def toG(u): return 8*(u//16)+u%8      # to Gamma = Q8 ⋊ <s>
ta=lambda u: (u//8)%2
cbar=lambda g,h,k: (T>>(256*g+16*h+k))&1
Om=lambda u,v,w,z: cbar(toG(u),toG(v),toG(w))*ta(z)
N=32
e=0
assert all(tmul(tmul(a,b),c)==tmul(a,tmul(b,c)) for a in range(N) for b in range(N) for c in range(N))
cyc=[(-1,0,0,2),(-1,1,0,0),(-1,1,1,2),(1,1,2,1),(-1,1,2,2),(-1,1,3,2),(-1,1,4,2),(-1,1,5,2),(-1,1,6,2),(1,2,1,2),(1,2,3,1)]
def ext(A,B):
    k=tmul(A,B); m=tmul(A,A)
    return {0:0,1:A,2:B,3:k,4:m,5:tmul(m,A),6:tmul(m,B),7:tmul(m,k)}
homs=[]
for A in range(N):
    for B in range(N):
        f=ext(A,B)
        if all(f[qmul(p,q)]==tmul(f[p],f[q]) for p in range(8) for q in range(8)): homs.append(f)
def bd(c):
    out=Counter()
    for t,co in c.items():
        n=len(t); out[t[1:]]+=co
        for i in range(n-1): out[t[:i]+(tmul(t[i],t[i+1]),)+t[i+2:]]+=(-1)**(i+1)*co
        out[t[:-1]]+=(-1)**n*co
    return Counter({k:v for k,v in out.items() if v})
def cross_left(g,c):
    out=Counter()
    for tup,co in c.items():
        for pos in range(len(tup)+1):
            out[tup[:pos]+(g,)+tup[pos:]]+=co*(-1)**pos
    return Counter({k:v for k,v in out.items() if v})
odd=lambda u: u//16==1
inv=lambda g: next(h for h in range(N) if tmul(g,h)==0)
def analyse(w):
    tot=0; orbit={}
    for f in homs:
        img=set(f.values())
        cent=[g for g in range(N) if all(tmul(g,h)==tmul(h,g) for h in img)]
        c=Counter()
        for co,a,b,cc in cyc: c[(f[a],f[b],f[cc])]+=co
        s=0
        for g in cent:
            ch=cross_left(g,c)
            v=sum(F(co*w(*t),2) for t,co in ch.items())%1
            s+= 1 if v==0 else -1
        tot+=s
        k=min((tmul(tmul(x,f[1]),inv(x)),tmul(tmul(x,f[2]),inv(x))) for x in range(N))
        orbit.setdefault(k,[f,F(s,len(cent))])
    return F(tot,N), orbit
print("|Hom(Q8,Gt)|",len(homs),"hitting odd sector:",sum(any(odd(v) for v in f.values()) for f in homs))
Z0,o0=analyse(lambda *z:0); ZW,oW=analyse(Om)
print("Z_0 =",Z0," Z_Omega =",ZW, " orbits:",len(o0))
from collections import defaultdict
agg=defaultdict(lambda:[0,0,0])
for k in o0:
    f=o0[k][0]; img=set(f.values()); key=(len(img), any(odd(v) for v in img))
    a=agg[key]; a[0]+=1; a[1]+=o0[k][1]; a[2]+=oW[k][1]
for k,(c,a,b) in sorted(agg.items()): print(f"image order {k[0]}, odd {k[1]}: {c} orbits, states untwisted {a}, twisted {b}")
