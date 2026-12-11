exec(open(__import__('os').path.join(__import__('os').path.dirname(__file__),'swap_partition.py')).read().split("print(\"|Hom")[0])
from itertools import product
# degree-1 classes: homs Gt -> Z2
chars=[]
# smarter: characters determined by generators; brute via kernel test on candidate functions built from (s-parity, nappe, x+y on Q8 part)
cand={'sig':lambda u:u//16,'a':ta,'xy':lambda u:(1 if (u%8)%4 in (1,2) else 0)}
for n,c in cand.items():
    print(n,"hom:",all(c(tmul(u,v))==(c(u)+c(v))%2 for u in range(N) for v in range(N)))
import itertools
pairs=[]
for f in homs:
    img=set(f.values())
    cent=[g for g in range(N) if all(tmul(g,h)==tmul(h,g) for h in img)]
    c=Counter()
    for co,a_,b_,cc in cyc: c[(f[a_],f[b_],f[cc])]+=co
    for g in cent: pairs.append((f,g,cross_left(g,c)))
def bits(w): return tuple(int(sum(co*w(*t) for t,co in ch.items())%2) for f,g,ch in pairs)
base=bits(Om)
ch1=[cand['sig'],cand['a'],cand['xy']]
kern=[]
for u,v,w in itertools.product(ch1,repeat=3):
    kern.append(lambda p,q,r,z,u=u,v=v,w=w: cand['sig'](p)*u(q)*v(r)*w(z))
kern.append(lambda p,q,r,z: cand['sig'](p)*cbar(toG(q),toG(r),toG(z)))
kern.append(lambda p,q,r,z: cbar(toG(p),toG(q),toG(r))*cand['sig'](z))
vecs=[bits(k) for k in kern]
# span
basis=[]
for v in vecs:
    v=list(v)
    for b,piv in basis:
        if v[piv]: v=[x^y for x,y in zip(v,b)]
    if any(v): basis.append((v,v.index(1)))
print("independent kernel directions detected on S1xS3/Q8:",len(basis))
vals=Counter()
evenmask=[ (g<16 and all(x<16 for x in f.values())) for f,g,ch in pairs]
for eps in itertools.product([0,1],repeat=len(basis)):
    v=list(base)
    for e,(b,_) in zip(eps,basis):
        if e: v=[x^y for x,y in zip(v,b)]
    Z=F(sum(1-2*x for x in v),N); vals[Z]+=1
    # check even part unchanged
    assert all(v[i]==base[i] for i in range(len(v)) if evenmask[i])
print("Z values over the coset span:",dict(vals))
print("forced even-sector contribution:",F(sum(1-2*base[i] for i in range(len(base)) if evenmask[i]),N))
