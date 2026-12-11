"""The degree-5 class c1 = omega cup Sq^1 omega of three anticommuting generators, restricted to
each of the seven Klein subgroups of (Z/2)^3: a mod-2 6-cycle with sum 2 mod 4 where it is nonzero
over Q/Z, an explicit primitive (omega cup kappa)/2 where it is zero. Writes klein.json, the data
of core/ObeliskV6/Bridges/LadderThree.lean. Every certificate is re-checked exactly before it is
written.
"""
import itertools
# V3 as 3-bit ints; omega(a,b)=sum_{i>j} a_i b_j mod 2 (bit i = generator i)
def om(a,b): return sum(((a>>i)&1)*((b>>j)&1) for i in range(3) for j in range(i)) % 2
def pc(x): return bin(x).count('1')
G=[(p,q) for p in (0,1) for q in (0,1)]   # Klein: (p,q), add = xor
def addG(x,y): return (x[0]^y[0], x[1]^y[1])
def jmap(u,w): return lambda a: (u if a[0] else 0) ^ (w if a[1] else 0)
def make(u,w):
    j=jmap(u,w)
    oI=lambda a,b: om(j(a),j(b))
    def sq1(a,b,c):
        d=oI(b,c)-oI(addG(a,b),c)+oI(a,addG(b,c))-oI(a,b)
        return (d//2)%2 if d>=0 else ((d//2)%2)   # Lean: Int div rounds toward... check below
    return oI,sq1
# Lean Int `/` is T-division? Int.div in Lean 4 core: `/` on Int is Int.div (T-rounding toward zero)? -> use ediv? check separately
nz=[x for x in range(1,8)]
subs=set()
for u in nz:
    for w in nz:
        if w!=u: subs.add(frozenset({0,u,w,u^w}))
subs=sorted(subs,key=sorted)
for S in subs:
    u,w=sorted(S-{0})[:2]
    anti=(pc(u)*pc(w)+pc(u&w))%2
    print(sorted(S), 'basis',(u,w),'anticommute' if anti else 'commute')
from fractions import Fraction as Fr
import random
def solve_f2(rows, ncols, target_row):
    # find z (set of cols) with rows·z = 0 and target·z = 1; rows as int bitmasks
    # Gaussian elimination on [rows; target] seeking combination: dual approach:
    # z exists iff target not in span(rows). Find z via nullspace of rows not orthogonal to target.
    piv={}
    for r in rows:
        x=r
        while x:
            p=x.bit_length()-1
            if p in piv: x^=piv[p]
            else: piv[p]=x; break
    t=target_row
    while t:
        p=t.bit_length()-1
        if p in piv: t^=piv[p]
        else: break
    if t==0: return None
    # reduce piv to RREF to get nullspace basis
    cols=sorted(piv)
    for p in cols:
        for q in cols:
            if q!=p and (piv[q]>>p)&1: piv[q]^=piv[p]
    free=[c for c in range(ncols) if c not in piv]
    best=None
    for fcol in free:
        z={fcol}
        for p,r in piv.items():
            if (r>>fcol)&1: z.add(p)
        if sum((target_row>>c)&1 for c in z)%2==1:
            if best is None or len(z)<len(best): best=z
    return best
tuples6=list(itertools.product(G,repeat=6)); idx6={t:i for i,t in enumerate(tuples6)}
tuples5=list(itertools.product(G,repeat=5)); idx5={t:i for i,t in enumerate(tuples5)}
def faces(x):
    a=x
    return [a[1:], (addG(a[0],a[1]),)+a[2:], (a[0],addG(a[1],a[2]))+a[3:], a[:2]+(addG(a[2],a[3]),)+a[4:],
            a[:3]+(addG(a[3],a[4]),a[5]), a[:4]+(addG(a[4],a[5]),), a[:5]]
out={}
for S in subs:
    u,w=sorted(S-{0})[:2]
    anti=(pc(u)*pc(w)+pc(u&w))%2
    oI,sq1=make(u,w)
    f=lambda a,b,c,d,e: oI(a,b)*sq1(c,d,e)
    if anti:
        def df(x):
            fs=faces(x); s=[1,-1,1,-1,1,-1,1]
            return sum(sg*f(*t) for sg,t in zip(s,fs))
        assert all(df(x)%2==0 for x in tuples6)
        rows=[0]*len(tuples5)
        for x in tuples6:
            for t in faces(x): rows[idx5[t]]^=(1<<idx6[x])
        target=0
        for x in tuples6:
            if (df(x)//2)%2: target|=(1<<idx6[x])
        z=solve_f2(rows,len(tuples6),target)
        zt=[tuples6[i] for i in sorted(z)]
        # verify
        from collections import Counter
        cnt=Counter(t for x in zt for t in faces(x))
        assert all(v%2==0 for v in cnt.values())
        tot=sum(df(x) for x in zt); assert tot%4==2
        out[(u,w)]=('cycle',zt)
        print((u,w),'nontrivial: cycle of',len(zt),'six-tuples, sum',tot)
    else:
        # kappa: G^2 -> F2 with delta kappa = sq1 mod 2
        t2=list(itertools.product(G,repeat=2)); i2={t:i for i,t in enumerate(t2)}
        eqs=[]
        for (a,b,c) in itertools.product(G,repeat=3):
            m=0
            for t in [(b,c),(addG(a,b),c),(a,addG(b,c)),(a,b)]: m^=(1<<i2[t])
            eqs.append((m, sq1(a,b,c)%2))
        # gaussian solve
        piv={}
        ok=True
        for m,r in eqs:
            while m:
                p=m.bit_length()-1
                if p in piv: m^=piv[p][0]; r^=piv[p][1]
                else: piv[p]=(m,r); break
            else:
                if r: ok=False
        assert ok
        kap=[0]*16
        for p in sorted(piv):
            m,r=piv[p]; val=r
            for q in range(p):
                if (m>>q)&1: val^=kap[q]
            kap[p]=val
        K=lambda a,b: kap[i2[(a,b)]]
        beta=lambda a,b,c,d: Fr(oI(a,b)*K(c,d),2)
        for (a,b,c,d,e) in tuples5:
            cob=beta(b,c,d,e)-beta(addG(a,b),c,d,e)+beta(a,addG(b,c),d,e)-beta(a,b,addG(c,d),e)+beta(a,b,c,addG(d,e))-beta(a,b,c,d)
            assert (Fr(f(a,b,c,d,e),2)-cob).denominator==1
        out[(u,w)]=('kappa',[ (a,b) for (a,b) in t2 if K(a,b)])
        print((u,w),'trivial: primitive with kappa support',out[(u,w)][1])
import json
json.dump({f"{u},{w}":[k,v] for (u,w),(k,v) in out.items()}, open(__import__('os').path.join(__import__('os').path.dirname(__file__),'klein.json'),'w'))
