"""Exact block formula, connected-weight certificate and independent weighted walks."""
from functools import lru_cache
from fractions import Fraction as F
from math import factorial as fac, prod
from itertools import combinations_with_replacement, product
from pxp_four_extra import two_sites
from pxp_next_order import weighted_walk_entry

@lru_cache(None)
def cut_counts(events, mark):
    m = sum(events)
    @lru_cache(None)
    def edges(q):
        return [(j,q[:j]+(n+1,)+q[j+1:]) for j,n in enumerate(q)
                if n<events[j] and not (j and q[j-1]%2)
                and not (j+1<len(q) and q[j+1]%2)]
    @lru_cache(None)
    def suffix(q):
        return 1 if q==events else sum(suffix(p) for _,p in edges(q))
    row={(0,)*len(events):1}
    cuts=[]
    for k in range(m+1):
        cuts.append(sum(v*suffix(q) for q,v in row.items() if not q[-1]%2))
        nxt={}
        for q,v in row.items():
            for j,p in edges(q):
                if k+1!=mark or j==0:
                    nxt[p]=nxt.get(p,0)+v
        row=nxt
    return cuts

@lru_cache(None)
def block(i, pattern, terminal):
    # pattern contains the number of extra pairs per site across a connected block.
    counts=tuple(2+2*v for v in pattern)+( () if terminal else (2,) )
    t=sum(pattern)
    if i<=2:
        e=(1,)+counts if i==2 else (counts[0]-1,)+counts[1:]
        m=sum(e)
        signed=sum(F((-1)**(m-k)*v,fac(k)*fac(m-k)) for k,v in enumerate(cut_counts(e,None)))
        return -signed*2**(len(e)+t-1)*fac(len(e)+t-1)
    e=(2,)+counts
    d=2*i-5
    m=sum(e)
    signed=sum(F((-1)**(m-k)*v*fac(d+r-1),fac(r-1)*fac(d+k)*fac(m-k))
               for r in range(1,m+1) for k,v in enumerate(cut_counts(e,r)) if k>=r)
    return signed*prod(d+h for h in range(1,m,2))

def weight(sites,L):
    groups=[]
    for s in sites:
        if not groups or s-groups[-1][-1]>=3:
            groups.append([])
        groups[-1].append(s)
    result=1
    shift=0
    for g in groups:
        shape=tuple(g.count(s) for s in range(g[0],g[-1]+1))
        result*=block(g[0]+shift,shape,g[-1]==L)
        shift+=len(g)
    return result

def connected(i,r,s,end):
    j=i+r
    k=j+s
    a,b,c=(block(i,(1,),False),block(j+1,(1,),False),block(k+2,(1,),end))
    return (weight((i,j,k),k+int(not end))-two_sites(i,j,False)*c
            -a*two_sites(j+1,k+1,end)+a*b*c)

def certify():
    for r,s,end in product((1,2),(1,2),(False,True)):
        m=2+12+2*(r+s-2)+2*int(not end)
        def cleared(i):
            d=2*i-5
            return connected(i,r,s,end)*prod(d+h for h in range(2,m+1,2))**3
        degree=2*m
        row=[cleared(i) for i in range(3,3+degree+1)]
        signs=[]
        while row:
            signs.append((row[0]>0)-(row[0]<0))
            row=[y-x for x,y in zip(row,row[1:])]
        sign=signs[0]
        assert sign and all(v in (0,sign) for v in signs), (r,s,end,signs)
        boundaries=[connected(i,r,s,end) for i in (1,2)]
        assert all(sign*x>0 for x in boundaries)
        print('gaps',r,s,'terminal',end,'sign',sign,'writer',boundaries[0],flush=True)

def walks(L):
    n=2*L+5
    scale=-prod(range(1,n+1,2))
    sectors=list(combinations_with_replacement(range(1,L+1),3))
    coeff=[scale*weight(g,L) for g in sectors]
    # Simplex grid for a polynomial of degree <=3 in the squared amplitudes.
    for degree in range(4):
        for changed in combinations_with_replacement(range(1,L+1),degree):
            amps=[1+changed.count(i) for i in range(1,L+1)]
            exact=weighted_walk_entry(L,amps,n)
            mandatory=amps[0]*prod(amps[1:])**2
            assert exact==mandatory*sum(v*prod(amps[i-1]**2 for i in g) for g,v in zip(sectors,coeff))
    print(L,[sum(v for g,v in zip(sectors,coeff) if len(set(g))==a) for a in (1,2,3)],sum(coeff),flush=True)

if __name__=='__main__':
    certify()
    for L in range(1,10): walks(L)
