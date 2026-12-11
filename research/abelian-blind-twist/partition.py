exec(open(__import__('os').path.join(__import__('os').path.dirname(__file__),'q8xz2.py')).read().split("# trivialization")[0].replace('print(','(lambda *a,**k:None)('))
from fractions import Fraction as F
cyc=[(-1,0,0,2),(-1,1,0,0),(-1,1,1,2),(1,1,2,1),(-1,1,2,2),(-1,1,3,2),(-1,1,4,2),(-1,1,5,2),(-1,1,6,2),(1,2,1,2),(1,2,3,1)]
# homs Q8 -> G by images of i(1), j(2)
def ext(A,B):
    k=mul(A,B); m=mul(A,A)
    return {0:0,1:A,2:B,3:k,4:m,5:mul(m,A),6:mul(m,B),7:mul(m,k)}
homs=[]
for A in range(16):
    for B in range(16):
        f=ext(A,B)
        if all(f[qmul(p,q)]==mul(f[p],f[q]) for p in range(8) for q in range(8)): homs.append(f)
print("|Hom(Q8,G)|",len(homs))
def Z(w):
    tot=F(0)
    for f in homs:
        img=set(f.values())
        for g in range(16):
            if all(mul(g,h)==mul(h,g) for h in img):
                c=Counter()
                for co,a,b,cc in cyc: c[(f[a],f[b],f[cc])]+=co
                ch=cross_left(g,c)
                assert not bd(ch)
                v=sum(F(co*w(*t),2) for t,co in ch.items())%1
                tot+= 1 if v==0 else -1
    return tot/16
for nm,w in (("zero",lambda *z:0),("omega",om),("x a^3",ctrl)):
    print(nm, Z(w))
from itertools import permutations, product
def sgn(p):
    s=1
    for i in range(4):
        for j in range(i+1,4):
            if p[i]>p[j]: s=-s
    return s
def ZT4(w):
    tot=F(0)
    for g in product(range(16),repeat=4):
        if all(mul(g[i],g[j])==mul(g[j],g[i]) for i in range(4) for j in range(i+1,4)):
            v=sum(F(sgn(p)*w(*[g[i] for i in p]),2) for p in permutations(range(4)))%1
            tot+= 1 if v==0 else -1
    return tot/16
for nm,w in (("zero",lambda *z:0),("omega",om),("x a^3",ctrl)):
    print("T4",nm, ZT4(w))
def powr(g,k):
    r=0
    for _ in range(k): r=mul(r,g)
    return r
def lens(gen,n):
    c=Counter()
    for k in range(n): c[(gen,powr(gen,k),gen)]+=1
    return c
L=lens(1,4); print("lens bd", dict(bd(L)))
# Z(S^1 x L(4,1)): homs Z4 -> G (elements of order | 4), g commuting
def ZL(w,n=4):
    tot=F(0)
    for h in range(16):
        if powr(h,n)!=0: continue
        for g in range(16):
            if mul(g,h)!=mul(h,g): continue
            c=Counter()
            for co_t,co in lens(h,n).items(): c[co_t]+=co
            ch=cross_left(g,c); assert not bd(ch)
            v=sum(F(co*w(*t),2) for t,co in ch.items())%1
            tot+= 1 if v==0 else -1
    return tot/16
for nm,w in (("zero",lambda *z:0),("omega",om),("x a^3",ctrl)):
    print("S1xL(4,1)",nm, ZL(w))
for nm,w in (("zero",lambda *z:0),("omega",om),("x a^3",ctrl)):
    print("S1xRP3",nm, ZL(w,2))
