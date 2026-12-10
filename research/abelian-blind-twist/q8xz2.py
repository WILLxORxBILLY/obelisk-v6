# G = Q8 x Z/2 on 0..15: g = 8*a + q
from fractions import Fraction as F
from itertools import product
from collections import Counter
def umul(u,v):
    if u==0: return (0,v)
    if v==0: return (0,u)
    t={(1,1):(1,0),(2,2):(1,0),(3,3):(1,0),(1,2):(0,3),(2,3):(0,1),(3,1):(0,2),(2,1):(1,3),(3,2):(1,1),(1,3):(1,2)}
    return t[(u,v)]
def qmul(a,b):
    p=umul(a%4,b%4); return (((a//4+b//4+p[0])%2)*4+p[1])%8
def mul(g,h): return 8*((g//8+h//8)%2)+qmul(g%8,h%8)
N=16; Gs=range(N)
x=lambda g: 1 if (g%8)%4 in (1,3) else 0
y=lambda g: 1 if (g%8)%4 in (2,3) else 0
a=lambda g: g//8
s=lambda g: (g%8)//4
c3=lambda g,h,k: x(g)*x(h)*y(k)
om=lambda g,h,k,l: c3(g,h,k)*a(l)          # Z/2 4-cocycle; class = om/2
ctrl=lambda g,h,k,l: x(g)*a(h)*a(k)*a(l)  # abelian-detected control
triv=lambda g,h,k,l: 0
def d4(f,g,h,k,l,m): return f(h,k,l,m)-f(mul(g,h),k,l,m)+f(g,mul(h,k),l,m)-f(g,h,mul(k,l),m)+f(g,h,k,mul(l,m))-f(g,h,k,l)
import random
for f in (om,ctrl):
    assert all(d4(f,*t)%2==0 for t in product(Gs,repeat=5)), f
print("cocycles mod 2: ok")
# chains: Counter of tuples
def bd(c):
    out=Counter()
    for t,co in c.items():
        n=len(t)
        out[t[1:]]+=co
        for i in range(n-1):
            out[t[:i]+(mul(t[i],t[i+1]),)+t[i+2:]]+=(-1)**(i+1)*co
        out[t[:-1]]+=(-1)**n*co
    return Counter({k:v for k,v in out.items() if v})
# shuffle cross product with 1-simplex [t] (t in Z/2 factor), x elements in Q8 factor
def cross1(c,t):
    out=Counter()
    for tup,co in c.items():
        n=len(tup)
        for pos in range(n+1):   # insert (e,t) at position pos; sign (-1)^(n-pos)
            new=tuple(tup[:pos])+(t,)+tuple(tup[pos:])
            out[new]+=co*(-1)**(n-pos)
    return Counter({k:v for k,v in out.items() if v})
cycQ=[(-1,0,0,2),(-1,1,0,0),(-1,1,1,2),(1,1,2,1),(-1,1,2,2),(-1,1,3,2),(-1,1,4,2),(-1,1,5,2),(-1,1,6,2),(1,2,1,2),(1,2,3,1)]
c3cyc=Counter({(g,h,k):co for co,g,h,k in cycQ})
assert not bd(c3cyc); 
C4=cross1(c3cyc,8)
print("C4 terms",len(C4),"closed:",not bd(C4))
pair=lambda f,c: sum(F(co*f(*t),2) for t,co in c.items())
for name,f in (("omega",om),("ctrl",ctrl),("triv",triv)):
    print(name,"on C4:",pair(f,C4))
# abelian probe for ctrl: [i] x L3(t), L3 = integral 3-cycle of Z/2 (unnormalized)
L3=Counter({(8,8,8):1})
b=bd(L3); print("bd [t|t|t]",dict(b))
# fix degenerate: add chains to kill boundary
def solve_cycle():
    # try L3 + c*[e|e|t] + d*[e|e|e] etc via brute force small
    cand=[(8,8,8),(0,8,8),(8,0,8),(8,8,0),(0,0,8),(0,8,0),(8,0,0),(0,0,0)]
    for coefs in product(range(-1,2),repeat=7):
        c=Counter({(8,8,8):1})
        for cf,t in zip(coefs,cand[1:]):
            if cf: c[t]+=cf
        if not bd(c): return Counter({k:v for k,v in c.items() if v})
L3=solve_cycle(); print("L3",dict(L3))
# cross [i] with L3: prepend 1-simplex [i]: shuffle of [i] (Q factor) with L3 (Z2 factor)
def cross_left(g,c):
    out=Counter()
    for tup,co in c.items():
        n=len(tup)
        for pos in range(n+1):
            new=tuple(tup[:pos])+(g,)+tuple(tup[pos:])
            out[new]+=co*(-1)**pos
    return Counter({k:v for k,v in out.items() if v})
P4=cross_left(1,L3)
print("P4 closed:",not bd(P4),"terms",len(P4),"in <i>xZ2:",all(all((u%8)%4 in (0,1) for u in t) for t in P4))
for name,f in (("omega",om),("ctrl",ctrl),("triv",triv)):
    print(name,"on abelian probe P4:",pair(f,P4))
# trivialization on <k> x Z2
inK=lambda g: (g%8)%4 in (0,3)
e3=lambda g,h,k: s(g)*x(h)*a(k)
def d3(f,g,h,k,l): return f(h,k,l)-f(mul(g,h),k,l)+f(g,mul(h,k),l)-f(g,h,mul(k,l))+f(g,h,k)
Kel=[g for g in Gs if inK(g)]
print("om = d(s x a) mod 2 on <k>xZ2:", all((om(*t)-d3(e3,*t))%2==0 for t in product(Kel,repeat=4)))
for lab,pred in (("i",lambda g:(g%8)%4 in (0,1)),("j",lambda g:(g%8)%4 in (0,2))):
    El=[g for g in Gs if pred(g)]
    print(f"om vanishes on <{lab}>xZ2:", all(om(*t)==0 for t in product(El,repeat=4)))
# every pairwise commuting triple in one of three M x Z2
Ms=[lambda g:(g%8)%4 in (0,1),lambda g:(g%8)%4 in (0,2),inK]
comm=lambda g,h: mul(g,h)==mul(h,g)
print("commuting triples covered:", all(any(M(g) and M(h) and M(k) for M in Ms) for g,h,k in product(Gs,repeat=3) if comm(g,h) and comm(h,k) and comm(g,k)))
# pairing matrix: classes om, x a^3, y a^3 vs cycles C4, [i]xL3, [j]xL3
ya3=lambda g,h,k,l: y(g)*a(h)*a(k)*a(l)
Pj=cross_left(2,L3); assert not bd(Pj)
for name,f in (("omega",om),("x a^3",ctrl),("y a^3",ya3)):
    print(name, [pair(f,c)%1 for c in (C4,P4,Pj)])
