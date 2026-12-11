exec(open(__import__('os').path.join(__import__('os').path.dirname(__file__),'q8xz2.py')).read().split("# chains")[0].replace('print(','(lambda *a,**k:None)('))
from fractions import Fraction as F
from itertools import product
cyc=[(-1,0,0,2),(-1,1,0,0),(-1,1,1,2),(1,1,2,1),(-1,1,2,2),(-1,1,3,2),(-1,1,4,2),(-1,1,5,2),(-1,1,6,2),(1,2,1,2),(1,2,3,1)]
T=8
def slant(w,t):  # i_t w (a,b,c), t central
    return lambda p,q,r: w(t,p,q,r)-w(p,t,q,r)+w(p,q,t,r)-w(p,q,r,t)
xa3=lambda g,h,k,l: x(g)*a(h)*a(k)*a(l)
zero=lambda *z:0
chars={'0':lambda q:0,'x':lambda q:x(q),'y':lambda q:y(q),'x+y':lambda q:(x(q)+y(q))%2}
def emb(phi): return lambda q: 8*phi(q)+q
for wn,w in (("omega",om),("x a^3 (abelian-detected control)",xa3),("zero (null)",zero)):
    s=slant(w,T)
    vals=[]
    for cn,phi in chars.items():
        e=emb(phi)
        vals.append((cn, F(sum(co*s(e(g),e(h),e(k)) for co,g,h,k in cyc),2)%1))
    print(wn,"slant along t, paired on S^3/Q8 in each Q8-type H:",vals)
# boundary pairing on N = S^3/Q8 for H = Q8 x 0, psi in {0, beta}
homs=[]
gens=[1,2]
for a1,a2 in product(range(8),repeat=2):
    # define hom by images of i,j if relations hold: i^2=j^2=(ij)^2=-1 central... check via full extension
    img={0:0,1:a1,2:a2}
    ok=True
    m=lambda p,q: qmul(p,q)
    # build map by words: elements 0..7 : 4s+u ; i=1,j=2,k=3=ij, -1=4
    f={0:0,1:a1,2:a2,3:m(a1,a2),4:m(a1,a1)}
    f[5]=m(f[4],a1); f[6]=m(f[4],a2); f[7]=m(f[4],f[3])
    if all(f[qmul(p,q)]==qmul(f[p],f[q]) for p in range(8) for q in range(8)): homs.append(f)
print("homs Q8->Q8:",len(homs))
beta=lambda f: (-1)**int(2*(F(sum(co*c3(f[g],f[h],f[k]) for co,g,h,k in cyc),2)%1))
B=[beta(f) for f in homs]
print("sum 1 =",len(homs)," sum beta =",sum(B))
print("untwisted <B0|B0> ~", 2*len(homs), " <B0|Bbeta> ~", 2*sum(B))
print("twisted (t-sector carries beta): <B0|B0> ~", len(homs)+sum(B), " <B0|Bbeta> ~", sum(B)+len(homs))
ab=[f for f in homs if len(set(f.values()))<8]
print("abelian-image sector: beta values", set(beta(f) for f in ab))
