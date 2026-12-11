exec(open(__import__('os').path.join(__import__('os').path.dirname(__file__),'boundaries.py')).read().replace('print(','(lambda *a,**k:None)('))
from fractions import Fraction as F
chQ={'0':lambda g:0,'x':lambda g:x(g),'y':lambda g:y(g),'x+y':lambda g:(x(g)+y(g))%2}
etas={'0':lambda g,h:0,'xx':lambda g,h:x(g)*x(h),'xy':lambda g,h:x(g)*y(h),'yy':lambda g,h:y(g)*y(h)}
def cup_pair(a,eta,f):  # <a ∪ f*eta, [N]> mod 2 on N=S^3/Q8 via cyc
    v=sum(co*a(g)*eta(f[h],f[k]) for co,g,h,k in cyc)
    return v%2
def Z(eta,twisted):
    tot=0
    for f in homs:
        b=beta(f)
        w=sum((-1)**cup_pair(a,eta,f) for a in chQ.values())
        tot+= w*(1+(b if twisted else 1))
    return tot
for en,e in etas.items():
    # check cocycle mod 2
    ok=all((e(h,k)+e(qmul(g,h),k)+e(g,qmul(h,k))+e(g,h))%2==0 for g in range(8) for h in range(8) for k in range(8))
    print(f"eta={en} cocycle={ok}  untwisted Z={Z(e,False)}  twisted Z={Z(e,True)}")
# abelian-image sector only
ab=[f for f in homs if qmul(f[1],f[2])==qmul(f[2],f[1])]
for en,e in etas.items():
    print(en,"abelian-image sector sum:",sum(sum((-1)**cup_pair(a,e,f) for a in chQ.values()) for f in ab))
# N = S^3/Q8 # S^3/Q8: one global reduction g in {1,t}; weight sum_{phi1,phi2} W1 W2 (1 + b1 b2) (twisted) or 2 W1 W2 (untwisted)
for en,e in etas.items():
    W=[(sum((-1)**cup_pair(a,e,f) for a in chQ.values()), beta(f)) for f in homs]
    SW=sum(w for w,b in W); SWb=sum(w*b for w,b in W)
    print(f"N#N eta={en}: untwisted {2*SW*SW}  twisted {SW*SW+SWb*SWb}")
