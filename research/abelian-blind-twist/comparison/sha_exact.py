"""Certificate data for `ObeliskV6.Bridges.QuaternionShaExact` (the exact Sha^3 of Q8 x Z/2).

Reuses the resolution P and chain map phi of `certificate.py`. Prints the cochain coboundaries
C^2 -> C^3 -> C^4 of P, the pullbacks to P_3 of [xxy]/2, [xaa]/2, [yaa]/2, [aaa]/2, builds a chain
map psi : B -> P with the contraction of P (psi_k([g1|..|gk]) = sigma(psi_{k-1}(d[g1|..|gk]))) and
the cocycle U = psi*(e_5/8) restricted to Q8 (the Euler class, table `utab` in eighths), checks it
is a cocycle mod Z, and prints the pairings with the closed chains zi, za inside <i> x Z/2.
Run from the repository root: python3 research/abelian-blind-twist/comparison/sha_exact.py
"""
import io,contextlib,sys
from fractions import Fraction as F
src=open('research/abelian-blind-twist/comparison/certificate.py').read()
src=src.replace("open('data.lean','w').write","(lambda s: None)")
g={}
with contextlib.redirect_stdout(io.StringIO()): exec(src,g)
globals().update({k:v for k,v in g.items() if not k.startswith('__')})
print("M3",cob(2)); print("M4",cob(3))
x=lambda g: 1 if (g%8)%4 in (1,3) else 0
y=lambda g: 1 if (g%8)%4 in (2,3) else 0
a=lambda g: g//8
def pull3(f): return [sum(F(c)*f(*t) for c,gg,t in PHI[3][j]) for j in range(6)]
half=lambda c: (lambda g,h,k: F(c(g,h,k),2))
cands={'xxy':half(lambda g,h,k:x(g)*x(h)*y(k)),'xaa':half(lambda g,h,k:x(g)*a(h)*a(k)),
 'yaa':half(lambda g,h,k:y(g)*a(h)*a(k)),'aaa':half(lambda g,h,k:a(g)*a(h)*a(k))}
for k,f in cands.items(): print(k,pull3(f))
# psi: B->P, psi_k([g1..gk]) = sig(k-1, psi_{k-1}(dB [g1..gk]))
from functools import lru_cache
@lru_cache(None)
def psi(t):
    if len(t)==0: return ((1,0,0),)
    bd=dB([(1,0,t)])
    acc=[]
    for c,gg,tt in bd:
        for c2,g2,i2 in psi(tt): acc.append((c*c2,mul(gg,g2),i2))
    return tuple(sig(len(t)-1,normP(acc)))
def Ufrom(uP):  # uP: list of 6 fractions on generators of P3
    return lambda g,h,k: sum(F(c)*uP[i] for c,gg,i in psi((g,h,k)))
uP=[0,0,0,0,0,F(1,8)]
UG=Ufrom(uP)
UQ={(g,h,k):UG(g,h,k)%1 for g in range(8) for h in range(8) for k in range(8)}
# cocycle check on Q8
bad=0
for g in range(8):
 for h in range(8):
  for k in range(8):
   for l in range(8):
    v=UQ[(h,k,l)]-UQ[(mul(g,h),k,l)]+UQ[(g,mul(h,k),l)]-UQ[(g,h,mul(k,l))]+UQ[(g,h,k)]
    if v.denominator!=1: bad+=1
print("UQ cocycle bad",bad, "denoms",set(v.denominator for v in UQ.values()))
Upull=lambda g,h,k: UQ[(g%8,h%8,k%8)]
print('U',pull3(Upull))
z1=[(1,1,p,1) for p in (0,1,4,5)]
z2=[(1,8,8,8),(1,8,0,8)]
allc=dict(cands); allc['U']=Upull
for nm,z in (('z1',z1),('z2',z2)):
    print(nm,{k:sum(c*f(g,h,kk) for c,g,h,kk in z) for k,f in allc.items()})
print("normalized?", [UQ[(0,h,k)] for h in range(8) for k in range(8) if UQ[(0,h,k)]][:5], [UQ[(g,0,k)] for g in range(8) for k in range(8) if UQ[(g,0,k)]][:5])
print('utab', [(8*UQ[(g,h,k)]).numerator for g in range(8) for h in range(8) for k in range(8)])
