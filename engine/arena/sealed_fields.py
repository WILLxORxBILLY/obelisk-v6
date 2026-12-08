"""Two fields with NO diagonal links and NO exchange. They cannot exchange mass. The pooled reading sees half each.
Exterior: ring/ring; interior: flat/flat. Site volumes and link conductances are made exactly.
This tests observability of two separate dynamics, not a contact law."""
import sys
from fractions import Fraction as F
sys.path.insert(0,str(__import__("pathlib").Path(__file__).resolve().parent))
import hosts as H,evaluate as E
from observe import blind

def build(n):
 h=H.Host('SeparateRingFlat',n,'two sealed fields, different radial laws',False)
 r,rh=H.rings(n);one=[F(1)]*n;oneh=[F(1)]*(n-1)
 def addside(tag,u,uh,v,vh):
  for i in range(n):
   for j in range(n):
    if i>=j:h.add((tag,i,j),u[i]*v[j]*(F(1,2) if i==j else F(1)),i,j)
  for a in list(h.sites):
   if a[0]!=tag:continue
   _,i,j=a
   if (tag,i+1,j) in h.vol:h.link(a,(tag,i+1,j),uh[i]*v[j])
   if (tag,i,j+1) in h.vol:h.link(a,(tag,i,j+1),u[i]*vh[j])
 addside('E',r,rh,r,rh);addside('I',one,oneh,one,oneh)
 return h

for n in (4,6,8,12):
 h=build(n);R=E.fine_pooled(h);L=E.generator(h,F(0));ranks,W=blind(L,R)
 # pooled reading restricted to exterior amounts only
 N=len(h.sites);ext=[[R[k][i] if h.sites[i][0]=='E' else F(0) for i in range(N)] for k in range(n)]
 re,_=blind(L,ext)
 print(f'n={n:2d}: {N} sites; pooled both fields blind={N-ranks[-1]}; exterior-only blind={N-re[-1]}; growth={ranks}',flush=True)
