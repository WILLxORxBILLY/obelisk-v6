"""Two fields, sealed at the diagonal, no exchange. Which radial laws must differ for the pooled reading
to see every hidden direction?  The actual cone uses ring for both sheets; here one sheet is changed to flat."""
import sys
from fractions import Fraction as F
sys.path.insert(0,str(__import__("pathlib").Path(__file__).resolve().parent))
import hosts as H,evaluate as E
from observe import blind

def two(n, E_ring, I_ring):
 h=H.Host('two',n,'',False);r,rh=H.rings(n)
 for tag,ring in [('E',E_ring),('I',I_ring)]:
  u,uh=(r,rh) if ring else ([F(1)]*n,[F(1)]*(n-1))
  for i in range(n):
   for j in range(n):
    if i>=j:h.add((tag,i,j),u[i]*u[j]*(F(1,2) if i==j else F(1)),i,j)
  for a in list(h.sites):
   if a[0]!=tag:continue
   _,i,j=a
   if (tag,i+1,j) in h.vol:h.link(a,(tag,i+1,j),uh[i]*u[j])
   if (tag,i,j+1) in h.vol:h.link(a,(tag,i,j+1),u[i]*uh[j])
 return h
for n in (4,6,8,10):
 for er,ir in [(True,True),(True,False),(False,True),(False,False)]:
  h=two(n,er,ir);ranks,W=blind(E.generator(h,F(0)),E.fine_pooled(h))
  print(f'n={n:2d} E={"ring" if er else "flat"}, I={"ring" if ir else "flat"}: blind={len(h.sites)-ranks[-1]:3d} / {len(h.sites)}',flush=True)
