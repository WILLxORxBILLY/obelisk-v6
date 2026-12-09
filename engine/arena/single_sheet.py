import sys
from fractions import Fraction as F
sys.path.insert(0,str(__import__("pathlib").Path(__file__).resolve().parent))
import hosts as H,evaluate as E
from observe import blind
print('Single sealed sheet of the actual Cone3D: the two pooled fields must be read together.')
for n in range(2,11):
 h=H.Cone3D(n);keep=[s for s in h.sites if s[0]=='E'];N=len(keep)
 P=E.fine_pooled(h);R=[[P[k][h.sites.index(s)] for s in keep] for k in range(n)]
 Lfull=E.generator(h,F(0));L=[[Lfull[h.sites.index(a)][h.sites.index(b)] for b in keep] for a in keep]
 ranks,W=blind(L,R)
 print(f'n={n:2d}: sites={N:2d}, blind={N-ranks[-1]:2d}, expected n(n-1)/2={n*(n-1)//2:2d}, ranks={ranks}')
