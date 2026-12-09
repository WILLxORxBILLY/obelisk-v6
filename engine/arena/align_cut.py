"""Cut test on the pooled reading, with a flat control and a conditioning guard. Read-only on arena/."""
import sys
from fractions import Fraction as F
sys.path.insert(0,str(__import__("pathlib").Path(__file__).resolve().parent))
import hosts as H, evaluate as E, numpy as np
from scipy.linalg import expm
np.seterr(all='ignore')
for mk in (H.FlatMeridian, H.Cone3D):
  for n in (4,8):
    for g in (F(0),F(1)):
      h=mk(n); L=np.array([[float(x) for x in r] for r in E.generator(h,g)]); R=np.array([[float(x) for x in r] for r in E.fine_pooled(h)])
      ix={s:a for a,s in enumerate(h.sites)}; J=np.zeros((len(h.sites),n))
      for k in range(n):
          ve,vi=float(h.vol[("E",k,k)]),float(h.vol[("I",k,k)]); J[ix[("E",k,k)],k]=ve/(ve+vi); J[ix[("I",k,k)],k]=vi/(ve+vi)
      sc=(n/4)**2; ts=[sc*x for x in (0.02,0.05,0.1,0.2,0.4,0.8,1.6,3.2)]
      Gs={t:R@expm(t*L)@J for t in ts}; worst=None; used=0
      for s in ts:
          c=np.linalg.cond(Gs[s])
          if c>1e6: continue
          for t in ts:
              if t>s:
                  used+=1; m=(Gs[t]@np.linalg.inv(Gs[s])).min()
                  if worst is None or m<worst[0]: worst=(m,s,t,c)
      print(f"{mk.__name__:13s} n={n} g={g}: {used:2d} pairs with cond<1e6; smallest entry of G(t)G(s)^-1 = {worst[0]:+.3e} at s={worst[1]:.2f}, t={worst[2]:.2f} (cond G(s) = {worst[3]:.1e})")
