"""Exact finite interval implications for arbitrary competitive balanced models."""
import argparse,json,sys
from pathlib import Path
from fractions import Fraction as F
sys.dont_write_bytecode=True
root=Path(__file__).resolve().parents[1];sys.path.insert(0,str(root/'inputs'))
import exact_intervals as c
I=c.Iv;SCALE=c.SCALE
src=json.loads((root/'inputs/bm8-contact-bounds.json').read_text())['constants']
def read(k):
 z=src[k];a,b=I(z['lo']),I(z['hi']);return I(a.lo,b.hi,raw=True)
def up(x):return I(x.hi,x.hi,raw=True)
def lo(x):return I(x.lo,x.lo,raw=True)
def interval(a,b):return I(I(a).lo,I(b).hi,raw=True)
def ab(x):return I(x.abs_upper(),x.abs_upper(),raw=True)
def intersect(a,b):return I(max(a.lo,b.lo),min(a.hi,b.hi),raw=True)
def maximize(c1,c2,xcap,ycap,total):
 vals=[F(I(v).hi,SCALE) for v in [c1,c2,xcap,ycap,total]];a,b,X,Y,T=vals
 if a>=b:x=min(X,T);y=min(Y,T-x)
 else:y=min(Y,T);x=min(X,T-y)
 return up(I(str(a*x+b*y)))
R,s,H,J,K,TA,TB,S,A0=[read(k) for k in ['R','s','gate_deficit_budget','identity_diagonal_deficit_budget','kappa','trace_A_bound','trace_B_bound','common_stationarity_total','A0']]
R,s,H,J,K,TA,TB,S,A0=map(up,[R,s,H,J,K,TA,TB,S,A0])
# The algebraic s needs an enclosure, not only an upper endpoint.
s=read('s');R=read('R')
T=[TA,TB];hb=[up(t+K) for t in T];rt=I(3).sqrt();zeta=lo(4*(lo(read('A0'))-I('1/4'))/(3+2*K))
a=[interval(0,(1+hb[0]-zeta)/2),interval((1-hb[1]+zeta)/2,1)]
b=[interval((1-hb[0]+zeta)/2,1),interval(0,(1+hb[1]-zeta)/2)]
cc=[interval(0,1),interval(0,1)]
Fcap=[up(S/4+t/3+2*K/3) for t in T];Fsum=up(S/2+(TA+TB)/3+2*K/3)
D=(1+R)**2+R**2;d=s-R;detmin=2*(s-2*R)**2
qlo=lo((d*d+R*R-R*H)/D)
qhi=up((d*d+R*R+d*H+H*H/4)/detmin+max(TA,TB,key=lambda z:z.hi)**2/4)
steps=[]
for iteration in range(8):
 Ac=[1+x-interval(0,K) for x in a];Bc=[1+x-interval(0,K) for x in b]
 det=Ac[1]*Bc[0]-Ac[0]*Bc[1];assert det.lo>0;den=lo(det)
 coeffs=[(up(Bc[1]),up(Bc[0])),(up(Ac[1]),up(Ac[0])),(ab(a[1]-b[1]),ab(b[0]-a[0]))]
 eta=[up(maximize(x,y,*Fcap,Fsum)/den) for x,y in coeffs]
 e13=up(maximize(ab(2*Bc[1]-Ac[1]),ab(Ac[0]-2*Bc[0]),*Fcap,Fsum)/den)
 e23=up(maximize(ab(Bc[1]-2*Ac[1]),ab(2*Ac[0]-Bc[0]),*Fcap,Fsum)/den)
 p3=lo(I('1/3')-eta[2]);pmax=up(I('1/3')+max(eta,key=lambda z:z.hi));assert p3.lo>0
 dev=[];zs=[]
 for g in range(2):
  d1=up((e13*up(a[g])+pmax*K+S/4)/p3)
  d2=up(hb[g]+K+(e23*up(b[g])+pmax*K+S/4)/p3)
  cd=min(d1,d2,key=lambda z:z.hi);dev.append(cd)
  zz=up((cd+T[g]/2+K)/rt);zs.append(zz)
  ymin=lo((qlo-I('1/4')).sqrt());ymax=up((qhi-(1-K)**2/4+zz*zz).sqrt())
  yy=interval(ymin,ymax) if g==0 else interval(-ymax,-ymin)
  gap=2*(yy+interval(-zz,zz))/rt
  anew=(1+interval(-hb[g],hb[g])-gap)/2;bnew=(1+interval(-hb[g],hb[g])+gap)/2
  a[g]=intersect(a[g],anew);b[g]=intersect(b[g],bnew)
  cc[g]=intersect(cc[g],a[g]+interval(-cd,cd))
 row={'iteration':iteration+1,'a':[z.encoded() for z in a],'b':[z.encoded() for z in b],'c':[z.encoded() for z in cc],
  'pi_deviation_bounds':[z.encoded() for z in eta],'pi13_bound':e13.encoded(),'pi23_bound':e23.encoded(),
  'skew_bounds':[z.encoded() for z in zs],'coefficient_determinant_lower':den.encoded()}
 steps.append(row)
 print(json.dumps({'iteration':iteration+1,'a':[z.floats() for z in a],'b':[z.floats() for z in b],'c':[z.floats() for z in cc],
  'pi_deviations':[z.floats()[1] for z in eta],'skew':[z.floats()[1] for z in zs]}),flush=True)
# Sanity only: the accepted exact construction must lie in the proved intervals.
rec=json.loads((root/'inputs/bm7-local-certificate.json').read_text())['cases'][0]
def dec(v):return I(int(v['lo_numerator']),int(v['hi_numerator']),raw=True)
P,Q,U,V,_=c.reconstruct(c.pencil(*[dec(rec[k+'_interval']) for k in ['a','r','h']]))
for g,Tm in enumerate([U,V]):
 for box,z in [(a[g],Tm[0][2]),(b[g],Tm[1][2]),(cc[g],Tm[2][0])]:assert box.lo<=z.lo<=z.hi<=box.hi
out={'status':'exact finite interval implications evaluated; the separate analytic reduction establishes global scope',
 'normalization':'latent labels chosen so b_U>a_U and a_V>b_V','steps':steps,'q_lower':qlo.encoded(),'q_upper':qhi.encoded(),
 'zeta_lower':zeta.encoded(),'non_claims':['No response-triangle cover or global minimax optimum follows yet.']}
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);args=ap.parse_args()
assert out==json.loads((root/'computations/gate-confinement-001/results.json').read_text())
Path(args.output).write_text(json.dumps(out,indent=2)+'\n')
