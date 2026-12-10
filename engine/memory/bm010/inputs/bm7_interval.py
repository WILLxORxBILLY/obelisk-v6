"""Integer-outward-rounded existence and strict local optimality certificates.

All interval endpoints are integer multiples of 10^-85. NumPy/SciPy/mpmath
propose preconditioners and multipliers only. The decisive checks use integer
interval arithmetic. Symbolic reconstruction identities are separate proof leaves.
"""
import argparse,json,math
from fractions import Fraction
from pathlib import Path
import numpy as np
import mpmath as mp
from scipy.linalg import qr
from scipy.optimize import linprog
SCALE=10**85

class Iv:
 __slots__=('lo','hi')
 def __init__(self,x=0,hi=None,raw=False):
  if raw:self.lo=int(x);self.hi=int(hi)
  elif isinstance(x,Iv):self.lo=x.lo;self.hi=x.hi
  else:
   f=Fraction(str(x));n=f.numerator*SCALE;d=f.denominator
   self.lo=n//d;self.hi=-((-n)//d)
  assert self.lo<=self.hi
 def __add__(self,o):
  if isinstance(o,Ad):return NotImplemented
  o=Iv(o);return Iv(self.lo+o.lo,self.hi+o.hi,raw=True)
 __radd__=__add__
 def __neg__(self):return Iv(-self.hi,-self.lo,raw=True)
 def __sub__(self,o):return self+-o if isinstance(o,(Iv,Ad)) else self+-Iv(o)
 def __rsub__(self,o):return Iv(o)+-self
 def __mul__(self,o):
  if isinstance(o,Ad):return NotImplemented
  o=Iv(o);p=[self.lo*o.lo,self.lo*o.hi,self.hi*o.lo,self.hi*o.hi]
  return Iv(min(p)//SCALE,-((-max(p))//SCALE),raw=True)
 __rmul__=__mul__
 def reciprocal(self):
  assert self.lo>0 or self.hi<0
  return Iv((SCALE*SCALE)//self.hi,-((-(SCALE*SCALE))//self.lo),raw=True)
 def __truediv__(self,o):
  if isinstance(o,Ad):return NotImplemented
  return self*Iv(o).reciprocal()
 def __rtruediv__(self,o):return Iv(o)*self.reciprocal()
 def __pow__(self,n):
  assert n>=0 and int(n)==n
  z=Iv(1)
  for _ in range(n):z=z*self
  return z
 def sqrt(self):
  assert self.lo>=0
  a=math.isqrt(self.lo*SCALE);b=math.isqrt(self.hi*SCALE)
  if b*b<self.hi*SCALE:b+=1
  return Iv(a,b,raw=True)
 def abs_upper(self):return max(abs(self.lo),abs(self.hi))
 def midpoint(self):return Iv((self.lo+self.hi)//2,(self.lo+self.hi)//2,raw=True)
 def contains_zero(self):return self.lo<=0<=self.hi
 def floats(self):return [self.lo/SCALE,self.hi/SCALE]
 def encoded(self):return {'lo_numerator':str(self.lo),'hi_numerator':str(self.hi),'denominator_power':85}

class Ad:
 __slots__=('v','g','h')
 def __init__(self,v,g=None,h=None):
  self.v=Iv(v);self.g=g if g is not None else [Iv(0) for _ in range(3)]
  self.h=h if h is not None else [[Iv(0) for _ in range(3)] for _ in range(3)]
 @staticmethod
 def variable(v,i):
  g=[Iv(int(j==i)) for j in range(3)];return Ad(v,g)
 def __add__(self,o):
  if not isinstance(o,Ad):o=Ad(o)
  return Ad(self.v+o.v,[self.g[i]+o.g[i] for i in range(3)],[[self.h[i][j]+o.h[i][j] for j in range(3)] for i in range(3)])
 __radd__=__add__
 def __neg__(self):return Ad(-self.v,[-x for x in self.g],[[-x for x in row] for row in self.h])
 def __sub__(self,o):return self+-o if isinstance(o,(Iv,Ad)) else self+-Iv(o)
 def __rsub__(self,o):return -self+o
 def __mul__(self,o):
  if not isinstance(o,Ad):o=Ad(o)
  return Ad(self.v*o.v,[self.g[i]*o.v+self.v*o.g[i] for i in range(3)],
   [[self.h[i][j]*o.v+self.g[i]*o.g[j]+self.g[j]*o.g[i]+self.v*o.h[i][j] for j in range(3)] for i in range(3)])
 __rmul__=__mul__
 def unary(self,v,first,second):
  return Ad(v,[first*x for x in self.g],[[first*self.h[i][j]+second*self.g[i]*self.g[j] for j in range(3)] for i in range(3)])
 def reciprocal(self):return self.unary(1/self.v,-1/self.v**2,2/self.v**3)
 def __truediv__(self,o):return self*(o.reciprocal() if isinstance(o,Ad) else 1/Iv(o))
 def __rtruediv__(self,o):return self.reciprocal()*o
 def sqrt(self):
  v=self.v.sqrt();return self.unary(v,1/(2*v),-1/(4*self.v*v))

def mm(A,B):return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def madd(A,B):return [[a+b for a,b in zip(x,y)] for x,y in zip(A,B)]
def mscale(A,c):return [[x*c for x in row] for row in A]
def transpose(A):return list(map(list,zip(*A)))
def eye(n):return [[Iv(int(i==j)) for j in range(n)] for i in range(n)]
def det2(A):return A[0][0]*A[1][1]-A[0][1]*A[1][0]
def inv2(A):return mscale([[A[1][1],-A[0][1]],[-A[1][0],A[0][0]]],1/det2(A))
def tr(A):return sum(A[i][i] for i in range(len(A)))
def inv3(A):
 cof=[[(-1)**(i+j)*det2([[A[ii][jj] for jj in range(3) if jj!=j] for ii in range(3) if ii!=i]) for j in range(3)] for i in range(3)]
 d=sum(A[0][j]*cof[0][j] for j in range(3));return mscale(transpose(cof),1/d)
def norm_upper(A):return max(sum(x.abs_upper() for x in row) for row in A)
def numeric(A):return np.array([[(x.lo+x.hi)/(2*SCALE) for x in row] for row in A])
def proposed_inverse(A):
 mp.mp.dps=70
 M=mp.matrix([[mp.mpf(x.lo+x.hi)/(2*SCALE) for x in row] for row in A]);C=M**-1
 return [[Iv(mp.nstr(C[i,j],65)).midpoint() for j in range(C.cols)] for i in range(C.rows)]

def pencil(a,r,h):
 b=1/(Iv(3).sqrt()*a)
 C0=[[1+r,h],[-r,1+r]];CA=[[a-r,-r],[-r,-a+r]];CB=[[-r,b-r],[b-r,r]]
 LA=mm(inv2(C0),CA);LB=mm(inv2(C0),CB);D=madd(LB,mscale(LA,-1));RA=madd(eye(2),mscale(LA,-1))
 d=det2(D);e=tr(mm(RA,D))-tr(RA)*tr(D);f=det2(RA)
 sd=(e*e-4*d*f).sqrt();t0=(-e+sd)/(2*d);t1=(-e-sd)/(2*d)
 R0=madd(RA,mscale(D,-t0));R1=madd(RA,mscale(D,-t1));beta=tr(R0);alpha=tr(R1)
 rho=1/(1+1/(alpha-1)+1/(beta-1));p=rho/(alpha-1);q=rho/(beta-1)
 F=tr(mm(R0,R1))-1;G=beta*C0[0][0]-mm(C0,R0)[0][0]-2*(beta-1)/(alpha-1)
 return dict(F=F,G=G,C0=C0,CA=CA,CB=CB,LA=LA,LB=LB,t0=t0,t1=t1,R0=R0,R1=R1,alpha=alpha,beta=beta,p=p,q=q,rho=rho,b=b)

def equations(box,stationary):
 if stationary:a,r,h=box
 else:a=1/Iv(3).sqrt().sqrt();r,h=box
 O=pencil(Ad.variable(a,0),Ad.variable(r,1),Ad.variable(h,2));F,G=O['F'],O['G']
 if not stationary:return [F.v,G.v],[[F.g[1],F.g[2]],[G.g[1],G.g[2]]]
 H=F.g[0]*G.g[2]-G.g[0]*F.g[2]
 Hgrad=[F.h[0][j]*G.g[2]+F.g[0]*G.h[2][j]-G.h[0][j]*F.g[2]-G.g[0]*F.h[2][j] for j in range(3)]
 return [F.v,G.v,H],[F.g,G.g,Hgrad]

def root_certificate(rec,stationary):
 names=['a','r','h'] if stationary else ['r','h'];mid=[Iv(rec[k]).midpoint() for k in names]
 rad=Iv('1e-35');box=[x+Iv(-rad.hi,rad.hi,raw=True) for x in mid]
 f0,J0=equations(mid,stationary);_,J=equations(box,stationary);C=proposed_inverse(J0)
 E=madd(eye(len(mid)),mscale(mm(C,J),-1));eta=norm_upper(E);assert eta<SCALE
 offset=mm(C,[[x] for x in f0]);spread=mm(E,[[Iv(-rad.hi,rad.hi,raw=True)] for _ in mid])
 K=[mid[i]-offset[i][0]+spread[i][0] for i in range(len(mid))]
 assert all(box[i].lo<K[i].lo<=K[i].hi<box[i].hi for i in range(len(mid)))
 # Tighten once to the certified Krawczyk image, which contains the root.
 if stationary:a,r,h=K
 else:a=1/Iv(3).sqrt().sqrt();r,h=K
 O=pencil(a,r,h)
 result={'variables':names,'initial_box':[x.encoded() for x in box],'root_enclosure':[x.encoded() for x in K],
 'contraction_norm_bound':Iv(eta,eta,raw=True).encoded(),'strict_inclusion':True,'epsilon_interval':(r/4).encoded()}
 if stationary:
  AD=pencil(Ad.variable(a,0),Ad.variable(r,1),Ad.variable(h,2));F,G=AD['F'],AD['G']
  J=[[F.g[1],F.g[2]],[G.g[1],G.g[2]]];hp=-F.g[0]/F.g[2];v=[Iv(1),Iv(0),hp]
  rhs=[[-sum(v[i]*X.h[i][j]*v[j] for i in range(3) for j in range(3))] for X in [F,G]]
  rpp=mm(inv2(J),rhs)[0][0];assert rpp.hi<0
  result['r_second_derivative_interval']=rpp.encoded()
 return a,r,h,O,result

def reconstruct(O):
 p,q,rho=[O[k] for k in ['p','q','rho']];alpha,beta=O['alpha'],O['beta'];t0,t1=O['t0'],O['t1']
 assert t0.hi<0 and t1.lo>SCALE and alpha.lo>SCALE and beta.lo>SCALE
 R0,R1=O['R0'],O['R1'];K0=madd(eye(2),mscale(R0,-1/beta))
 q1=[[Iv(1),-R0[0][0]/R0[1][0]]];q2raw=[[Iv(1),-R1[0][0]/R1[1][0]]]
 q2=mscale(q2raw,(-p/(1-p))/mm(q2raw,K0)[0][0]);q3=mscale(madd(mscale(q1,p),mscale(q2,q)),-1/rho)
 Q=[q1[0],q2[0],q3[0]]
 def T(c):return [[1-rho*c/p,Iv(0),rho*c/p],[Iv(0),1-rho*(1-c)/q,rho*(1-c)/q],[c,1-c,Iv(0)]]
 U=T(-t0/(t1-t0));V=T((1-t0)/(t1-t0))
 aug=[[Iv(1),*row] for row in Q];augI=inv3(aug);axes=[[1,0],[-1,0],[0,1],[0,-1]];P=[]
 for ax in axes:
  vv=mscale(mm([ax],O['C0']),Iv('0.5'))[0];P.append(mm([[Iv(1),*vv]],augI)[0])
 # The contact equation proves P[1][0]=0 exactly. The interval must contain it.
 assert P[1][0].contains_zero()
 strictP=min(x.lo for i,row in enumerate(P) for j,x in enumerate(row) if (i,j)!=(1,0));assert strictP>0
 qslack=min(SCALE-x.abs_upper() for i,row in enumerate(Q) for j,x in enumerate(row) if (i,j)!=(0,0));assert qslack>0
 uvslack=min(x.lo for Tm in [U,V] for i,row in enumerate(Tm) for j,x in enumerate(row) if (i,j) not in [(0,1),(1,0),(2,2)]);assert uvslack>0
 return P,Q,U,V,{'strict_preparation_lower_bound':Iv(strictP,strictP,raw=True).encoded(),'strict_readout_slack_lower_bound':Iv(qslack,qslack,raw=True).encoded(),'positive_transition_lower_bound':Iv(uvslack,uvslack,raw=True).encoded()}

def jacobian(P,Q,U,V):
 J=[[Iv(0) for _ in range(37)] for _ in range(24)]
 for g,T in enumerate([eye(3),U,V]):
  TQ=mm(T,Q);PT=mm(P,T)
  for i in range(4):
   for c in range(2):
    row=J[6*i+2*g+c]
    for j in range(3):row[3*i+j]=TQ[j][c]/2;row[12+2*j+c]=PT[i][j]/2
    if g:
     start=18 if g==1 else 27
     for j in range(3):
      for k in range(3):row[start+3*j+k]=P[i][j]*Q[k][c]/2
 return J

def local_certificate(P,Q,U,V):
 J=jacobian(P,Q,U,V);E=[[Iv(0) for _ in range(37)] for _ in range(10)]
 for i in range(4):
  for j in range(3):E[i][3*i+j]=Iv(1)
 for i in range(3):
  for j in range(3):E[4+i][18+3*i+j]=Iv(1);E[7+i][27+3*i+j]=Iv(1)
 signs=[[1,0,-1,-1,-1,-1],[-1,0,1,1,1,1],[-1,1,-1,1,-1,1],[1,-1,1,-1,1,-1]]
 A=[];labels=[]
 for i in range(4):
  for j in range(6):
   sign=signs[i][j]
   if sign:
    g=[-sign*x for x in J[6*i+j]];g[-1]=Iv(1);A.append(g);labels.append(f'error:{i}:{j}:{sign}')
 for idx in [3,19,21,26,28,30,35]:
  A.append([Iv(int(k==idx)) for k in range(37)]);labels.append(f'lower:{idx}')
 A.append([Iv(-int(k==12)) for k in range(37)]);labels.append('upper:12')
 assert len(A)==30
 M=transpose(A+E);Mn=numeric(M);n=30
 lp=linprog(np.r_[np.zeros(40),-1],A_ub=np.c_[-np.eye(n),np.zeros((n,10)),np.ones(n)],b_ub=np.zeros(n),
   A_eq=np.c_[Mn,np.zeros(37)],b_eq=np.eye(37)[-1],bounds=[(0,None)]*n+[(None,None)]*11,method='highs')
 assert lp.success
 y=[Iv(str(x)).midpoint() for x in lp.x[:40]]
 # Choose an invertible set of 37 columns; all remaining multipliers stay fixed.
 _,_,piv=qr(Mn,pivoting=True,mode='economic');cols=[int(x) for x in piv[:37]]
 B=[[row[j] for j in cols] for row in M];C=proposed_inverse(B)
 eta=norm_upper(madd(eye(37),mscale(mm(C,B),-1)));assert eta<SCALE
 residual=madd([[Iv(int(i==36))] for i in range(37)],mscale(mm(M,[[x] for x in y]),-1))
 res=norm_upper(residual);cn=norm_upper(C)
 correction=Iv(cn,cn,raw=True)*Iv(res,res,raw=True)/(1-Iv(eta,eta,raw=True))
 minmu=min(x.lo for x in y[:30]);assert minmu>correction.hi
 return {'verdict':'strict local minimum in unrestricted 37-variable epigraph problem',
  'active_inequality_count':30,'equality_count':10,'selected_columns':cols,'active_labels':labels,
  'approximate_multipliers':[x.encoded() for x in y],
  'inverse_residual_norm_upper_bound':Iv(eta,eta,raw=True).encoded(),
  'multiplier_correction_norm_upper_bound':correction.encoded(),
  'strict_multiplier_lower_bound':Iv(minmu-correction.hi,minmu-correction.hi,raw=True).encoded(),
  'rank_certificate':'selected 37 by 37 matrix invertible because ||I-CB||_infinity<1'}

def arithmetic_checks():
 count=0
 for n in [-17,-3,-1,0,2,7,19]:
  for d in [3,11,29]:
   f=Fraction(n,d);x=Iv(str(f))
   for m in [-5,1,13]:
    g=Fraction(m,7);y=Iv(str(g))
    for z,v in [(x+y,f+g),(x-y,f-g),(x*y,f*g),(x/y,f/g)]:
     assert Fraction(z.lo,SCALE)<=v<=Fraction(z.hi,SCALE);count+=1
   y=(x*x+1).sqrt();assert y.lo*y.lo<=((x*x+1).lo*SCALE) and y.hi*y.hi>=((x*x+1).hi*SCALE);count+=1
 # Exact second derivatives of x*y+1/x+sqrt(y), at x=2,y=4.
 x=Ad.variable(Iv(2),0);y=Ad.variable(Iv(4),1);z=x*y+1/x+y.sqrt()
 for zc,exact in [(z.v,Fraction(21,2)),(z.g[0],Fraction(15,4)),(z.g[1],Fraction(9,4)),(z.h[0][0],Fraction(1,4)),(z.h[0][1],Fraction(1)),(z.h[1][1],Fraction(-1,32))]:
  assert Fraction(zc.lo,SCALE)<=exact<=Fraction(zc.hi,SCALE);count+=1
 return count

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);args=ap.parse_args()
 root=Path(__file__).resolve().parents[1];source=json.loads((root/'computations/branch-001/results.json').read_text())
 checks=arithmetic_checks();cases=[]
 for name,rec,stationary in [('balanced',source['cases'][3],False),('stationary_design',source['stationary_design_candidate'],True)]:
  a,r,h,O,rc=root_certificate(rec,stationary);assert h.lo>0 and (r-h).lo>0
  P,Q,U,V,slacks=reconstruct(O);lc=local_certificate(P,Q,U,V)
  row={'name':name,'root_certificate':rc,'a_interval':a.encoded(),'b_interval':O['b'].encoded(),'r_interval':r.encoded(),'h_interval':h.encoded(),'feasibility_slacks':slacks,'local_certificate':lc}
  cases.append(row)
  print(json.dumps({'name':name,'epsilon':(r/4).floats(),'positive_multiplier_bound':Iv(int(lc['strict_multiplier_lower_bound']['lo_numerator']),int(lc['strict_multiplier_lower_bound']['hi_numerator']),raw=True).floats(),'strict_root_inclusion':True}),flush=True)
 Path(args.output).write_text(json.dumps({'status':'integer interval certificates completed; exact reconstruction and local-optimality lemmas are separate proof leaves','scale':str(SCALE),'arithmetic_check_count':checks,'cases':cases,
 'non_claims':['No global minimax optimality is certified.','The asymmetric certified local branch peak does not prove that the global design optimum is asymmetric.']},indent=2)+'\n')
if __name__=='__main__':main()
