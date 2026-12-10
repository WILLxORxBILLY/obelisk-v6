"""Standard-library exact interval/reconstruction subset of pinned BM-007 code.

The named classes/functions below are copied byte-for-byte from their Python
source nodes. No floating-point proposal function or numerical solver is used.
The main replay checks the source-node identity as part of its provenance.
"""
import math
from fractions import Fraction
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
