"""Numerical proposals only; branch_interval.inspect supplies exact verification."""
from fractions import Fraction as F
import mpmath as mp
import branch_interval as v
mp.mp.dps=70
I=mp.eye(2)
def tr(A):return A[0,0]+A[1,1]
def equations(a,r,h):
 b=1/(mp.sqrt(3)*a)
 C0=mp.matrix([[1+r,h],[-r,1+r]])
 CA=mp.matrix([[a-r,-r],[-r,-a+r]]);CB=mp.matrix([[-r,b-r],[b-r,r]])
 LA=C0**-1*CA;LB=C0**-1*CB;D=LB-LA;R=I-LA
 dd=mp.det(D);ee=tr(R*D)-tr(R)*tr(D);ff=mp.det(R);disc=mp.sqrt(ee*ee-4*dd*ff)
 t0=(-ee+disc)/(2*dd);t1=(-ee-disc)/(2*dd)
 R0=R-t0*D;R1=R-t1*D;alpha,beta=tr(R1),tr(R0)
 return tr(R0*R1)-1,beta*C0[0,0]-(C0*R0)[0,0]-2*(beta-1)/(alpha-1)
def propose(left,right):
 left,right=F(left),F(right);middle=(left+right)/2;width=(right-left)/2
 a=mp.mpf(middle.numerator)/middle.denominator
 rr,hh=mp.findroot(lambda r,h:equations(a,r,h),(mp.mpf('.019435'),mp.mpf('.01725')),tol=mp.mpf('1e-61'),maxsteps=30)
 mid=[v.point(mp.nstr(z,65)) for z in [rr,hh]];am=v.point(str(middle));A=v.interval(str(left),str(right))
 J=v.jac(v.equations(am,mid));Jm=mp.matrix([[mp.mpf(x.lo+x.hi)/(2*v.S) for x in row] for row in J]);C=Jm**-1
 C=[[v.point(mp.nstr(C[i,j],65)).encoded() for j in range(2)] for i in range(2)]
 radii=[v.point(str(F('0.02')*width+F('1e-25'))),v.point(str(F('0.3')*width+F('1e-25')))]
 return {'parameter_interval':A.encoded(),'parameter_midpoint':am.encoded(),'root_midpoint':[z.encoded() for z in mid],
  'root_radii':[z.encoded() for z in radii],'rational_preconditioner':C}
