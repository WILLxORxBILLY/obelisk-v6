"""Bounded numerical capacity discrimination in the exact centered-face core."""
import argparse,json
from pathlib import Path
import numpy as np
root=Path(__file__).resolve().parents[1]
rec=json.loads((root/'inputs/bm7-local-certificate.json').read_text())['cases'][0]
def num(z):return (int(z['lo_numerator'])+int(z['hi_numerator']))/(2*10**z['denominator_power'])
s=num(rec['a_interval']);rstar=num(rec['r_interval']);r0=(4*s+1-np.sqrt(4*s*s+8*s+7))/6
def model(r,h,k):
 C0=np.array([[1+r,h],[-k,1+r]]);d=s-r
 CA=np.array([[d,-r],[-r,-d]]);CB=np.array([[-r,d],[d,r]])
 LA=np.linalg.solve(C0,CA);LB=np.linalg.solve(C0,CB);B=LB-LA;RA=np.eye(2)-LA
 a=np.linalg.det(B);b=np.trace(RA@B)-np.trace(RA)*np.trace(B);c=np.linalg.det(RA)
 ts=sorted(np.roots([a,b,c]));t0,t1=ts
 R0=RA-t0*B;R1=RA-t1*B;beta=np.trace(R0);alpha=np.trace(R1)
 rho=1/(1+1/(alpha-1)+1/(beta-1));p=rho/(alpha-1);q=rho/(beta-1);pi=np.array([p,q,rho])
 q1=np.array([1,-R0[0,0]/R0[1,0]]);q2raw=np.array([1,-R1[0,0]/R1[1,0]])
 K0=np.eye(2)-R0/beta;q2=q2raw*(-p/(1-p))/(q2raw@K0)[0];q3=-(p*q1+q*q2)/rho
 Q=np.array([q1,q2,q3]);aug=np.c_[np.ones(3),Q];W=C0@np.linalg.inv(aug)[1:,:]
 def T(c):return np.array([[1-rho*c/p,0,rho*c/p],[0,1-rho*(1-c)/q,rho*(1-c)/q],[c,1-c,0]])
 U=T(-t0/(t1-t0));V=T((1-t0)/(t1-t0))
 demand=.5*np.abs(W)/pi[None,:];read=np.abs(Q)
 return {'capacity_excess':float(demand.max()*read.max()-1),'prep_contact':np.unravel_index(demand.argmax(),demand.shape),
  'read_contact':np.unravel_index(read.argmax(),read.shape),'gate_min':float(min(U.min(),V.min())),
  'pi':pi.tolist(),'Q':Q.tolist(),'F_residual':float(np.trace(R0@R1)-1),
  'intertwining_residual':float(max(np.abs(U@Q-Q@LA).max(),np.abs(V@Q-Q@LB).max()))}
rows=[]
for f in [0,.25,.5,.75,1]:
 r=r0+f*(rstar-r0);t=1+r;L=s-2*r;Delta=((1+r)**2+r*r)/2-L*L;low=r-max(0,2*Delta/r)
 samples=[]
 for j in range(17):
  k=low+(r-low)*j/16
  co=[L*L-2*k*k,2*k*(L*L-2*t*t),L*L*(k*k+4*t*t)-2*t**4]
  roots=np.roots(co)
  hs=[float(h.real) for h in roots if abs(h.imag)<1e-10 and low-1e-9<=h.real<=r+1e-9]
  for h in hs:
   z=model(r,h,k);z.update(h=h,k=k,index=j);samples.append(z)
 row={'r_fraction':f,'r':r,'k_lower':low,'samples':samples}
 rows.append(row)
 print(json.dumps({'r_fraction':f,'samples':len(samples),'minimum_capacity_excess':min((z['capacity_excess'] for z in samples),default=None),
  'minimizer_k_index':min(samples,key=lambda z:z['capacity_excess'])['index'] if samples else None}),flush=True)
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);args=ap.parse_args()
Path(args.output).write_text(json.dumps({'status':'floating-point bounded core discriminator','r0':r0,'rstar':rstar,'rows':rows,
 'non_claims':['No global or continuum nonexistence follows from these samples.','The core assumes exact centering, support and gated saturation.']},indent=2,default=lambda x:int(x))+'\n')
