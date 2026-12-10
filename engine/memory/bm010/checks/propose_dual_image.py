"""Numerical multiplier proposal for the exact preparation/readout dual center."""
import argparse,json,sys
from pathlib import Path
import numpy as np
from scipy.linalg import qr
from scipy.optimize import linprog
sys.dont_write_bytecode=True
root=Path(__file__).resolve().parents[1];sys.path.insert(0,str(root/'inputs'))
import bm7_interval as c
def dec(v):return c.Iv(int(v['lo_numerator']),int(v['hi_numerator']),raw=True)
rec=json.loads((root/'inputs/bm7-local-certificate.json').read_text())['cases'][1]
O=c.pencil(*[dec(rec[k+'_interval']) for k in ['a','r','h']]);P,Q,U,V,_=c.reconstruct(O)
P,Q,U,V=map(c.numeric,[P,Q,U,V])
pi=(P[0]+P[1])/2
Ps=np.array([pi*(1+sign*Q[:,ax]) for ax in range(2) for sign in [1,-1]])
Qs=np.column_stack([(P[2*ax]-P[2*ax+1])/(2*pi) for ax in range(2)])
U,V=U.T*pi[None,:]/pi[:,None],V.T*pi[None,:]/pi[:,None]
P,Q=Ps,Qs;QA=U@Q;QB=V@Q
DUAL_SIGNS=[[1,-1,-1,-1,-1,-1],[-1,1,1,1,1,1],[0,1,-1,1,-1,1],[0,-1,1,-1,1,-1]]
DUAL_LABELS=[f'error:{i}:{j}:{z}' for i,row in enumerate(DUAL_SIGNS) for j,z in enumerate(row) if z]
assert len(DUAL_LABELS)==22
x=np.r_[P.ravel(),Q.ravel(),QA.ravel(),QB.ravel(),float(rec['r_interval']['hi_numerator'])/10**85/4]
area=np.linalg.det(np.c_[np.ones(3),Q])
sgn=1 if area>0 else -1
H=np.zeros((31,31,30));A=[];labels=[];linear=[];constants=[]
def add_prob(i,j,sg):
 k=len(A);g,col=divmod(j,2);start=[12,18,24][g];Hg=H[:,:,k]
 for l in range(3):
  a,b=3*i+l,start+2*l+col;Hg[a,b]=Hg[b,a]=-sg/2
 lin=np.zeros(31);lin[-1]=1
 A.append(Hg@x+lin);linear.append(lin);constants.append(0);labels.append(f'error:{i}:{j}:{sg}')
for lab in DUAL_LABELS:
 _,i,j,sg=lab.split(':');add_prob(int(i),int(j),int(sg))
lin=np.zeros(31);lin[3]=1;A.append(lin);linear.append(lin);constants.append(0);labels.append('P:1:0')
for start,name in [(18,'A'),(24,'B')]:
 for row,missing in [(0,1),(1,0),(2,2)]:
  k=len(A);Hg=H[:,:,k];j,l=[v for v in range(3) if v!=missing]
  # (j,l) order must be cyclic with missing for positive barycentric numerator.
  j,l=(missing+1)%3,(missing+2)%3
  qa,qb,w=12+2*j,12+2*l,start+2*row
  for aa,bb in [(qa,qb),(qb,w),(w,qa)]:
   Hg[aa,bb+1]+=sgn;Hg[bb+1,aa]+=sgn
   Hg[aa+1,bb]-=sgn;Hg[bb,aa+1]-=sgn
  A.append(Hg@x);linear.append(np.zeros(31));constants.append(0);labels.append(f'area:{name}:{row}:{missing}')
lin=np.zeros(31);lin[12]=-1;A.append(lin);linear.append(lin);constants.append(1);labels.append('Q:0:0:upper')
assert len(A)==30
A=np.array(A);E=np.zeros((4,31))
for i in range(4):E[i,3*i:3*i+3]=1
M=np.r_[A,E].T;_,_,piv=qr(M,pivoting=True,mode='economic');cols=piv[:31].tolist();B=M[:,cols];inv=np.linalg.inv(B);absi=np.abs(inv)
pairs=[(i,j) for i in range(31) for j in range(i+1,31) if np.any(H[i,j])]
def attempt(rho):
 rad=np.full(31,rho);rad[-1]=0
 dA=np.einsum('ijk,j->ki',np.abs(H),rad)/2
 D=np.c_[dA.T,np.zeros((31,4))];L=absi@D[:,cols]
 spectral=float(max(abs(np.linalg.eigvals(L))))
 row={'rho':rho,'spectral_radius':spectral}
 if spectral>=1:return row
 Binv=np.linalg.solve(np.eye(31)-L,absi)
 Rh=np.zeros((31,len(pairs)))
 for k,(i,j) in enumerate(pairs):Rh[i,k]=rad[j]/2;Rh[j,k]=rad[i]/2
 n=35+len(pairs);rows=[]
 for k,(i,j) in enumerate(pairs):
  for sg in [-1,1]:
   rr=np.zeros(n);rr[:30]=sg*H[i,j];rr[34+k]=-1;rows.append(rr)
 for i in range(30):
  rr=np.zeros(n);rr[i]=-1;rr[-1]=1
  if i in cols:rr[34:-1]+=Binv[cols.index(i)]@Rh
  rows.append(rr)
 eq=np.zeros((31,n));eq[:,:34]=M;obj=np.zeros(n);obj[-1]=-1
 lp=linprog(obj,A_ub=np.array(rows),b_ub=np.zeros(len(rows)),A_eq=eq,b_eq=np.eye(31)[-1],
  bounds=[(0,None)]*30+[(None,None)]*4+[(0,None)]*len(pairs)+[(None,None)],method='highs')
 row.update(success=bool(lp.success),status=int(lp.status),message=lp.message)
 if lp.success:row.update(margin=float(lp.x[-1]),multipliers=lp.x[:34].tolist())
 return row
results=[]
for rho in [0.001]:
 z=attempt(rho);results.append(z);print(json.dumps({k:v for k,v in z.items() if k not in ['multipliers','message']}),flush=True)
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);args=ap.parse_args()
Path(args.output).write_text(json.dumps({'status':'floating-point sufficient test in quadratic image chart only',
 'coordinates':'P(12),Q(6),UQ(6),VQ(6),epsilon','signed_triangle_area':float(area),'active_labels':labels,'selected_columns':cols,
 'center':x.tolist(),'results':results,'non_claims':['No exact larger neighborhood or global optimum is certified.']},indent=2)+'\n')
