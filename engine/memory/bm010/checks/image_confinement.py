"""Rigorous coarse global image boxes via fixed intertwining equations."""
import argparse,json,sys
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
sys.dont_write_bytecode=True
root=Path(__file__).resolve().parents[1];sys.path.insert(0,str(root/'inputs'))
import bm7_interval as c
I=c.Iv;S=c.SCALE
def dec(v):return I(int(v['lo_numerator']),int(v['hi_numerator']),raw=True)
def up(v):return I(v.hi,v.hi,raw=True)
def lo(v):return I(v.lo,v.lo,raw=True)
def ab(v):return I(v.abs_upper(),v.abs_upper(),raw=True)
def iv(a,b):return I(I(a).lo,I(b).hi,raw=True)
def intersect(a,b):return I(max(a.lo,b.lo),min(a.hi,b.hi),raw=True)
def point(z):return I(str(z)).midpoint()
def maxup(vals):return I(max(z.hi for z in vals),max(z.hi for z in vals),raw=True)
data=json.loads((root/'computations/asymmetric-contact-001/results.json').read_text())['constants']
def bound(k):return I(I(data[k]['lo']).lo,I(data[k]['hi']).hi,raw=True)
R,astr,bstr=bound('R'),bound('a'),bound('b');H,J,K,leak,Mmean,Nmean=[up(bound(k)) for k in ['gate_deficit_budget','identity_diagonal_deficit_budget','identity_skew_sum_bound','kappa','initial_mean_bound','initial_pair_midpoint_half_difference']]
gate=json.loads((root/'computations/gate-confinement-001/results.json').read_text())['steps'][-1]
aa,bb,cc=[[dec(z) for z in gate[key]] for key in ['a','b','c']]
Tboxes=[]
for a,b,z in zip(aa,bb,cc):
 Tboxes.append([[1-a-iv(0,leak),iv(0,leak),a],[iv(0,leak),1-b-iv(0,leak),b],[z,1-z-iv(0,leak),iv(0,leak)]])
rec=json.loads((root/'inputs/bm7-local-certificate.json').read_text())['cases'][1]
O=c.pencil(*[dec(rec[k+'_interval']) for k in ['a','r','h']]);P0,Q0,U0,V0,_=c.reconstruct(O)
pi=[(P0[0][j]+P0[1][j])/2 for j in range(3)]
Pd=[[pi[j]*(1+sign*Q0[j][ax]) for j in range(3)] for ax in range(2) for sign in [1,-1]]
Qd=[[(P0[2*ax][j]-P0[2*ax+1][j])/(2*pi[j]) for ax in range(2)] for j in range(3)]
Ud,Vd=[[[pi[k]*T[k][j]/pi[j] for k in range(3)] for j in range(3)] for T in [U0,V0]]
out=[]
for sign,name,Ps,Qs,Us,Vs in [(1,'original',P0,Q0,U0,V0),(-1,'dual',Pd,Qd,Ud,Vd)]:
 C0=[[1+R-iv(0,J),sign*iv(R-K,R)],[-sign*iv(R-K,R),1+R-iv(0,J)]]
 da,db=astr-R,bstr-R;Cg=[[[da+iv(0,H),-R+iv(0,H)],[-R+iv(0,H),-da-iv(0,H)]],
            [[-R+iv(0,H),db+iv(0,H)],[db+iv(0,H),R-iv(0,H)]]]
 L=[c.mm(c.inv2(C0),M) for M in Cg]
 C0s=c.mm([[Ps[0][j]-Ps[1][j] for j in range(3)],[Ps[2][j]-Ps[3][j] for j in range(3)]],Qs)
 Ls=[c.mm(c.inv2(C0s),c.mm([[Ps[0][j]-Ps[1][j] for j in range(3)],[Ps[2][j]-Ps[3][j] for j in range(3)]],c.mm(T,Qs))) for T in [Us,Vs]]
 deltaL=[c.madd(A,c.mscale(B,-1)) for A,B in zip(L,Ls)]
 translations=[[up(H/4+Mmean*maxup([ab(Lg[k][j]) for k in range(2)])) for j in range(2)] for Lg in L]
 Astar=[];const=[];coeff=[]
 free=[1,2,3,4,5]
 for g,Ts in enumerate([Us,Vs]):
  for i in range(3):
   da,db,dc=aa[g]-Ts[0][2],bb[g]-Ts[1][2],cc[g]-Ts[2][0]
   if i==0:pars=(da,iv(0,leak));diffs=([Qs[2][j]-Qs[0][j] for j in range(2)],[Qs[1][j]-Qs[0][j] for j in range(2)])
   elif i==1:pars=(db,iv(0,leak));diffs=([Qs[2][j]-Qs[1][j] for j in range(2)],[Qs[0][j]-Qs[1][j] for j in range(2)])
   else:pars=(dc,iv(0,leak));diffs=([Qs[0][j]-Qs[1][j] for j in range(2)],[Qs[2][j]-Qs[1][j] for j in range(2)])
   for j in range(2):
    row=[I(0) for _ in range(6)]
    for k in range(3):row[2*k+j]+=Ts[i][k]
    for k in range(2):row[2*i+k]-=Ls[g][k][j]
    Astar.append([row[k] for k in free])
    dz=pars[0]*diffs[0][j]+pars[1]*diffs[1][j]
    base=-dz+sum(Qs[i][k]*deltaL[g][k][j] for k in range(2))
    const.append(up(ab(base)+translations[g][j]))
    rr=[I(0) for _ in range(6)]
    for k in range(3):rr[2*k+j]+=ab(Tboxes[g][i][k]-Ts[i][k])
    for k in range(2):rr[2*i+k]+=ab(deltaL[g][k][j])
    coeff.append([rr[k] for k in free])
 An=c.numeric(Astar);cn=np.array([z.hi/S for z in const]);weights=[];residuals=[];bvec=[];N=[]
 for j in range(5):
  lp=linprog(np.r_[np.zeros(12),cn],A_ub=np.r_[np.c_[np.eye(12),-np.eye(12)],np.c_[-np.eye(12),-np.eye(12)]],b_ub=np.zeros(24),
    A_eq=np.c_[An.T,np.zeros((5,12))],b_eq=np.eye(5)[j],bounds=[(None,None)]*12+[(0,None)]*12,method='highs')
  assert lp.success;w=[point(z) for z in lp.x[:12]];weights.append(w)
  residual=[I(int(i==j))-sum(w[k]*Astar[k][i] for k in range(12)) for i in range(5)];residuals.append(residual)
  bvec.append(up(sum(ab(w[k])*const[k] for k in range(12))))
  N.append([up(ab(residual[i])+sum(ab(w[k])*coeff[k][i] for k in range(12))) for i in range(5)])
 eb=[I(2) for _ in range(5)];sequence=[]
 for _ in range(12):
  proposed=[up(bvec[j]+sum(N[j][k]*eb[k] for k in range(5))) for j in range(5)]
  eb=[min(a,b,key=lambda z:z.hi) for a,b in zip(eb,proposed)];sequence.append([z.hi/S for z in eb])
 Eflat=[I(0),*eb];Ebox=[Eflat[2*j:2*j+2] for j in range(3)]
 aug=[[I(1),*row] for row in Qs];augI=c.inv3(aug);pistar=[augI[0][j] for j in range(3)]
 ells=[[augI[1][j],augI[2][j]] for j in range(3)]
 ell=ells[0];eqerr=maxup([sum(ab(ell[k])*Ebox[j][k] for k in range(2)) for j in range(3)])
 deltaCI=c.madd(C0,c.mscale(C0s,-1))
 observed=ab(sum(deltaCI[0][j]*ell[j]/2 for j in range(2)))+(Mmean+Nmean)*maxup([ab(z) for z in ell])
 alphalo=lo(1-(up(observed)+eqerr)/lo(pistar[0]));assert alphalo.lo>0
 alpha=iv(alphalo,1);Qbox=[[intersect(alpha*Qs[i][j]+iv(-Ebox[i][j],Ebox[i][j]),iv(-1,1)) for j in range(2)] for i in range(3)]
 Pbox=[]
 for i in range(4):
  ax=i//2;sg=1 if i%2==0 else -1;row=[]
  for j in range(3):
   ell=ells[j];meanerr=up((Mmean+Nmean)*maxup([ab(z) for z in ell]));dobs=sg*sum(deltaCI[ax][k]*ell[k]/2 for k in range(2))+iv(-meanerr,meanerr)
   eavg=maxup([sum(ab(ell[k])*Ebox[l][k] for k in range(2)) for l in range(3)])
   val=pistar[j]+(Ps[i][j]-pistar[j]+dobs+iv(-eavg,eavg))/alpha
   row.append(intersect(val,iv(0,1)))
  Pbox.append(row)
 images=[];stars=[c.mm(Us,Qs),c.mm(Vs,Qs)]
 for g in range(2):
  img=[]
  for i in range(3):
   row=[]
   for j in range(2):
    estr=up(sum(Ebox[i][k]*ab(L[g][k][j]) for k in range(2))+translations[g][j])
    val=alpha*stars[g][i][j]+alpha*sum(Qs[i][k]*deltaL[g][k][j] for k in range(2))+iv(-estr,estr)
    row.append(intersect(val,iv(-1,1)))
   img.append(row)
  images.append(img)
 boxes=[z for M in [Pbox,Qbox,*images] for row in M for z in row];centers=[z for M in [Ps,Qs,*stars] for row in M for z in row]
 radii=[ab(x-y) for x,y in zip(boxes,centers)]
 out.append({'orientation':name,'rational_weight_rows':[[z.encoded() for z in row] for row in weights],
  'linear_residual_bounds':[[ab(z).encoded() for z in row] for row in residuals],'E_iteration_sequence':sequence,
  'E_bounds':[z.encoded() for z in Eflat],'alpha_interval':alpha.encoded(),'coordinate_boxes':[z.encoded() for z in boxes],
  'center_intervals':[z.encoded() for z in centers],'coordinate_radius_bounds':[z.encoded() for z in radii]})
 print(json.dumps({'orientation':name,'alpha':alpha.floats(),'E_bounds':[z.hi/S for z in Eflat],
   'max_radius':max(z.hi for z in radii)/S,'P_max_radius':max(z.hi for z in radii[:12])/S,'Q_max_radius':max(z.hi for z in radii[12:18])/S}),flush=True)
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);args=ap.parse_args()
Path(args.output).write_text(json.dumps({'status':'rigorous finite interval global confinement, dependent on the analytic lemmas',
 'normalization':'proved latent permutation and overall signed-preparation/readout inversion; two identity-skew orientations retained','cases':out,
 'non_claims':['These coarse boxes are not yet exclusion boxes.','No global minimax lower bound is certified by confinement alone.']},indent=2)+'\n')
