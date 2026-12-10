"""Bounded exact-dual LP contraction and subdivision of global image boxes."""
import argparse,json,time,math
from pathlib import Path
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix,hstack,vstack

ROOT=Path(__file__).resolve().parents[1];G=10**15;DW=10**15
def floorf(x):return x.numerator//x.denominator
def ceilf(x):return -((-x.numerator)//x.denominator)
def enc_iv(v):return F(int(v['lo_numerator']),10**v['denominator_power']),F(int(v['hi_numerator']),10**v['denominator_power'])
def addp(a,b,scale=F(1)):
 d=a.copy()
 for k,v in b.items():d[k]=d.get(k,F(0))+scale*v
 return {k:v for k,v in d.items() if v}
def cross(aa,bb):return {tuple(sorted((aa,bb+1))):F(1),tuple(sorted((aa+1,bb))):F(-1)}
def numerator(row,missing,start):
 qa,qb,w=12+2*((missing+1)%3),12+2*((missing+2)%3),start+2*row
 z={}
 for a,b in [(qa,qb),(qb,w),(w,qa)]:z=addp(z,cross(a,b),F(-1))
 return z
AREA=addp(addp(cross(12,14),cross(14,16)),cross(16,12));AREA={k:-v for k,v in AREA.items()}
NUMS=[[numerator(i,j,start) for i in range(3) for j in range(3)] for start in [18,24]]
MONOS=set()
for i in range(12):
 for j in range(12,30):MONOS.add((i,j))
for p in [AREA,*NUMS[0],*NUMS[1]]:MONOS.update(p)
MONOS=sorted(MONOS);MI={p:30+k for k,p in enumerate(MONOS)};AUX=30+len(MONOS);NV=AUX+8
src=json.loads((ROOT/'computations/asymmetric-contact-001/results.json').read_text())['constants']
CB={k:(F(v['lo']),F(v['hi'])) for k,v in src.items()}
gate=json.loads((ROOT/'computations/gate-confinement-001/results.json').read_text())['steps'][-1]
ABCS={k:[enc_iv(v) for v in gate[k]] for k in ['a','b','c']}
ETAS=[enc_iv(v)[1] for v in gate['pi_deviation_bounds']]
initial=json.loads((ROOT/'computations/image-confinement-001/results.json').read_text())['cases']
def cr(k,side=1):return CB[k][side]
def linexp(i,g,c):return {MI[tuple(sorted((3*i+j,12+6*g+2*j+c)))]:F(1) for j in range(3)}
def con(k,g,c):return addp(linexp(2*k,g,c),linexp(2*k+1,g,c),F(-1))
def aspoly(p):return {MI[k]:v for k,v in p.items()}
def poly_bounds(poly,box):
 low=F(0);high=F(0)
 for (i,j),coef in poly.items():
  z=[F(a*b,G*G) for a in box[i] for b in box[j]];a,b=min(z),max(z)
  low+=coef*(a if coef>=0 else b);high+=coef*(b if coef>=0 else a)
 return low,high
def merge(a,b,scale=F(1)):return addp(a,b,scale)

class Model:
 def __init__(self,box,orientation):
  self.box=box;self.orientation=orientation;self.rows=[];self.rhs=[];self.eq=[];self.erhs=[]
  self.bounds=[list(z) for z in box]
  for i,j in MONOS:
   z=[a*b for a in box[i] for b in box[j]]
   self.bounds.append([min(z)//G,ceilf(F(max(z),G))])
  self.bounds.extend([[0,ceilf(cr('gate_deficit_budget')*G)]]*8)
  for i,j in MONOS:
   q=MI[(i,j)];l,u=box[i];m,v=box[j]
   self.row({i:F(m,G),j:F(l,G),q:F(-1)},F(l*m,G*G))
   self.row({i:F(v,G),j:F(u,G),q:F(-1)},F(u*v,G*G))
   self.row({i:F(-m,G),j:F(-u,G),q:F(1)},F(-u*m,G*G))
   self.row({i:F(-v,G),j:F(-l,G),q:F(1)},F(-l*v,G*G))
  for i in range(4):
   self.equality({3*i+j:F(1) for j in range(3)},F(1))
   for k in range(12,30):self.equality({**{MI[(3*i+j,k)]:F(1) for j in range(3)},k:F(-1)},F(0))
  alo,ahi=CB['a'];blo,bhi=CB['b'];rlo,rhi=CB['R'];H=cr('gate_deficit_budget');leak=cr('kappa')
  targets=[[[1,0],[0,1]],[[1,0],[0,-1]],[[0,1],[1,0]]]
  for i in range(4):
   ax=i//2;sign=1 if i%2==0 else -1
   for g in range(3):
    for c in range(2):
     k=sign*targets[g][ax][c]
     if g==0:tl=tu=F(k,2)
     else:
      slo,shi=CB['a' if g==1 else 'b']
      if k>=0:tl,tu=k*slo/2,k*shi/2
      else:tl,tu=k*shi/2,k*slo/2
     e=linexp(i,g,c);self.row(e,tu+rhi/2);self.row({j:-v for j,v in e.items()},-tl+rhi/2)
  # Shared gated contrast deficit and pair-mean budgets.
  sums={}
  for g in [1,2]:
   for ax in range(2):
    for c in range(2):sums=merge(sums,con(ax,g,c),F(-1 if (ax,c)==(1,1) else 1))
  self.row(sums,H+2*(ahi+bhi)-8*rlo)
  k=0
  for g in [1,2]:
   for ax in range(2):
    for c in range(2):
     e=merge(linexp(2*ax,g,c),linexp(2*ax+1,g,c));self.row({**e,AUX+k:F(-1)},F(0))
     self.row({**{j:-v for j,v in e.items()},AUX+k:F(-1)},F(0));k+=1
  self.row({AUX+k:F(1) for k in range(8)},H)
  for name,sgs in [('initial_mean_bound',[1,1,1,1]),('initial_pair_midpoint_half_difference',[1,1,-1,-1])]:
   expr=[]
   for c in range(2):
    e={}
    for i in range(4):e=merge(e,linexp(i,0,c),F(sgs[i]))
    expr.append(e)
   for sx in [-1,1]:
    for sy in [-1,1]:self.row(merge({j:sx*v for j,v in expr[0].items()},expr[1],F(sy)),4*cr(name))
  # Identity contrast intervals and joint diagonal budget.
  lowdiag=1+rlo-cr('identity_diagonal_deficit_budget');updiag=1+rhi
  for ax in range(2):
   e=con(ax,0,ax);self.row(e,updiag);self.row({j:-v for j,v in e.items()},-lowdiag)
  e=merge(con(0,0,0),con(1,0,1));self.row({j:-v for j,v in e.items()},-2*(1+rlo)+cr('identity_diagonal_deficit_budget'))
  for ax,c,sg in [(0,1,orientation),(1,0,-orientation)]:
   e={j:sg*v for j,v in con(ax,0,c).items()};self.row(e,rhi);self.row({j:-v for j,v in e.items()},-cr('identity_offdiagonal_magnitude_lower',0))
  # Average preparation and pair-midpoint bounds.
  for j in range(3):
   e={3*i+j:F(1) for i in range(4)};self.row(e,4*(F(1,3)+ETAS[j]));self.row({k:-v for k,v in e.items()},-4*(F(1,3)-ETAS[j]))
  for mask in range(8):
   e={}
   for j in range(3):
    sg=1 if mask>>j&1 else -1
    for i in range(4):e[3*i+j]=F(sg*(1 if i<2 else -1))
   self.row(e,2*cr('latent_pair_midpoint_difference'))
  # Positive triangle area and all gate-entry bounds.
  ar=aspoly(AREA);al,au=poly_bounds(AREA,box);assert al>0
  self.row(ar,au);self.row({j:-v for j,v in ar.items()},-al)
  smallsum={}
  for g in range(2):
   a,b,c=ABCS['a'][g],ABCS['b'][g],ABCS['c'][g]
   tb=[[(1-a[1]-leak,1-a[0]),(F(0),leak),a],[(F(0),leak),(1-b[1]-leak,1-b[0]),b],[c,(1-c[1]-leak,1-c[0]),(F(0),leak)]]
   diag={}
   for i in range(3):
    for j in range(3):
     nn=aspoly(NUMS[g][3*i+j]);ll,uu=tb[i][j]
     self.row(merge(nn,ar,-uu),F(0));self.row(merge({k:-v for k,v in nn.items()},ar,ll),F(0))
     if i==j:diag=merge(diag,nn)
     if (i,j) in [(0,1),(1,0),(2,2)]:smallsum=merge(smallsum,nn)
   trace=cr('trace_A_bound' if g==0 else 'trace_B_bound')
   self.row(merge(diag,ar,-(1+trace)),F(0));self.row(merge({k:-v for k,v in diag.items()},ar,1-trace),F(0))
  self.row(merge(smallsum,ar,-leak),F(0))
  self.A=self.sparse(self.rows);self.E=self.sparse(self.eq);self.b=np.array(self.rhs,dtype=float)/G;self.d=np.array(self.erhs,dtype=float)/G
  self.fbounds=[(l/G,u/G) for l,u in self.bounds]
 def row(self,row,rhs):
  # Coefficients need not lie exactly on the fixed grid (gate bounds do not).
  # Round each coefficient, and relax the RHS by a certified box error.
  out={};adjust=F(0)
  for j,v in row.items():
   vv=round(v*G);out[j]=int(vv);err=F(vv,G)-v
   adjust+=max(err*F(self.bounds[j][0],G),err*F(self.bounds[j][1],G))
  self.rows.append({j:v for j,v in out.items() if v});self.rhs.append(ceilf((rhs+adjust)*G))
 def equality(self,row,rhs):
  assert all((v*G).denominator==1 for v in row.values()) and (rhs*G).denominator==1
  self.eq.append({j:int(v*G) for j,v in row.items()});self.erhs.append(int(rhs*G))
 def sparse(self,rows):
  rr=[];cc=[];vv=[]
  for i,row in enumerate(rows):
   for j,v in row.items():rr.append(i);cc.append(j);vv.append(v/G)
  return csr_matrix((vv,(rr,cc)),shape=(len(rows),len(self.bounds)))
 def solve(self,obj):
  return linprog(obj,A_ub=self.A,b_ub=self.b,A_eq=self.E,b_eq=self.d,bounds=self.fbounds,method='highs',
   options={'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9})
 def certificate(self,result,obj):
  if not result.success:return None
  w=[max(0,int(round(-float(v)*DW))) for v in result.ineqlin.marginals]
  nu=[int(round(-float(v)*DW)) for v in result.eqlin.marginals]
  coeff=[int(z)*G*DW for z in obj];constant=0
  for weight,row,rhs in zip(w,self.rows,self.rhs):
   if not weight:continue
   constant+=weight*rhs
   for j,a in row.items():coeff[j]+=weight*a
  for weight,row,rhs in zip(nu,self.eq,self.erhs):
   if not weight:continue
   constant+=weight*rhs
   for j,a in row.items():coeff[j]+=weight*a
  numerator=sum(v*(self.bounds[j][0] if v>=0 else self.bounds[j][1]) for j,v in enumerate(coeff))-constant*G
  return {'numerator':str(numerator),'denominator':str(G*G*DW),'objective':[(j,int(v)) for j,v in enumerate(obj) if v],
   'inequality_weights':[(j,str(v)) for j,v in enumerate(w) if v],'equality_weights':[(j,str(v)) for j,v in enumerate(nu) if v]}
 def phase_certificate(self):
  # Common violation variable, with all former equalities relaxed in both signs.
  old=self.bounds;rows=self.rows+self.eq+[{j:-v for j,v in row.items()} for row in self.eq]
  rhs=self.rhs+self.erhs+[-v for v in self.erhs];n=len(old)
  phase=object.__new__(Model);phase.bounds=old+[[0,100*G]];phase.rows=[{**r,n:-G} for r in rows];phase.rhs=rhs;phase.eq=[];phase.erhs=[]
  phase.A=phase.sparse(phase.rows);phase.E=phase.sparse([]);phase.b=np.array(rhs,dtype=float)/G;phase.d=np.empty(0);phase.fbounds=[(l/G,u/G) for l,u in phase.bounds]
  obj=np.zeros(n+1);obj[-1]=1;res=phase.solve(obj);cert=phase.certificate(res,obj)
  return cert

def initial_state():
 roots=[];queue=[]
 for i,case in enumerate(initial):
  box=[[floorf(a*G),ceilf(b*G)] for a,b in map(enc_iv,case['coordinate_boxes'])]
  center=[enc_iv(z) for z in case['center_intervals']]
  exclusion=[[ceilf((b-F(1,1000))*G),floorf((a+F(1,1000))*G)] for a,b in center]
  roots.append({'case':case['orientation'],'box':box,'exclusion':exclusion,'orientation':1 if i==0 else -1})
  queue.append({'id':str(i),'root':i,'box':box,'depth':0})
 return {'schema':'BM10-quadratic-cover-v1','grid':str(G),'dual_grid':str(DW),'roots':roots,'queue':queue,'nodes':[],'next_id':2}
def covered(box,root):return all(l>=a and u<=b for (l,u),(a,b) in zip(box,root['exclusion']))

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);ap.add_argument('--state');ap.add_argument('--seconds',type=float,default=35);ap.add_argument('--max-nodes',type=int,default=4);args=ap.parse_args()
 state=json.loads(Path(args.state).read_text()) if args.state else initial_state();start=time.monotonic();processed=0
 while state['queue'] and processed<args.max_nodes and time.monotonic()-start<args.seconds:
  node=state['queue'].pop(0);root=state['roots'][node['root']];box=[z[:] for z in node['box']];record={**node,'passes':[]};closed=False
  for p in range(4):
   if covered(box,root):record.update(status='covered',final_box=box);closed=True;break
   model=Model(box,root['orientation']);before=[z[:] for z in box];certs=[];infeasible=False
   # All coordinates; the preparation/readout scale contact is visited first.
   order=[12,3,13,*[j for j in range(30) if j not in [12,3,13]]]
   for j in order:
    for sg in [1,-1]:
     obj=np.zeros(len(model.bounds));obj[j]=sg;res=model.solve(obj)
     if not res.success:
      phase=model.phase_certificate()
      if phase and int(phase['numerator'])>0:record.update(status='excluded',exclusion_source_box=before,phase_certificate=phase);infeasible=True;break
      record.setdefault('unproved_lp_failures',[]).append({'pass':p,'coordinate':j,'sign':sg,'status':int(res.status)});continue
     cert=model.certificate(res,obj);lb=int(cert['numerator'])//(G*DW)
     new=max(box[j][0],lb) if sg==1 else min(box[j][1],-lb)
     if (sg==1 and new>box[j][0]) or (sg==-1 and new<box[j][1]):
      box[j][0 if sg==1 else 1]=new;certs.append(cert)
    if infeasible:break
   if infeasible:closed=True;break
   record['passes'].append({'source_box':before,'certificates':certs,'result_box':[z[:] for z in box]})
   if any(l>u for l,u in box):record.update(status='excluded-by-bound-contradiction',final_box=box);closed=True;break
   print(json.dumps({'node':node['id'],'pass':p+1,'max_width':max(u-l for l,u in box)/G,'q0x':[z/G for z in box[12]],'pminusx1':[z/G for z in box[3]],'updates':len(certs)}),flush=True)
   if covered(box,root):record.update(status='covered',final_box=box);closed=True;break
   if time.monotonic()-start>=args.seconds:break
   ratio=max((u-l)/max(1,v-w) for (l,u),(w,v) in zip(box,before))
   if not certs or ratio>.99999:break
  if not closed:
   # Prefer the two response-shape coordinates while they are not yet narrow.
   candidates=[j for j in [12,13] if box[j][1]-box[j][0]>G//3000]
   if not candidates:candidates=list(range(12,18))
   j=max(candidates,key=lambda j:box[j][1]-box[j][0])
   if box[j][1]-box[j][0]<G//100000:candidates=list(range(30));j=max(candidates,key=lambda j:box[j][1]-box[j][0])
   mid=(box[j][0]+box[j][1])//2;left=[z[:] for z in box];right=[z[:] for z in box];left[j][1]=mid;right[j][0]=mid
   children=[]
   for childbox in [left,right]:
    cid=str(state['next_id']);state['next_id']+=1;children.append(cid);state['queue'].append({'id':cid,'root':node['root'],'box':childbox,'depth':node['depth']+1})
   record.update(status='split',final_box=box,split_coordinate=j,split_point=str(mid),children=children)
  state['nodes'].append(record);processed+=1
  print(json.dumps({'node':node['id'],'status':record['status'],'queue':len(state['queue']),'elapsed':time.monotonic()-start}),flush=True)
 state['run_summary']={'processed_this_run':processed,'elapsed_seconds':time.monotonic()-start,'pending_nodes':len(state['queue']),
  'total_processed':len(state['nodes']),'empty_queue':not state['queue'],'interpretation':'An empty queue requires separate exact certificate and tree audit before claiming global coverage.'}
 Path(args.output).write_text(json.dumps(state,separators=(',',':'))+'\n');print(json.dumps(state['run_summary']),flush=True)
if __name__=='__main__':main()
