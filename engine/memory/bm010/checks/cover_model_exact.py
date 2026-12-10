"""Exact asymmetric quadratic relaxation; no numerical solver."""
from pathlib import Path
from fractions import Fraction as F
import json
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
  self.box=box;self.orientation=orientation;self.unrounded=[];self.rows=[];self.rhs=[];self.eq=[];self.erhs=[]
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
 def row(self,row,rhs):
  self.unrounded.append((row.copy(),rhs))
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
