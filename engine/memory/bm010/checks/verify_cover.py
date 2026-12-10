"""Replay the complete cover using only Python standard-library integer arithmetic."""
import argparse,json,hashlib
from pathlib import Path
from fractions import Fraction as F
import cover_model_exact as m
G,DW=m.G,m.DW;ROOT=m.ROOT

def native_matrix(P,Q):return [[sum(a*b for a,b in zip(row,col)) for col in zip(*Q)] for row in P]
def poly_eval(p,x):return sum(v*x[i]*x[j] for (i,j),v in p.items())
def linear_eval(p,z):return sum(v*z[j] for j,v in p.items())
def determinant_area(Q):return (Q[1][0]-Q[0][0])*(Q[2][1]-Q[0][1])-(Q[1][1]-Q[0][1])*(Q[2][0]-Q[0][0])

def semantic_identities():
 # An exactly rational nonstationary model with positive off-support entries.
 Q=[[F(1),F(-1,8)],[F(-3,5),F(-4,5)],[F(-2,5),F(15,16)]]
 P=[[F(2,3),F(1,8),F(5,24)],[F(0),F(13,24),F(11,24)],[F(7,24),F(1,12),F(5,8)],[F(3,8),F(29,48),F(1,48)]]
 e=F(1,10**7)
 U=[[F(4,5)-e,e,F(1,5)],[2*e,F(1,5)-2*e,F(4,5)],[F(1,5),F(4,5)-3*e,3*e]]
 V=[[F(1,5)-e,e,F(4,5)],[e,F(4,5)-e,F(1,5)],[F(4,5),F(1,5)-e,e]]
 assert all(sum(row)==1 and min(row)>=0 for T in [P,U,V] for row in T)
 images=[Q,native_matrix(U,Q),native_matrix(V,Q)];x=[a for M in [P,*images] for row in M for a in row]
 z=x+[x[i]*x[j] for i,j in m.MONOS]+[F(0)]*8
 count=0
 ar=-determinant_area(Q);assert ar>0 and poly_eval(m.AREA,x)==ar;count+=1
 for g,T in enumerate([U,V]):
  for i in range(3):
   for j in range(3):assert poly_eval(m.NUMS[g][3*i+j],x)==ar*T[i][j];count+=1
 for g in range(3):
  tab=native_matrix(P,images[g])
  for i in range(4):
   for j in range(2):assert linear_eval(m.linexp(i,g,j),z)==tab[i][j];count+=1
  for k in range(2):
   for c in range(2):assert linear_eval(m.con(k,g,c),z)==tab[2*k][c]-tab[2*k+1][c];count+=1
 # All lifted row-product equalities are checked against direct multiplication.
 for i in range(4):
  for k in range(12,30):assert sum(z[m.MI[(3*i+j,k)]] for j in range(3))==x[k];count+=1
 return count

def check_rounding(model):
 assert len(model.rows)==len(model.unrounded)
 for compiled,b,(original,rhs) in zip(model.rows,model.rhs,model.unrounded):
  difference={j:F(compiled.get(j,0),G)-original.get(j,F(0)) for j in set(compiled)|set(original)}
  worst=sum(max(v*F(model.bounds[j][0],G),v*F(model.bounds[j][1],G)) for j,v in difference.items())
  assert F(b,G)-rhs>=worst
 for (i,j),q in m.MI.items():
  products=[F(a*b,G*G) for a in model.box[i] for b in model.box[j]]
  assert F(model.bounds[q][0],G)<=min(products) and F(model.bounds[q][1],G)>=max(products)

def bound_certificate(cert,model,fraction_crosscheck=False):
 n=len(model.bounds);objective=[0]*n
 for j,v in cert['objective']:
  assert 0<=j<30 and v in [-1,1] and objective[j]==0;objective[j]=v
 assert sum(abs(v) for v in objective)==1
 coeff=[v*G*DW for v in objective];constant=0
 seen=set()
 for index,weight in cert['inequality_weights']:
  weight=int(weight);assert 0<=index<len(model.rows) and index not in seen and weight>=0;seen.add(index)
  constant+=weight*model.rhs[index]
  for j,v in model.rows[index].items():coeff[j]+=weight*v
 seen=set()
 for index,weight in cert['equality_weights']:
  weight=int(weight);assert 0<=index<len(model.eq) and index not in seen;seen.add(index)
  constant+=weight*model.erhs[index]
  for j,v in model.eq[index].items():coeff[j]+=weight*v
 numerator=-constant*G
 for j,v in enumerate(coeff):numerator+=v*model.bounds[j][0 if v>=0 else 1]
 assert numerator==int(cert['numerator']) and int(cert['denominator'])==G*G*DW
 if fraction_crosscheck:
  vec=[F(v) for v in objective];rhs=F(0)
  for index,weight in cert['inequality_weights']:
   w=F(int(weight),DW);rhs+=w*F(model.rhs[index],G)
   for j,v in model.rows[index].items():vec[j]+=w*F(v,G)
  for index,weight in cert['equality_weights']:
   w=F(int(weight),DW);rhs+=w*F(model.erhs[index],G)
   for j,v in model.eq[index].items():vec[j]+=w*F(v,G)
  value=sum(min(v*F(model.bounds[j][0],G),v*F(model.bounds[j][1],G)) for j,v in enumerate(vec))-rhs
  assert value==F(numerator,G*G*DW)
 return numerator,objective

ap=argparse.ArgumentParser();ap.add_argument('--state',required=True);ap.add_argument('--output',required=True);args=ap.parse_args()
source=Path(args.state);state=json.loads(source.read_text());assert not state['queue']
assert state['grid']==str(G) and state['dual_grid']==str(DW)
assert len(state['roots'])==2 and len(state['nodes'])==2 and {n['id'] for n in state['nodes']}=={'0','1'}
semantics=semantic_identities();case_results=[];total=0
for i,case in enumerate(m.initial):
 expected=[[m.floorf(a*G),m.ceilf(b*G)] for a,b in map(m.enc_iv,case['coordinate_boxes'])]
 root=state['roots'][i];assert root['box']==expected and root['case']==case['orientation']
 assert root['orientation']==(1 if case['orientation']=='original' else -1)
 node=[n for n in state['nodes'] if n['id']==str(i)][0]
 assert node['root']==i and node['box']==expected and node['depth']==0 and node['status']=='covered'
 current=[z[:] for z in expected];count=0
 for p,record in enumerate(node['passes']):
  assert record['source_box']==current
  model=m.Model(current,root['orientation']);check_rounding(model)
  contracted=[z[:] for z in current];seen=set()
  for k,cert in enumerate(record['certificates']):
   numerator,obj=bound_certificate(cert,model,fraction_crosscheck=(k==0))
   j=next(j for j,v in enumerate(obj) if v);sg=obj[j];assert (j,sg) not in seen;seen.add((j,sg))
   lower=numerator//(G*DW)
   if sg==1:contracted[j][0]=max(contracted[j][0],lower)
   else:contracted[j][1]=min(contracted[j][1],-lower)
   count+=1
  assert contracted==record['result_box'] and all(l<=u for l,u in contracted)
  current=contracted
 assert current==node['final_box']
 centers=[m.enc_iv(z) for z in case['center_intervals']];radii=[]
 for (l,u),(a,b) in zip(current,centers):
  radius=max(b-F(l,G),F(u,G)-a);assert radius<F(1,1000);radii.append(radius)
 maximum=max(radii);margin=F(1,1000)-maximum;total+=count
 case_results.append({'case':case['orientation'],'contraction_passes':len(node['passes']),'accepted_dual_certificates':count,
  'maximum_distance_from_exact_center':str(maximum),'display_maximum_distance':float(maximum),'strict_exclusion_box_margin':str(margin),
  'final_box':current})
out={'status':'complete two-region contraction replayed with exact integer and rational arithmetic; no numerical solver used',
 'source_state_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'semantic_identity_checks':semantics,'accepted_dual_certificates':total,
 'cases':case_results,'global_coverage_verified':True,
 'dependencies':['Global gate and image confinement lemmas and their exact interval computations.','New exact asymmetric strict local exclusion certificates for the two centers.'],
 'non_claims':['This replay does not independently prove the analytic global confinement lemmas; they require a separate proof audit.']}
Path(args.output).write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'status':out['status'],'semantic_checks':semantics,'certificates':total,
 'cases':[{k:v for k,v in z.items() if k in ['case','contraction_passes','accepted_dual_certificates','display_maximum_distance']} for z in case_results]},indent=2))
