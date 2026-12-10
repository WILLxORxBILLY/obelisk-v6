"""Exact response-image certificate at the preparation/readout dual center."""
import argparse,json,sys
from pathlib import Path
sys.dont_write_bytecode=True
root=Path(__file__).resolve().parents[1];sys.path.insert(0,str(root/'inputs'))
import exact_intervals as c
I=c.Iv;S=c.SCALE
def dec(v):return I(int(v['lo_numerator']),int(v['hi_numerator']),raw=True)
def absI(v):return I(v.abs_upper(),v.abs_upper(),raw=True)
def point(v):return I(str(v)).midpoint()
def upper(v):return I(v.hi,v.hi,raw=True)
rec=json.loads((root/'inputs/bm7-local-certificate.json').read_text())['cases'][1]
O=c.pencil(*[dec(rec[k+'_interval']) for k in ['a','r','h']]);P,Q,U,V,_=c.reconstruct(O)
pi=[(P[0][j]+P[1][j])/2 for j in range(3)]
assert min(z.lo for z in pi)>0
Ps=[[pi[j]*(1+sign*Q[j][ax]) for j in range(3)] for ax in range(2) for sign in [1,-1]]
Qs=[[(P[2*ax][j]-P[2*ax+1][j])/(2*pi[j]) for ax in range(2)] for j in range(3)]
U,V=[[[pi[k]*T[k][j]/pi[j] for k in range(3)] for j in range(3)] for T in [U,V]]
P,Q=Ps,Qs;QA=c.mm(U,Q);QB=c.mm(V,Q);eps=dec(rec['r_interval'])/4
DUAL_SIGNS=[[1,-1,-1,-1,-1,-1],[-1,1,1,1,1,1],[0,1,-1,1,-1,1],[0,-1,1,-1,1,-1]]
DUAL_LABELS=[f'error:{i}:{j}:{z}' for i,row in enumerate(DUAL_SIGNS) for j,z in enumerate(row) if z]
assert len(DUAL_LABELS)==22
x=[z for M in [P,Q,QA,QB] for row in M for z in row]+[eps]
area=c.det2([[Q[1][j]-Q[0][j] for j in range(2)],[Q[2][j]-Q[0][j] for j in range(2)]])
assert area.hi<0;orient=-1
H=[[[I(0) for _ in range(31)] for _ in range(31)] for _ in range(30)]
linear=[];const=[];labels=[]
astr,bstr=dec(rec['a_interval']),dec(rec['b_interval']);targets=[[[I(1),I(0)],[I(0),I(1)]],[[astr,I(0)],[I(0),-astr]],[[I(0),bstr],[bstr,I(0)]]]
axes=[[1,0],[-1,0],[0,1],[0,-1]]
for lab in DUAL_LABELS:
 _,ii,jj,sg=lab.split(':');ii,jj,sg=int(ii),int(jj),int(sg);g,col=divmod(jj,2);start=[12,18,24][g];k=len(labels)
 for l in range(3):
  a,b=3*ii+l,start+2*l+col;H[k][a][b]=H[k][b][a]=I(-sg)/2
 lin=[I(0) for _ in range(31)];lin[-1]=I(1)
 linear.append(lin);const.append(sg*sum(I(axes[ii][j])*targets[g][j][col] for j in range(2))/4);labels.append(lab)
lin=[I(0) for _ in range(31)];lin[3]=I(1);linear.append(lin);const.append(I(0));labels.append('P:1:0')
for start,name in [(18,'A'),(24,'B')]:
 for row,missing in [(0,1),(1,0),(2,2)]:
  k=len(labels);j,l=(missing+1)%3,(missing+2)%3;qa,qb,w=12+2*j,12+2*l,start+2*row
  for aa,bb in [(qa,qb),(qb,w),(w,qa)]:
   H[k][aa][bb+1]+=orient;H[k][bb+1][aa]+=orient
   H[k][aa+1][bb]-=orient;H[k][bb][aa+1]-=orient
  linear.append([I(0) for _ in range(31)]);const.append(I(0));labels.append(f'area:{name}:{row}:{missing}')
lin=[I(0) for _ in range(31)];lin[12]=I(-1);linear.append(lin);const.append(I(1));labels.append('Q:0:0:upper')
assert len(labels)==30
A=[];contacts=[]
for k in range(30):
 hx=[sum(H[k][i][j]*x[j] for j in range(31)) for i in range(31)]
 A.append([hx[i]+linear[k][i] for i in range(31)])
 value=sum(x[i]*hx[i]/2+linear[k][i]*x[i] for i in range(31))+const[k]
 assert value.contains_zero(),(labels[k],value.floats())
 contacts.append(value)
E=[[I(0) for _ in range(31)] for _ in range(4)]
for i in range(4):
 for j in range(3):E[i][3*i+j]=I(1)
M=c.transpose(A+E)
saved=[z for z in json.loads((root/'computations/local-replay-data-001/results.json').read_text())['cases'] if z['case']=='dual'][0]
assert labels==saved['active_labels']
y=[dec(z) for z in saved['rational_multipliers']];cols=saved['selected_columns']
B=[[row[j] for j in cols] for row in M];C=[[dec(z) for z in row] for row in saved['preconditioner']];Cab=[[absI(v) for v in row] for row in C]
rho=I('1/1000');rad=[rho]*30+[I(0)]
D=[[sum(absI(H[k][i][j])*rad[j]/2 for j in range(31)) for k in range(30)]+[I(0)]*4 for i in range(31)]
DB=[[row[j] for j in cols] for row in D]
resI=c.madd(c.eye(31),c.mscale(c.mm(C,B),-1));N=c.madd([[absI(v) for v in row] for row in resI],c.mm(Cab,DB))
N=[[upper(v) for v in row] for row in N]
v=[]
for i in range(31):
 v.append([sum(absI(sum(y[k]*H[k][i][j] for k in range(30)))*rad[j]/2 for j in range(31))])
res=c.madd([[I(int(i==30))] for i in range(31)],c.mscale(c.mm(M,[[z] for z in y]),-1))
cr=c.mm(C,res);b=c.madd([[absI(row[0])] for row in cr],c.mm(Cab,v));b=[[upper(row[0])] for row in b]
w=[dec(z) for z in saved['neumann_comparison_vector']];q=[dec(z) for z in saved['correction_comparison_vector']]
assert all(z.lo>0 for z in w) and all(z.lo>0 for z in q)
Nw=c.mm(N,[[z] for z in w]);Nq=c.mm(N,[[z] for z in q])
wmargin=min((w[i]-Nw[i][0]).lo for i in range(31));qmargin=min((q[i]-Nq[i][0]-b[i][0]).lo for i in range(31))
assert wmargin>0 and qmargin>0
lower=[]
for k in range(30):lower.append(y[k].lo-(q[cols.index(k)].hi if k in cols else 0))
assert min(lower)>0
# Direct interval triangle orientation throughout the declared image-coordinate box.
boxQ=[[z+I(-rho.hi,rho.hi,raw=True) for z in row] for row in Q]
boxarea=c.det2([[boxQ[1][j]-boxQ[0][j] for j in range(2)],[boxQ[2][j]-boxQ[0][j] for j in range(2)]])
assert boxarea.hi<0
out={'status':'exact integer interval secant certificate completed; quadratic-chart lemma is a separate proof leaf',
 'coordinate_order':'P[12],Q[6],UQ[6],VQ[6],epsilon','model_coordinate_radius':rho.encoded(),
 'epsilon_coordinate':'unrestricted by the certificate','active_labels':labels,'active_contact_enclosures':[z.encoded() for z in contacts],
 'selected_columns':cols,'proposed_rational_multipliers':[z.encoded() for z in y],
 'certified_inequality_multiplier_lower':I(min(lower),min(lower),raw=True).encoded(),
 'neumann_comparison_margin':I(wmargin,wmargin,raw=True).encoded(),
 'correction_comparison_margin':I(qmargin,qmargin,raw=True).encoded(),
 'orientation_interval_on_box':boxarea.encoded(),'correction_upper_bounds':[z.encoded() for z in q],
 'claim':'Every admissible unrestricted three-state model with each P,Q,UQ,VQ coordinate within 1/1000 of the exact preparation/readout dual of the BM7 balanced model has epsilon>=epsilon_star. Equality implies the same image-chart point and hence the same U,V.',
 'non_claims':['No global coverage of this box is proved.','No symmetry exchanging the two gate retentions is used.']}
expected=json.loads((root/'computations/dual-image-peak-cert-001/results.json').read_text())
assert out==expected
out['replay']='exact rational proof data verified with standard-library arithmetic'
out['source_metadata_correction']='The historical certificate claim string says balanced; its code and root data use cases[1], the asymmetric stationary design.'
out['claim']=out['claim'].replace('BM7 balanced model','BM7 asymmetric stationary model')
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);args=ap.parse_args()
Path(args.output).write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'radius':rho.floats(),'multiplier_lower':min(lower)/S,'neumann_margin':wmargin/S,'correction_margin':qmargin/S,'orientation':boxarea.floats()},indent=2))
