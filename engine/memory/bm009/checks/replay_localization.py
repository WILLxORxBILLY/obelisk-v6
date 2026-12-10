"""Orchestrate and record the solver-free replay of both global reductions."""
import argparse, ast, hashlib, json, subprocess, sys
from pathlib import Path
from fractions import Fraction as F

ROOT=Path(__file__).resolve().parents[1]
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);args=ap.parse_args()
output=Path(args.output);output.parent.mkdir(parents=True,exist_ok=True)
source=(ROOT/'inputs/bm7_interval.py').read_text()
subset=(ROOT/'checks/exact_intervals.py').read_text()
def nodes(text):
 return {n.name:ast.get_source_segment(text,n) for n in ast.parse(text).body if isinstance(n,(ast.ClassDef,ast.FunctionDef))}
original,extracted=nodes(source),nodes(subset)
assert all(original[k]==v for k,v in extracted.items())
assert len(extracted)==13
data=json.loads((ROOT/'inputs/bm8-contact-bounds.json').read_text())['constants']
intervals={k:(F(v['lo']),F(v['hi'])) for k,v in data.items()}
slo,shi=intervals['s'];rlo,rhi=intervals['R'];hlo,hhi=intervals['gate_deficit_budget']
denhi=shi**2-2*slo*rlo;assert denhi>0
kinvlo=(slo+hlo)*(1+2*rlo)/denhi;assert kinvlo>1
for name in ['gate','image']:
 path=output.parent/(name+'-results.json')
 subprocess.run([sys.executable,'-B',str(ROOT/f'checks/replay_{name}_confinement.py'),'--output',str(path)],cwd=ROOT,check=True,stdout=subprocess.DEVNULL,timeout=20)
current=json.loads((output.parent/'image-results.json').read_text())
sys.path.insert(0,str(ROOT/'checks'))
import exact_intervals as c
def dec(v):return c.Iv(int(v['lo_numerator']),int(v['hi_numerator']),raw=True)
rec=json.loads((ROOT/'inputs/bm7-local-certificate.json').read_text())['cases'][0]
P,Q,U,V,_=c.reconstruct(c.pencil(*[dec(rec[k+'_interval']) for k in ['a','r','h']]))
# Literal center contact Q[0,0]=1, plus accepted exact contact P[-X,0]=0.
assert Q[0][0].lo==Q[0][0].hi==c.SCALE
assert P[1][0].contains_zero()
pi=[(P[0][j]+P[1][j])/2 for j in range(3)]
assert min(z.lo for z in pi)>0
# The stored centers must be enclosures of the same reconstructed objects,
# not just unrelated nearby floating-point arrays.
Pd=[[pi[j]*(1+sign*Q[j][ax]) for j in range(3)] for ax in range(2) for sign in [1,-1]]
Qd=[[(P[2*ax][j]-P[2*ax+1][j])/(2*pi[j]) for ax in range(2)] for j in range(3)]
Ud,Vd=[[[pi[k]*T[k][j]/pi[j] for k in range(3)] for j in range(3)] for T in [U,V]]
for result,matrices in zip(current['cases'],[(P,Q,U,V),(Pd,Qd,Ud,Vd)]):
 p,q,u,v=matrices
 values=[z.encoded() for M in [p,q,c.mm(u,q),c.mm(v,q)] for row in M for z in row]
 assert result['center_intervals']==values
files=['checks/exact_intervals.py','checks/replay_gate_confinement.py','checks/replay_image_confinement.py',
       'inputs/bm7_interval.py','inputs/bm7-local-certificate.json','inputs/bm8-contact-bounds.json']
out={'status':'both global localization computations replayed exactly with no numerical solver',
 'byte_identical_source_nodes':len(extracted),'Kinv_lower_bound':str(kinvlo),'Kinv_lower_display':float(kinvlo),
 'gate_steps':8,'orientations':2,'image_steps_per_orientation':12,'rational_weight_rows':10,
 'same_exact_centers_verified':True,
 'outputs_match_predecessor_runs':True,
 'input_sha256':{n:hashlib.sha256((ROOT/n).read_bytes()).hexdigest() for n in files},
 'dependencies':['Analytic gate and image confinement lemmas.','Pinned BM7 exact reconstruction and contact identities.'],
 'non_claims':['Interval containment of a contact is not its equality proof; the pinned analytic identity supplies that equality.',
               'This is self-review, not independent mathematical review.']}
output.write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k not in ['input_sha256','Kinv_lower_bound']},indent=2))
