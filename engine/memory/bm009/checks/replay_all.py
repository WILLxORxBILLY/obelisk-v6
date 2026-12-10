"""Replay all new load-bearing BM-009 computations with standard-library Python."""
import ast,hashlib,json,subprocess,sys,tempfile
from pathlib import Path
from fractions import Fraction as F

ROOT=Path(__file__).resolve().parents[1]
checkpoint=ROOT/'CHECKPOINT.json'
verified=0
if checkpoint.exists():
 data=json.loads(checkpoint.read_text())
 for entry in data['files']:
  p=ROOT/entry['path']
  assert p.is_file() and hashlib.sha256(p.read_bytes()).hexdigest()==entry['sha256'],entry['path']
  verified+=1
def source_nodes(path):
 text=path.read_text()
 return {n.name:ast.get_source_segment(text,n) for n in ast.parse(text).body if isinstance(n,(ast.ClassDef,ast.FunctionDef))}
original=source_nodes(ROOT/'inputs/bm7_interval.py');subset=source_nodes(ROOT/'checks/exact_intervals.py')
assert len(subset)==13 and all(original[k]==v for k,v in subset.items())
data=json.loads((ROOT/'inputs/bm8-contact-bounds.json').read_text())['constants']
iv={k:(F(v['lo']),F(v['hi'])) for k,v in data.items()}
slo,shi=iv['s'];rlo,rhi=iv['R'];hlo,hhi=iv['gate_deficit_budget']
assert shi**2-2*slo*rlo>0
assert (slo+hlo)*(1+2*rlo)/(shi**2-2*slo*rlo)>1
with tempfile.TemporaryDirectory(prefix='bm009-exact-replay-') as tmp:
 dest=Path(tmp)
 commands=[('gate','replay_gate_confinement.py',[]),
           ('image','replay_image_confinement.py',[]),
           ('cover','verify_cover.py',['--state',str(ROOT/'computations/quadratic-cover-001/results.json')])]
 records={}
 for name,script,extra in commands:
  out=dest/(name+'-results.json')
  subprocess.run([sys.executable,'-S','-B',str(ROOT/'checks'/script),*extra,'--output',str(out)],cwd=ROOT,
                 check=True,stdout=subprocess.DEVNULL,timeout=40)
  records[name]=json.loads(out.read_text())
 assert len(records['gate']['steps'])==8
 assert len(records['image']['cases'])==2
 assert all(len(z['E_iteration_sequence'])==12 for z in records['image']['cases'])
 assert records['cover']['global_coverage_verified']
 assert records['cover']['accepted_dual_certificates']==230
 result={'status':'PASS: all new global localization and cover computations replayed exactly',
  'checkpoint_files_verified':verified,'site_packages_disabled':True,
  'byte_identical_interval_source_nodes':13,
  'gate_steps':8,'image_orientations':2,
  'image_steps_per_orientation':12,
  'rational_dual_certificates':230,'subdivisions':0,
  'final_maximum_center_distances':[z['maximum_distance_from_exact_center'] for z in records['cover']['cases']],
  'proof_dependencies':['Analytic reductions audited in PROOF-AUDIT.md.','Pinned accepted BM-007 and BM-008 results.'],
  'review_provenance':'self-review'}
 print(json.dumps(result,indent=2))
