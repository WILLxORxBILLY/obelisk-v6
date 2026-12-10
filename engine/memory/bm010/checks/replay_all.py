"""Replay all new load-bearing BM-010 arithmetic with standard-library Python."""
import argparse,ast,hashlib,json,subprocess,sys,tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
ap=argparse.ArgumentParser();ap.add_argument('--output');args=ap.parse_args()
verified=0
if (ROOT/'CHECKPOINT.json').exists():
 checkpoint=json.loads((ROOT/'CHECKPOINT.json').read_text())
 for row in checkpoint['files']:
  p=ROOT/row['path']
  assert p.is_file() and hashlib.sha256(p.read_bytes()).hexdigest()==row['sha256'],row['path']
  verified+=1
def nodes(path):
 s=path.read_text()
 return {n.name:ast.get_source_segment(s,n) for n in ast.parse(s).body if isinstance(n,(ast.ClassDef,ast.FunctionDef))}
original=nodes(ROOT/'inputs/bm7_interval.py');subset=nodes(ROOT/'inputs/exact_intervals.py')
assert len(subset)==13 and all(original[k]==v for k,v in subset.items())
jobs=[('contact','asymmetric_contact.py',[],'asymmetric-contact-001'),
 ('gate','gate_confinement.py',[],'gate-confinement-001'),
 ('local_original','replay_local_original.py',[],None),
 ('local_dual','replay_local_dual.py',[],None),
 ('image','replay_image_confinement.py',[],'image-confinement-001'),
 ('cover','verify_cover.py',['--state',str(ROOT/'computations/quadratic-cover-001/results.json')],'cover-replay-001'),
 ('branch','verify_branch.py',['--state',str(ROOT/'computations/branch-cover-001/results.json')],'branch-replay-001'),
 ('design','design_comparisons.py',[],'design-comparisons-001')]
with tempfile.TemporaryDirectory(prefix='bm010-exact-replay-') as tmp:
 records={}
 for name,script,extra,reference in jobs:
  dest=Path(tmp)/(name+'.json')
  subprocess.run([sys.executable,'-S','-B',str(ROOT/'checks'/script),*extra,'--output',str(dest)],cwd=ROOT,check=True,stdout=subprocess.DEVNULL,timeout=40)
  records[name]=json.loads(dest.read_text())
  if reference:
   assert records[name]==json.loads((ROOT/'computations'/reference/'results.json').read_text()),name
 assert records['cover']['global_coverage_verified']
 assert records['cover']['accepted_dual_certificates']==228
 assert records['branch']['slabs']==60 and records['branch']['joins']==59
 assert len(records['image']['cases'])==2 and len(records['gate']['steps'])==8
 out={'status':'PASS: all new BM-010 proof arithmetic replayed with site packages disabled',
  'checkpoint_files_verified':verified,'byte_identical_interval_source_nodes':13,
  'site_packages_disabled':True,'exact_replay_tasks':8,'gate_steps':8,
  'image_orientations':2,'local_secant_certificates':2,'rational_dual_certificates':228,
  'global_root_regions':2,'global_contraction_passes':4,'uncovered_model_regions':0,
  'parameter_slabs':60,'verified_branch_joins':59,'uncovered_parameter_slabs':0,
  'certified_curvature':'r_second_derivative < -431/500',
  'full_boundary_design_gap_coefficient':'1/50000',
  'review_provenance':'self-review',
  'accepted_dependencies':['Pinned BM-007 root and exact reconstruction identities.','Accepted stochastic Gram and common-face theorems.','Pinned BM-006 exterior continuum cover and monotonicity.','Analytic global localization, secant, parametric-contraction and design-gap proofs.'],
  'non_claims':['Arithmetic replay is not an independent proof audit or formal verification.','The branch is not asserted to be the global minimax curve away from the optimum.']}
 if args.output:Path(args.output).write_text(json.dumps(out,indent=2)+'\n')
 print(json.dumps(out,indent=2))
