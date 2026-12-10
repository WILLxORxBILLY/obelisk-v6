"""Retain rational preconditioners/comparison vectors for solver-free replay."""
import argparse,contextlib,hashlib,io,json,runpy,sys,tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);args=ap.parse_args()
records=[]
with tempfile.TemporaryDirectory(prefix='bm10-local-export-') as tmp:
 for name,script,run in [('original','certify_image_peak.py','image-peak-cert-001'),('dual','certify_dual_image_peak.py','dual-image-peak-cert-001')]:
  output=Path(tmp)/(name+'.json');prior=sys.argv
  sys.argv=[str(ROOT/'checks'/script),'--output',str(output)]
  try:
   with contextlib.redirect_stdout(io.StringIO()):state=runpy.run_path(str(ROOT/'checks'/script),run_name='__main__')
  finally:sys.argv=prior
  assert json.loads(output.read_text())==json.loads((ROOT/'computations'/run/'results.json').read_text())
  records.append({'case':name,'source_script':script,'source_sha256':hashlib.sha256((ROOT/'checks'/script).read_bytes()).hexdigest(),
   'preconditioner':[[z.encoded() for z in row] for row in state['C']],
   'neumann_comparison_vector':[z.encoded() for z in state['w']],
   'correction_comparison_vector':[z.encoded() for z in state['q']],
   'rational_multipliers':[z.encoded() for z in state['y']],
   'selected_columns':state['cols'],'active_labels':state['labels'],
   'certificate_result_sha256':hashlib.sha256(output.read_bytes()).hexdigest()})
out={'status':'rational local proof data retained; both regenerated exact certificates match their recorded results','cases':records,
 'non_claims':['This export repeats the same proof computation; it is not an independent review.']}
Path(args.output).write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'status':out['status'],'cases':len(records),'preconditioner_entries_per_case':31*31},indent=2))
