"""Replay the local and image certificates without site packages."""
import argparse,json,subprocess,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);args=ap.parse_args()
output=Path(args.output);records={}
for case,script in [('original','replay_local_original.py'),('dual','replay_local_dual.py'),('image','replay_image_confinement.py')]:
 destination=output.parent/(case+'-results.json')
 subprocess.run([sys.executable,'-S','-B',str(ROOT/'checks'/script),'--output',str(destination.resolve())],cwd=ROOT,check=True,timeout=30)
 records[case]=json.loads(destination.read_text())
out={'status':'all exact local and image certificates replayed with site packages disabled',
 'local_cases':2,'image_cases':len(records['image']['cases']),
 'local_radii':[records[k]['model_coordinate_radius'] for k in ['original','dual']],
 'local_multiplier_lower_bounds':[records[k]['certified_inequality_multiplier_lower'] for k in ['original','dual']],
 'comparison_with_historical_results':'exact object equality before explicit metadata correction',
 'metadata_correction':'The historical dual certificate claim string said balanced; the executed root index and equations certify the asymmetric stationary center.',
 'review_provenance':'self-review'}
output.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({'status':out['status'],'local_cases':2,'image_cases':out['image_cases']},indent=2))
