"""Final BM-010 replay, explicitly checking the parameter-anchor segments."""
import json,runpy,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
data=json.loads((ROOT/'computations/branch-cover-001/results.json').read_text())
assert len(data['slabs'])==60
for row in data['slabs']:
 p=row['proposal'];A=p['parameter_interval'];m=p['parameter_midpoint']
 assert A['denominator_power']==m['denominator_power']==85
 l,u=int(A['lo_numerator']),int(A['hi_numerator'])
 x=int(m['lo_numerator']);assert x==int(m['hi_numerator'])
 assert l<=x<=u and 2*x==l+u
# The mean-value parameter segment used by each contraction stays in its slab.
runpy.run_path(str(ROOT/'checks/replay_all.py'),run_name='__main__')
if '--output' in sys.argv:
 output=Path(sys.argv[sys.argv.index('--output')+1]);result=json.loads(output.read_text())
 result['parameter_anchor_midpoint_checks']=60
 output.write_text(json.dumps(result,indent=2)+'\n')
print('PASS: all 60 parameter anchors are exact slab midpoints.')
