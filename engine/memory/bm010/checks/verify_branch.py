"""Replay all continuum branch certificates with standard-library arithmetic."""
import argparse,json,hashlib
from pathlib import Path
from fractions import Fraction as F
import branch_interval as v
ROOT=Path(__file__).resolve().parents[1]
ap=argparse.ArgumentParser();ap.add_argument('--state',required=True);ap.add_argument('--output',required=True);args=ap.parse_args()
source=Path(args.state);data=json.loads(source.read_text());assert data['complete'] and not data['failures']
assert data['parameter_domain']=={'left':'377/500','right':'383/500','slabs':60}
assert len(data['slabs'])==60 and len(data['endpoint_gluing'])==59
results=[]
for i,row in enumerate(data['slabs']):
 assert row['index']==i
 A=v.dec(row['proposal']['parameter_interval'])
 assert A.lo==v.I(str(F('0.754')+F(i,5000))).lo and A.hi==v.I(str(F('0.754')+F(i+1,5000))).hi
 assert A.lo>0 and (1/(v.I(3).sqrt()*A)).hi<=v.S
 result=v.inspect(row['proposal']);assert result['certified'] and result==row['result']
 results.append(result)
for i,join in enumerate(data['endpoint_gluing']):
 assert join['left_index']==i and join['right_index']==i+1
 forward=all(v.dec(y).lo<=v.dec(x).lo<=v.dec(x).hi<=v.dec(y).hi for x,y in zip(results[i]['endpoint_root_enclosures'][1],results[i+1]['root_box']))
 backward=all(v.dec(y).lo<=v.dec(x).lo<=v.dec(x).hi<=v.dec(y).hi for x,y in zip(results[i+1]['endpoint_root_enclosures'][0],results[i]['root_box']))
 assert forward==join['forward_inclusion'] and backward==join['backward_inclusion'] and (forward or backward)
peak=data['stationary_peak'];index=peak['slab_index'];rec=json.loads((ROOT/'inputs/bm7-local-certificate.json').read_text())['cases'][1]
assert all(peak[k+'_interval']==rec[k+'_interval'] for k in ['a','r','h'])
pa=v.dec(rec['a_interval']);A=v.dec(data['slabs'][index]['proposal']['parameter_interval'])
assert A.lo<=pa.lo<=pa.hi<=A.hi
assert all(v.dec(y).lo<=v.dec(rec[k+'_interval']).lo<=v.dec(rec[k+'_interval']).hi<=v.dec(y).hi for k,y in zip(['r','h'],results[index]['root_box']))
curves=[v.dec(row['r_second_derivative']) for row in results]
global_rpp=v.I(min(z.lo for z in curves),max(z.hi for z in curves),raw=True)
assert global_rpp.encoded()==data['global_r_second_derivative'] and global_rpp.hi<v.I('-431/500').lo
out={'status':'complete branch continuum certificate replayed without a numerical root solver',
 'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'slabs':60,'joins':59,'parameter_domain':['.754','.766'],
 'global_r_second_derivative':global_rpp.encoded(),'display_rpp':global_rpp.floats(),'stationary_peak_slab':index,
 'exact_comparison':'r_second_derivative < -431/500 throughout the closed central interval',
 'dependencies':['Accepted exact F=G=0 reconstruction and the pinned F=G=H=0 stationary root.','Parametric contraction and endpoint-gluing lemma.'],
 'non_claims':['The branch is an upper envelope; global distance equality away from the peak is not inferred.']}
Path(args.output).write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({k:z for k,z in out.items() if k not in ['global_r_second_derivative']},indent=2))
